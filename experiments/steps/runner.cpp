// Measurement harness for the exact evm.fast-rocq software baseline only.
// Not a verifier. Run from experiments/steps. See README for the trust boundary.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/mman.h>
#include <unordered_map>
#include <vector>

using namespace std;
using U = uint64_t;
using I = int64_t;
using B = uint8_t;
using Block = U (*)(U*, B*, U);
extern "C" Block fastblocks[];
constexpr U PC=0x80000000, ENTRY=PC+4208, CODE=979140, NR=CODE/4;
constexpr U RAM=0xa0000000, END=0x7e0000000, INPUT=0x40000000, ARENA=1ull<<27;
constexpr U OUTPUT=0xa0410000, OLEN=65536, BOOT=878, HOST=879;
static_assert(__BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__);

static U load(const B *p, int n=8) {
    U x=0;
    memcpy(&x,p,n);
    return x;
}
static void check(bool b, const char* message) {
    if(!b) throw runtime_error(message);
}
struct IO { int width=0, addr=0, reg=0, write=0; };
struct Ins { int sec=0, len=0, leader=0, kind=0; IO io; };
struct Code {
    vector<B> rom = vector<B>(1028080);
    vector<Ins> ops = vector<Ins>(NR);
    array<int,880> start{};
    array<string,880> name;
    vector<string> kinds;
    Code() {
        ifstream file("../../submission/rom.bin",ios::binary);
        check(bool(file.read((char*)rom.data(),rom.size())),"ROM");
        ifstream layout("layout.tsv"), mem("io.tsv"), blocks("blocks.tsv");
        int s,p,n,a,r,wr;
        string label;
        int next=0;
        while(layout>>s>>p>>n>>label) {
            check(p==next && n>0 && (p+n)<=int(CODE) && s>=0 && s<878,"layout");
            start[s]=p/4; name[s]=label;
            for(int i=p/4;i<(p+n)/4;i++) ops[i].sec=s;
            next+=n;
        }
        check(next==CODE && name[595]=="op_dispatch","layout length");
        name[BOOT]="bootstrap"; name[HOST]="host";
        int sites=0;
        while(mem>>p>>n>>a>>r>>wr) {
            check(p>=0 && p<int(CODE) && (n==1||n==8) && a>=0 && a<32 && r>0 && r<32,"IO");
            ops[p/4].io={n,a,r,wr}; ++sites;
        }
        check(sites==15,"missing IO sites");
        next=0;
        while(blocks>>a>>p>>label) {
            check(p==next && p<int(CODE) && a>=0 && a<=p,"block layout");
            ++ops[a/4].len;
            ops[p/4].leader=a/4;
            auto it=find(kinds.begin(),kinds.end(),label);
            ops[p/4].kind=int(it-kinds.begin());
            if(it==kinds.end()) kinds.push_back(label);
            next+=4;
        }
        check(next==CODE,"missing blocks");
    }
};

enum Phase { Boot, Init, Copy, Parse, Root, Validation, Witness, Tx, Signature,
             EVM, Precompile, Finalize, Output, Unknown, Phases };
const char *phases[]={"boot","init","copy","ssz","hash_tree","validation","witness",
                      "transaction","signature","evm","precompile","finalize","output","unknown"};
// Most recent phase-defining ancestor owns a helper's steps. These boundaries
// affect the plots only. The section totals and final step count are direct.
Phase phase(int s,Phase parent) {
    switch(s) {
        case 90: return Copy;
        case 91: case 268: return Output;
        case 249: return Parse;
        case 267: return Root;
        case 877: case 869: case 868: return Validation;
        case 293: case 386: return Witness;
        case 346: case 863: case 860: case 861: return Tx;
        case 379: case 381: case 382: case 590: return Signature;
        case 595: case 602: case 606: case 608: case 625: return EVM;
        case 837: return Precompile;
        case 865: case 867: case 460: case 850: return Finalize;
        case 332: case 839: case 847:
            if(parent==Validation) return Finalize;
            return parent;
        default: return parent;
    }
}
struct Counts { U calls=0,self=0,total=0; };
struct Frame { int sec; Phase owner; int opcode; U at; };
struct Profile {
    array<Counts,880> fn{};
    array<Counts,256> evm{};
    array<U,Phases> costs{};
    vector<Frame> stack;
    vector<U> hits=vector<U>(NR), single=vector<U>(NR);
    U last=0,misses=0;
    int current=-1;
    void flush(U now) {
        if(!stack.empty()) {
            auto &top=stack.back();
            costs[top.owner]+=now-last;
            fn[top.sec].self+=now-last;
            if(top.opcode>=0) evm[top.opcode].self+=now-last;
        }
        last=now;
    }
    void pop(U now) {
        auto top=stack.back(); stack.pop_back();
        fn[top.sec].total+=now-top.at;
        if(top.opcode>=0) evm[top.opcode].total+=now-top.at;
    }
    void visit(int s,bool entry,U now,U arg) {
        flush(now);
        current=s;
        if(!entry) {
            while(!stack.empty() && stack.back().sec!=s) pop(now);
            if(!stack.empty()) return;
            misses++;
        }
        Phase ph=stack.empty()? Unknown : stack.back().owner;
        if(s==BOOT) ph=Boot;
        else if(s<=65) ph=Init;
        else if(s==HOST) ph=Output;
        else ph=phase(s,ph);
        int opcode=-1;
        if(s==595) {
            check(arg<256,"invalid opcode argument");
            opcode=int(arg); evm[opcode].calls++;
        }
        stack.push_back({s,ph,opcode,now}); fn[s].calls++;
    }
    void finish(U t,bool top=true) {
        flush(t);
        while(!stack.empty()) pop(t);
        U total=0;
        for(auto c:costs) total+=c;
        check(total==t && (!top || fn[BOOT].self==23077),"profile reconciliation");
    }
};
static string hexout(const B *bytes,int n) {
    ostringstream out; out<<hex<<setfill('0');
    for(int i=0;i<n;i++) out<<setw(2)<<int(bytes[i]);
    return out.str();
}
static U readgas(const vector<B>& data,U n) {
    auto part=[&](U i,int k) {
        if(i>=n) return U(0);
        return load(data.data()+16+i,int(min(n-i,U(k))));
    };
    U req=2+part(2,4);
    return part(req+part(req,4)+412,8);
}

struct Run {
    const Code &code;
    U x[32]={}, pc=PC, t=0, mmio=0, trap=0, gas=0, length=0, slowsteps=0;
    vector<B> input;
    array<B,OLEN> output{};
    B* ram;
    string status;
    Profile prof;
    Run(const Code &c,const string& path):code(c) {
        ifstream f(path,ios::binary|ios::ate);
        auto bytes=f.tellg();
        check(bytes>=8 && bytes<=int64_t(ARENA+24),"transport size");
        input.resize(8+bytes); f.seekg(0);
        check(bool(f.read((char*)input.data()+8,bytes)),"input");
        length=load(input.data()+8);
        check(length<=ARENA && input.size()==16+((length+7)&~7ull),"length");
        for(size_t j=length+16;j<input.size();++j) check(!input[j],"padding");
        gas=readgas(input,length);
        // Anonymous virtual reservation. Pages cost physical RAM on first
        // write only. Ordinary accesses cannot bypass the output oracle.
        ram=(B*)mmap(nullptr,END-RAM,PROT_READ|PROT_WRITE,
                    MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
        check(ram!=MAP_FAILED,"RAM reservation");
        check(!mprotect(ram+(OUTPUT-RAM),OLEN,PROT_NONE),"output protection");
    }
    ~Run() { munmap(ram,END-RAM); }
    B* data(U a,int n) {
        check(a>=RAM && a<=END-n && (a+n<=OUTPUT || a>=OUTPUT+OLEN),"non-RAM address");
        return ram+(a-RAM);
    }
    void host(const IO &m) {
        ++mmio;
        U a=x[m.addr]; int n=m.width;
        check(n==1 || !(a&7),"unaligned MMIO");
        if(!m.write && a>=INPUT && a<=INPUT+ARENA-n) {
            U off=a-INPUT;
            x[m.reg]=(off<input.size()?load(input.data()+off,n):0);
        } else if(m.write && a>=OUTPUT && a<=OUTPUT+OLEN-n) {
            memcpy(output.data()+(a-OUTPUT),&x[m.reg],n);
        } else throw runtime_error("unmodelled shared address");
        pc+=4;
    }
    // Independent scalar decoder for the RV64 subset in this ROM.
    void one() {
        const uint32_t w=load(&code.rom[pc-PC],4);
        const int d=(w>>7)&31, a=(w>>15)&31, b=(w>>20)&31, f=(w>>12)&7;
        const U l=x[a], r=x[b], imm=I(int32_t(w)>>20);
        U v=0, next=pc+4;
        switch(w&127) {
        case 0x37: v=I(int32_t(w&~4095u)); break;
        case 0x17: v=pc+I(int32_t(w&~4095u)); break;
        case 0x13:
            switch(f) {
            case 0: v=l+imm; break;
            case 1: v=l<<(imm&63); break;
            case 4: v=l^imm; break;
            case 5: v=(w>>30&1)?U(I(l)>>(imm&63)):l>>(imm&63); break;
            case 6: v=l|imm; break;
            case 7: v=l&imm; break;
            default: throw runtime_error("immediate");
            } break;
        case 0x33:
            switch((w>>25)*8+f) {
            case 0: v=l+r; break;
            case 1: v=l<<(r&63); break;
            case 3: v=l<r; break;
            case 4: v=l^r; break;
            case 5: v=l>>(r&63); break;
            case 6: v=l|r; break;
            case 7: v=l&r; break;
            case 8: v=l*r; break;
            case 11: v=U((__uint128_t(l)*r)>>64); break;
            case 256: v=l-r; break;
            default: throw runtime_error("register");
            } break;
        case 3: {
            U p=l+imm;
            check(f==3 || f==4,"load width");
            int n=f==3?8:1;
            if(p>=PC && p<=PC+code.rom.size()-n) v=load(&code.rom[p-PC],n);
            else v=load(data(p,n),n);
            break;
        }
        case 35: {
            U p=l+((imm&~31ull)|d);
            check(f==0 || f==3,"store width");
            int n=f==3?8:1;
            memcpy(data(p,n),&r,n); pc=next; return;
        }
        case 99: {
            bool yes;
            switch(f) {
            case 0: yes=l==r; break;
            case 1: yes=l!=r; break;
            case 4: yes=I(l)<I(r); break;
            case 5: yes=I(l)>=I(r); break;
            case 6: yes=l<r; break;
            case 7: yes=l>=r; break;
            default: throw runtime_error("branch");
            }
            U off=(U(I(int32_t(w)>>31))<<12) | ((w&128)<<4) | ((w>>20)&2016) | ((w>>7)&30);
            pc=yes?pc+off:next; return;
        }
        case 111:
            v=next; next=pc+((U(I(int32_t(w)>>31))<<20) | (w&0xff000) |
                             ((w>>9)&2048) | ((w>>20)&2046)); break;
        case 103: v=next; next=(l+imm)&~1ull; break;
        default: throw runtime_error("unknown instruction");
        }
        if(d) x[d]=v;
        pc=next;
    }
#ifdef REUSE
#include "reuse.hpp"
#endif
    void execute(bool slow,bool detail,U limit) {
        if(gas>200000000) { status="gas_excluded"; return; }
        prof.visit(BOOT,true,0,0);
        while(pc!=ENTRY && t<limit) {
            check(pc>=PC && pc<PC+208 && !(pc&3),"bootstrap PC");
            one(); t++;
        }
        if(t==limit) { status="limit"; return; }
        check(t==23077,"bootstrap step mismatch");
        while(t<limit) {
            if(pc<ENTRY) {
                if(pc==ENTRY-32) { ++t; pc=x[1]; continue; }
                prof.visit(HOST,true,t,0);
                ++t; // terminal step, including final foreign call
                if(pc==ENTRY-16) status=x[10]?"resource":"success";
                else if(pc==ENTRY-64) status="halt";
                else if(pc==ENTRY-48) { status="trap"; trap=x[11]; }
                else throw runtime_error("dispatch");
                break;
            }
            check(pc<ENTRY+CODE && !(pc&3),"invalid PC");
            int i=(pc-ENTRY)/4;
            const Ins &m=code.ops[i];
#ifdef REUSE
            if(!slow && limit==UINT64_MAX && m.sec==784 && i==code.start[784] &&
               !prof.stack.empty() && prof.stack.back().owner==Precompile) {
                replay_mul();
                continue;
            }
#endif
            // Some tail transfers elide the destination's 4-word stack check.
            bool entry=i==code.start[m.sec] || (m.sec!=prof.current && i==code.start[m.sec]+4);
            if(m.sec!=prof.current || entry) {
                prof.visit(m.sec,entry,t,x[10]);
            }
            if(m.io.width) {
                host(m.io); ++t; if(detail) ++prof.single[i];
            } else if(!slow && m.len && U(m.len)<=limit-t) {
                check(fastblocks[i]!=nullptr,"block");
                if(detail) ++prof.hits[i];
                pc=fastblocks[i](x,ram,END-RAM-8);
                check(pc!=0,"fast RAM bounds");
                t+=m.len;
            } else {
                one(); ++t; ++slowsteps; if(detail) ++prof.single[i];
            }
        }
        if(status.empty()) status="limit";
        prof.finish(t);
    }
    void print(bool detail,double seconds) const {
        string cls="unranked";
        if(status=="halt" || status=="success") cls=output[32]==1?"accepted":"rejected";
        if(status=="trap" && trap!=1 && trap!=6 && trap!=7) cls="rejected";
        cout<<"{\"status\":\""<<status<<"\",\"class\":\""<<cls<<"\",\"steps\":"<<t
            <<",\"gas\":"<<gas<<",\"bytes\":"<<length<<",\"mmio\":"<<mmio<<",\"trap\":"<<trap
            <<",\"slow\":"<<slowsteps<<",\"unmatched\":"<<prof.misses<<",\"seconds\":"<<seconds
            <<",\"out\":\""<<hexout(output.data(),80)<<"\",\"phase\":{";
        for(int p=0;p<Phases;p++) cout<<(p?",":"")<<'"'<<phases[p]<<"\":"<<prof.costs[p];
        cout<<"},\"ops\":{";
        bool comma=false;
        for(int i=0;i<256;i++) {
            auto c=prof.evm[i];
            if(!c.calls) continue;
            cout<<(comma?",":"")<<'"'<<i<<"\":["<<c.calls<<','<<c.self<<','<<c.total<<']';
            comma=true;
        }
        cout<<"}";
#ifdef REUSE
        cout<<",\"trace_hits\":"<<trace_hits<<",\"trace_misses\":"<<(traces.size()-initial_traces)
            <<",\"trace_steps\":"<<trace_steps;
#ifdef PAIR
        cout<<",\"initial_traces\":"<<initial_traces;
#endif
#endif
        if(detail) {
            cout<<",\"functions\":{";
            comma=false;
            for(int s=0;s<880;s++) {
                auto c=prof.fn[s];
                if(!c.calls) continue;
                cout<<(comma?",":"")<<'"'<<code.name[s]<<"\":["<<c.calls<<','<<c.self<<','<<c.total<<']';
                comma=true;
            }
            map<string,U> isa;
#ifdef REUSE
            for(size_t j=0;j<code.kinds.size();j++) {
                if(reused[j]) isa[code.kinds[j]]+=reused[j];
            }
#endif
            isa["bootstrap"]=prof.fn[BOOT].self; isa["terminal"]=prof.fn[HOST].self;
            for(size_t i=0;i<NR;i++) {
                const auto &m=code.ops[i];
                U n=prof.hits[m.leader]+prof.single[i];
                if(n) isa[code.kinds[m.kind]]+=n;
            }
            cout<<"},\"isa\":{";
            comma=false;
            for(auto& [k,v]:isa) {cout<<(comma?",":"")<<'"'<<k<<"\":"<<v;comma=true;}
            cout<<"}";
        }
        cout<<"}"<<endl;
    }
};

int main(int argc,char** argv) {
    try {
        bool detail=false,slow=false;
        U limit=UINT64_MAX;
        string output;
        for(int i=1;i<argc;i++) {
            string flag=argv[i];
            if(flag=="--slow") slow=true;
            else if(flag=="--profile") detail=true;
            else if(flag=="--output" && i+1<argc) output=argv[++i];
            else if(flag=="--limit" && i+1<argc) limit=stoull(argv[++i]);
            else throw runtime_error("bad arguments");
        }
        const Code code;
        string path;
        while(getline(cin,path)) {
            auto start=chrono::steady_clock::now();
            Run r(code,path);
            r.execute(slow,detail,limit);
            if(!output.empty()) {
                ofstream out(output,ios::binary);
                check(bool(out.write((char*)r.output.data(),OLEN)),"writing output");
            }
            r.print(detail,chrono::duration<double>(chrono::steady_clock::now()-start).count());
        }
    } catch(const exception& e) {
        cerr<<"runner: "<<e.what()<<endl;
        return 1;
    }
}
