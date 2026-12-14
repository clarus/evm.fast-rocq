// Optional experiment. This is included inside Run. A trace is valid at one
// fixed PC in the immutable ROM. It has no host calls. Match every initial
// register and RAM byte read before it is written, including all addresses,
// branch operands and the return link. Replay only the bytes actually written.
// No hash equality, predicted loop count or timing extrapolation is used.
struct Word {
    U addr=0, read=0, written=0, before=0, after=0;
};
struct Trace {
    U steps=0, ret=0, unmatched=0;
    vector<Word> regs, mem;
    array<Counts,880> fn{};
    vector<U> isa;
};
#ifdef PAIR
// One immutable ROM per process. Matching still checks every live input on
// each invocation, even when the previous trace came from the other block.
inline static vector<Trace> traces;
#else
vector<Trace> traces;
#endif
size_t initial_traces=traces.size();
vector<U> reused=vector<U>(code.kinds.size());
U trace_hits=0,trace_steps=0;

bool matches(const Trace &tr) {
    for(const Word &w:tr.regs)
        if((x[w.addr]^w.before)&w.read) return false;
    for(const Word &w:tr.mem)
        if(w.read && ((load(data(w.addr,8))^w.before)&w.read)) return false;
    return true;
}
void apply_trace(const Trace &tr) {
    for(const Word &w:tr.regs)
        if(w.written) x[w.addr]=w.after;
    for(const Word &w:tr.mem) if(w.written) {
        B *p=data(w.addr,8);
        U v=(load(p)&~w.written)|(w.after&w.written);
        memcpy(p,&v,8);
    }
    pc=tr.ret;
    trace_steps+=tr.steps;
    ++trace_hits;
}
void record_trace(Trace &tr) {
    array<Word,32> regs{};
    for(int i=1;i<32;i++) { regs[i].addr=i; regs[i].before=x[i]; }
    unordered_map<U,Word> ram_words;
    Profile sample;
    tr.isa.resize(code.kinds.size());
    tr.ret=x[1];
    check(tr.ret!=pc,"recursive trace");
    while(pc!=tr.ret) {
        check(pc>=ENTRY && pc<ENTRY+CODE && !(pc&3),"foreign step in trace");
        int i=(pc-ENTRY)/4;
        const Ins &m=code.ops[i];
        check(!m.io.width && m.sec!=595 && tr.steps<500000000,"trace boundary");
        bool enter=i==code.start[m.sec] || (m.sec!=sample.current && i==code.start[m.sec]+4);
        if(m.sec!=sample.current || enter) sample.visit(m.sec,enter,tr.steps,x[10]);
        uint32_t w=load(&code.rom[pc-PC],4);
        int op=w&127, a=(w>>15)&31, b=(w>>20)&31, d=(w>>7)&31;
        if(op!=23 && op!=55 && op!=111) regs[a].read|=~regs[a].written;
        if(op==51 || op==35 || op==99) regs[b].read|=~regs[b].written;
        if(op!=35 && op!=99 && d) regs[d].written=~U(0);
        if(op==3 || op==35) {
            U imm=I(int32_t(w)>>20);
            U addr=x[a]+(op==3?imm:((imm&~31ull)|d));
            U size=((w>>12)&7)==3?8:1;
            check(size==1 || !(addr&7),"unaligned trace address");
            if(!(op==3 && addr>=PC && addr<=PC+code.rom.size()-size)) {
                U aligned=addr&~7ull;
                auto [it,inserted]=ram_words.try_emplace(aligned);
                Word &z=it->second;
                if(inserted) { z.addr=aligned; z.before=load(data(aligned,8)); }
                U mask=size==8?~U(0):U(255)<<(8*(addr&7));
                if(op==3) z.read|=mask&~z.written;
                else z.written|=mask;
            }
        }
        one();
        ++tr.steps;
        ++tr.isa[m.kind];
    }
    sample.finish(tr.steps,false);
    tr.fn=sample.fn;
    tr.unmatched=sample.misses;
    for(int j=1;j<32;j++) {
        Word &w=regs[j];
        if(!w.written && !w.read) continue;
        w.after=x[j];
        tr.regs.push_back(w);
    }
    check(regs[1].read,"trace return link");
    for(auto &[addr,w]:ram_words) {
        w.after=load(data(addr,8));
        tr.mem.push_back(w);
    }
}
void replay_mul() {
    check(code.name[784]=="g2_mul","trace entry");
    prof.flush(t);
    const Trace *tr=nullptr;
    for(const auto &candidate:traces) if(matches(candidate)) {
        apply_trace(candidate);
        tr=&candidate; break;
    }
    if(!tr) {
        check(traces.size()<1024,"too many distinct traces");
        traces.emplace_back();
        record_trace(traces.back());
#ifdef PAIR
        if(traces.size()%20==0) cerr<<"traces recorded "<<traces.size()<<", hits "<<trace_hits
            <<", target steps "<<t<<endl;
#endif
        tr=&traces.back();
    }
    for(size_t j=0;j<tr->isa.size();j++) reused[j]+=tr->isa[j];
    for(size_t j=0;j<tr->fn.size();j++) {
        prof.fn[j].calls+=tr->fn[j].calls;
        prof.fn[j].self+=tr->fn[j].self;
        prof.fn[j].total+=tr->fn[j].total;
    }
    prof.misses+=tr->unmatched;
    prof.costs[Precompile]+=tr->steps;
    prof.last=t+=tr->steps;
}
