From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).

Definition heap := HeapRoom.hp.
Definition arena := Spine.arena.
Definition frame := Partition.frame.
Definition line := Partition.line.
Definition limit := 2965299200.
Definition save := strlit "heap_mark".
Definition free := strlit "heap_release".
Definition reset := strlit "mem_init".
Definition fnew := strlit "frame_mem_alloc".
Definition fback := strlit "frame_mem_release".
Definition sback := strlit "scratch_release".
Definition special := [HeapExact.addr;SpineAlloc.alloc;fnew;save;free;fback;sback].
(* The first flag requests a proof for both arenas. The number gives a lower bound on every saved heap mark in the current invocation. *)
Definition good_ptr wide w := snd wide<=w2n w<=line /\ w2n w mod 8=0.
Definition heap_ok wide s := exists w,HeapExact.heap s w /\ good_ptr wide w.
Definition edges a b := line<=w2n a<=w2n b /\ w2n b<=limit /\ w2n a mod 8=0 /\ w2n b mod 8=0.
Definition high s := exists a b,FrameFields.ptr (image s) frame a /\ Spine.cursor s b /\ edges a b.
Definition inv wide s := heap_ok wide s /\ (fst wide=true->high s).
Definition captured wide ks s := forall key,In key ks->exists w,has key w s /\ good_ptr wide w.
Definition env wide ks s := inv wide s /\ captured wide ks s.
Definition post wide ks r t := inv wide t /\ (Motion.returns r->captured wide ks t).
Definition stores_return wide f r :=
 f=save->forall v,r=Some (panSem.Return v)->exists w,v=V w /\ good_ptr wide w.
Definition legal wide f vs := f=free ->exists w,vs=[V w] /\ good_ptr wide w.
Definition effect wide f r t := inv wide t /\ stores_return wide f r.
Definition unmarked ks key := if in_dec Syntax.names key ks then false else true.
Definition open_key ks kind key := match kind with
 | Local=>unmarked ks key
 | Global=>unmarked [heap;frame;arena] key end.
Definition adds ks key f := if bool_decide (f=save) then key::ks else ks.
Definition allowed ks f (xs:list (exp 64)) := negb (bool_decide (f=entryName) || bool_decide (f=reset)) &&
 (if bool_decide (f=free) then
  match xs with [Var Local key]=>negb (unmarked ks key)|_=>false end else true).
Definition dest ks (vk:option (varkind*varname)) := match vk with
 | Some (kind,key)=>open_key ks kind key
 | None =>true end.
Fixpoint guard ks p := match p with
 | Dec key _ _ q => unmarked ks key && guard ks q
 | DecCall key _ f xs q=>allowed ks f xs && unmarked ks key && guard (adds ks key f) q
 | Call (Some (vk,Some (_,(key,q)))) f xs=>allowed ks f xs && dest ks vk && unmarked ks key && guard ks q
 | Call (Some (vk,None)) f xs=>allowed ks f xs && dest ks vk
 | Call None f xs=>allowed ks f xs
 | Seq l q|If _ l q=>guard ks l && guard ks q
 | While _ q=>guard ks q
 | Assign kind key _ =>open_key ks kind key
 | Primitive key _ _| ShMemLoad _ Local key _=>unmarked ks key
 | ShMemLoad _ Global _ _=>false
 | _=>true end%bool.
Fixpoint quiet p :=match p with
 | Seq l q|If _ l q=>(quiet l && quiet q)%bool
 | Dec _ _ _ q|While _ q=>quiet q
 | Call (Some (None,None)) f _=>bool_decide (f=strlit "trap_with")
 | Call _ _ _|DecCall _ _ _ _ _=>false
 | _=>true end.
Definition allowed_body f p :=
 if bool_decide (f=entryName) then true
 else if HeapTest.marked (reset::special) f then quiet p else guard [] p.
Definition checked d := match d with Function fn=>allowed_body (name fn) (panLang.body fn)|_=>true end.
Lemma all :forallb checked guestAst=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma ready s :inv (true,Mapped.lo) s->Partition.pool s.
Proof.
 intros [[w [A [[_ Y] K]]] H]. split;[exists w;auto|].
 intros f F. destruct (H eq_refl) as (a&b&B&C&[D _]).
 change (FrameFields.ptr (image s) frame f) in F.
 unfold FrameFields.ptr in F,B;rewrite B in F;injection F as <-;exact (proj1 D).
Qed.
