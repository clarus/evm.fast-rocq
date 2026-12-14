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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.
Lemma code_frame_new : FLOOKUP installed (strlit "frame_new")=binding guestFn_frame_new.
Proof. exact (eq_refl (binding guestFn_frame_new) <: FLOOKUP installed (strlit "frame_new")=binding guestFn_frame_new). Qed.
Definition stack_mark :=strlit "stack_mark".
Definition mem_mark :=strlit "mem_mark".
Definition stk :=strlit "stk".
Definition first :=issue (strlit "memzero") [ref item;lit 280].
Definition cap :=Panop Mul [lit 32;lit 32] :exp 64.
Definition build p :=DecCall stack_mark One (strlit "scratch_mark") []
 (DecCall mem_mark One (strlit "frame_mem_mark") []
 (DecCall item One ArenaNew.scratch [lit 280] p)).
Lemma program :routine guestFn_frame_new=build tail.
Proof. reflexivity. Qed.
Lemma mapped s a w t v :proper s->has item a s->has stack_mark w s->
 run tail s (Some (panSem.Return v)) t->Mapped.mapped (plus a 208).
Proof.
 intros P A B E.
 destruct (NoReturn.last first _ _ _ _ eq_refl E) as (u&G&H).
 pose proof (outcome_ok _ _ _ _ P G) as C.
 destruct (FrameCall.regular _ _ _ _ P G) as (vs&d&K&Y&->).
 set (s0:=set_locals (locals s) d) in *.
 destruct (Terminal.returned stk One ArenaNew.scratch [cap] _ _ _ _ C H)
   as (xs&x&h&b&F&T&_&U&_).
 set (s1:=Meter.later s0 stk x h) in *.
 destruct (NoReturn.last (SpineWrite.put item 208 (ref stack_mark)) _ _ _ _ eq_refl U)
   as (z&D&_).
 assert (A1:has item a s1) by exact (CellVars.later s0 h stk item _ _ ltac:(discriminate) A).
 assert (B1:has stack_mark w s1) by exact (CellVars.later s0 h stk stack_mark _ _ ltac:(discriminate) B).
 exact (proj1 (proj2 (SpineWrite.store _ _ _ s1 _ _ _ _
   (from_end s0 _ _ _ _ C T) A1 (var _ _ _ B1) D))).
Qed.
Lemma no_wrap a :Mapped.mapped (plus a 208)->w2n a+280<2^64.
Proof.
 intros M. unfold Mapped.mapped,Mapped.lo,Mapped.hi,plus,word_add in M.
 rewrite w2n_n2w in M. change (dimword 64) with (2^64) in M.
 change (w2n (W 208)) with 208 in M.
 pose proof (word_span a).
 destruct (N.lt_ge_cases (w2n a+208) (2^64)).
 - rewrite N.mod_small in M by lia;lia.
 - assert (D:(w2n a+208) mod 2^64=w2n a+208-2^64).
   { symmetry;apply N.mod_unique with (q:=1);lia. }
   rewrite D in M;lia.
Qed.
Definition fresh m a :=room m (w2n a) /\ Buffer.area a 280.
Theorem body_ok s t v :proper s->run (build tail) s (Some (panSem.Return v)) t->
 exists a,v=V a /\ fresh (image t) a.
Proof.
 intros P E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ P E) as (vs&[[w]| |]&u&d&_&G&Z&H&->);try discriminate Z.
 set (s0:=Meter.later s stack_mark (V w) u) in *.
 assert (C:proper s0) by exact (from_end s _ _ _ _ P G).
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C H) as (vs1&x&u1&d1&_&G1&_&H1&->).
 set (s1:=Meter.later s0 mem_mark x u1) in *.
 assert (C1:proper s1) by exact (from_end s0 _ _ _ _ C G1).
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C1 H1) as (vs2&y&u2&d2&V0&G2&_&H2&->).
 injection V0 as <-.
 destruct (ArenaNew.first s1 280 _ _ C1 G2) as (a&->&J&L).
 set (s2:=Meter.later s1 item (V a) u2) in *.
 assert (C2:proper s2) by exact (from_end s1 _ _ _ _ C1 G2).
 assert (A:has item a s2) by apply WordData.local.
 assert (B:has stack_mark w s2).
 { apply CellVars.later;[discriminate|]. apply CellVars.later;[discriminate|apply WordData.local]. }
 destruct (NewPointer.paid s2 _ _ _ C2 J A H2) as [-> R0].
 exists a;split;[reflexivity|split;[exact R0|split;[apply no_wrap;exact (mapped _ _ _ _ _ C2 A B H2)|exact L]]].
Qed.
Definition name :=strlit "frame_new".
Theorem returned s vs t v :proper s->from s name vs (Some (panSem.Return v)) t->
 exists a,v=V a /\ fresh (image t) a.
Proof.
 intros P (p&l&ret0&L&G&_). unfold lookup_code,name in L;rewrite code_frame_new in L.
 cbn [Witness.binding guestFn_frame_new] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 match type of G with run _ ?u _ _=>exact (body_ok u _ _ P G) end.
Qed.
