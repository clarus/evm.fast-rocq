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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts.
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
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Lemma seq wide k ks p q :holds wide k ks p->holds wide k ks q->holds wide k ks (Seq p q).
Proof.
 intros P Q s r t L U J E. pose proof (Successor.next _ _ _ _ U (Seen.lhs _ _ _)) as V0.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&H)];[exact (P _ _ _ L V0 J Y)|].
 pose proof (evaluate_clock _ _ _ _ (proj1 G)) as B.
 exact (Q u r t ltac:(lia) (Successor.next _ _ _ _ U (Seen.rhs _ _ _ _ (proj1 G))) (PoolFacts.normal _ _ _ (P _ _ _ L V0 J G)) H).
Qed.
Lemma choose wide k ks e p q :holds wide k ks p->holds wide k ks q->holds wide k ks (If e p q).
Proof.
 intros P Q s r t L U J E.
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
 pose proof (Successor.next _ _ _ _ U (Seen.choice _ _ _ _ _ W)) as B.
 destruct (negb _);[exact (P _ _ _ L B J H)|exact (Q _ _ _ L B J H)].
Qed.
Lemma declare wide k ks key sh e p :unmarked ks key=true->
 holds wide k ks p->holds wide k ks (Dec key sh e p).
Proof.
 intros A P s r t L U J E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&Y&H&->).
 apply PoolFacts.drop;[exact A|].
 exact (P (set_var key v s) _ _ L (Successor.next _ _ _ _ U (Seen.scope _ _ _ _ _ _ V0 (eq_sym Y)))
 (conj (proj1 J) (local wide _ _ _ _ A (proj2 J))) H).
Qed.
Lemma loop wide k ks e p :holds wide k ks p->holds wide k ks (While e p).
Proof.
 intros P s. remember (clock s) as n eqn:B;revert s B.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s B r t L U J [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:V0;try reject E.
 destruct (negb _) eqn:T;[|injection E as <- <-;exact (done _ _ _ _ J)].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (D:enabled e s) by (exists w;auto).
 pose proof (Successor.next _ _ _ _ U (Seen.body _ _ _ D)) as Y.
 assert (K0:clock (dec_clock s)<=k) by (cbn [dec_clock set_clock clock];lia).
 pose proof (P _ _ _ K0 Y J (ends _ _ _ _ Y G)) as [X F].
 pose proof (evaluate_clock _ _ _ _ G) as K. cbn [dec_clock set_clock clock] in K. apply N.eqb_neq in Z.
 destruct z as [[]|];try solve [
   exact (IH (clock u) ltac:(lia) u eq_refl r t ltac:(lia)
   (Successor.next _ _ _ _ U (Seen.again _ _ _ _ _ D G eq_refl)) (conj X (F Logic.I)) (conj E H))].
 all:injection E as R1 U1;subst r t;split;[exact X|intros I0;try contradiction;exact (F Logic.I)].
Qed.
