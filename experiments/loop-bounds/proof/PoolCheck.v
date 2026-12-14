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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms.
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


Lemma sound wide k :calls wide k->forall p ks,guard ks p=true->holds wide k ks p.
Proof.
 intros M. fix IH 1.
 intros p ks H.
 destruct p as [|key sh e q| | | | | |l q|e l q|e q| | |c0 f xs|key sh f xs q| | | | | | |];
 try solve [apply PoolAtoms.atom_ok;[reflexivity|exact H]];
 cbn [guard] in H;repeat rewrite Bool.andb_true_iff in H.
 - destruct H as [A B]. apply PoolFlow.declare;[exact A|apply IH,B].
 - apply PoolFlow.seq;apply IH;tauto.
 - apply PoolFlow.choose;apply IH;tauto.
 - apply PoolFlow.loop,IH,H.
 - destruct c0 as [[vk [[id [key q]]|]]|];cbn [guard] in H;repeat rewrite Bool.andb_true_iff in H.
   + destruct H as [[[A B] D] T]. apply PoolCall.direct;[exact M|exact A|split;[exact B|split;[exact D|apply IH,T]]].
   + destruct H as [A B]. apply PoolCall.direct;[exact M|exact A|split;[exact B|exact Logic.I]].
   + apply PoolCall.direct;[exact M|exact H|exact Logic.I].
 - destruct H as [[A B] D]. apply PoolCall.bind;[exact M|exact A|exact B|apply IH,D].
Qed.
Definition primitives wide :=
 forall f vs p l ret0 s r t, HeapTest.marked special f=true->live p s->
 lookup_code installed f vs=Some (p,(l,ret0))->locals s=l->
 legal wide f vs->inv wide s->run p s r t->effect wide f r t.
Theorem closed wide :primitives wide->forall k,calls wide k.
Proof.
 intros P k. induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros f vs p l ret0 s r t K U B D N T G J E.
 destruct (HeapTest.marked special f) eqn:X;[exact (P f vs p l ret0 s r t X U B D G J E)|].
 pose proof (PoolFacts.entry _ _ _ _ _ B) as A. unfold allowed_body in A.
 destruct (bool_decide (f=entryName)) eqn:H;[apply bool_decide_spec in H;contradiction|].
 cbn [HeapTest.marked existsb] in A. destruct (bool_decide (reset=f)) eqn:F;[apply bool_decide_spec in F;congruence|].
 change ((if HeapTest.marked special f then quiet p else guard [] p)=true) in A. rewrite X in A.
 split.
 - refine (proj1 (sound wide (clock s) (IH (clock s) K) p [] A s r t (N.le_refl _) U _ E)).
   split;[exact J|intros key H0;contradiction].
 - intros Y;subst f;discriminate X.
Qed.
