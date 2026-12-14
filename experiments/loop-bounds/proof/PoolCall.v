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

Lemma bind wide k ks key sh f xs p :calls wide k->allowed ks f xs=true ->unmarked ks key=true->
 holds wide k (adds ks key f) p->holds wide k ks (DecCall key sh f xs p).
Proof.
 intros M A X Q s r t L U J [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|reject E].
 destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ U (Seen.invokeLet _ _ _ _ _ _ _ _ _ _ V0 B Z)) as T.
 pose proof (pay _ _ _ _ _ _ _ _ _ _ _ _ M L (Seen.ok _ _ U) J A V0 B Z T G) as K.
 destruct z as [[| | | |v| | ]|];try solve [reject E|injection E as R D;subst r t;split;[exact (proj1 K)|intros W;contradiction]].
 destruct (_ && _)%bool eqn:R;[|reject E].
 fold (Meter.later s key v u) in E. destruct (evaluate (p,Meter.later s key v u)) as [z t1] eqn:F.
 injection E as R1 D;subst r t.
 pose proof (evaluate_clock _ _ _ _ G) as I. cbn [Meter.entry set_locals dec_clock set_clock clock] in I.
 exact (dec_drop wide ks s t1 key f _ X (Q (Meter.later s key v u) z t1
 ltac:(cbn [Meter.later set_var set_locals clock];lia)
 (Successor.next _ _ _ _ U (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ V0 B Z G R)) (later _ _ _ _ _ _ _ J X K) (conj F H))).
Qed.
Definition output wide ks k
 (c0:option (option (varkind*varname)*option (mlstring*(varname*prog 64)))) :=
 match c0 with
 | None=>True
 | Some (vk,h0)=>dest ks vk=true /\
   match h0 with Some (_,(key,p))=>unmarked ks key=true /\ holds wide k ks p|None=>True end end.
Lemma direct wide k ks c0 f xs :calls wide k->allowed ks f xs=true->output wide ks k c0->
 holds wide k ks (Call c0 f xs).
Proof.
 intros M A Q s r t L U J [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|reject E].
 destruct (lookup_code _ _ _) as [[p [loc ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ U (Seen.invoke _ _ _ _ _ _ _ _ V0 B Z)) as T.
 destruct (pay _ _ _ _ _ _ _ _ _ _ _ _ M L (Seen.ok _ _ U) J A V0 B Z T G) as [K _].
 destruct z as [[| | | |v|id v| ]|];try solve [reject E|injection E as R D;subst r t;split;[exact K|intros W;contradiction]].
 - destruct (negb _);[reject E|]. destruct c0 as [[[[kind key]|] h0]|].
   + destruct (is_valid_value _ _ _ _);[|reject E].
     injection E as R D;subst r t. apply PoolFacts.done;apply PoolFacts.set;[exact (conj K (proj2 J))|exact (proj1 Q)].
   + injection E as R D;subst r t. apply PoolFacts.done;exact (conj K (proj2 J)).
   + injection E as R D;subst r t. split;[exact K|intros W;contradiction].
 - destruct c0 as [[vk [[id0 [key q]]|]]|];try solve [injection E as R D;subst r t;split;[exact K|intros W;contradiction]].
   destruct (bool_decide _) eqn:I;[|injection E as R D;subst r t;split;[exact K|intros W;contradiction]].
   destruct (FLOOKUP _ _) eqn:S;[|reject E]. destruct (_ && _)%bool eqn:X;[|reject E].
   pose proof (evaluate_clock _ _ _ _ G) as Y. cbn [Meter.entry set_locals dec_clock set_clock clock] in Y.
   destruct Q as [_ [W Q]].
   exact (Q (Meter.later s key v u) _ _ ltac:(cbn [Meter.later set_var set_locals clock];lia)
    (Successor.next _ _ _ _ U (Seen.caught _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V0 B Z G I S X))
    (PoolFacts.after _ _ _ _ _ _ J W K) (conj E H)).
Qed.
