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
From Candidate.Round Require Import Mapped Progress Affine Access Buffers PairInput CopySpan CopyReturn Requirement Halve Bindings Merkle.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck Propagate InputGuard.
Definition output := strlit "out".
Definition cold := (n2w (2^30):word 64).
Definition not_cold w := w<>cold.
Definition size32 := Panop Mul [ref lim;lit 32].
Lemma too_long x y : on_pass lim not_cold (Call (Some (None,None)) copyName [x;y;size32]).
Proof.
 intros s w u C W E H;subst w.
 assert (A : eval s size32=Some (ValWord (n2w (2^35)))).
 { unfold has in W;cbn [size32 ref lit eval OPT_MMAP]. rewrite W. reflexivity. }
 pose proof (proj2 (copy_effect _ _ _ _ (2^35) _ _ C A ltac:(lia) E I));lia.
Qed.
Lemma skip_zero e p : e=Cmp Equal (ref lim) (lit 0) ->
 requires lim not_cold (If e p Skip).
Proof.
 intros -> s w v t C W E H;subst w.
 rewrite evaluate_unfold in E;cbn [evaluate_body ref lit eval] in E.
 unfold has in W. rewrite W in E.
 change (evaluate (Skip,s)=(Some (panSem.Return v),t)) in E.
 exact (no_skip _ _ _ E).
Qed.
Theorem capacity : requires lim not_cold (routine guestFn_merkleize).
Proof.
 cbn [routine guestFn_merkleize body].
 do 3 (apply Requirement.keep_call;[discriminate|]).
 apply Requirement.chain;[apply skip_zero;reflexivity|reflexivity|].
 apply Requirement.keep_call;[discriminate|].
 apply Requirement.keep_var;[discriminate|].
 apply Requirement.keep_call;[discriminate|].
 apply Requirement.first;[apply no_call|apply too_long].
Qed.
Ltac cannot_finish :=
 repeat first [apply InputGuard.chain|apply Propagate.no_loop|apply Propagate.no_if|
 apply Propagate.no_dec|apply Propagate.no_call|apply Propagate.no_store|
 apply Propagate.no_byte|apply Propagate.no_assign|apply Propagate.no_skip].
Ltac preserve_prefix :=
 first [apply Requirement.keep_call;[discriminate|]|
        apply Requirement.keep_var;[discriminate|]|
        apply Requirement.before;[solve [cannot_finish]|reflexivity|]].
Lemma output_copy y q : requires output mapped
   (Seq (Call (Some (None,None)) copyName [ref output;y;lit 32]) q).
Proof. apply Requirement.first;[apply no_call|apply permit,copy32]. Qed.
Theorem result_address : requires output mapped (routine guestFn_merkleize).
Proof.
 cbn [routine guestFn_merkleize body].
 do 3 (apply Requirement.keep_call;[discriminate|]).
 apply Requirement.chain;[apply alternatives;[apply output_copy|apply vacuous,no_skip]|reflexivity|].
 do 9 preserve_prefix.
 apply output_copy.
Qed.
Lemma invoke x y z out s r t : proper s ->
 evaluate (Call (Some (None,None)) treeName [x;y;z;out],s)=(r,t) -> stays r ->
 (eval s y=Some (ValWord cold) -> False) /\ reads s out.
Proof.
 intros C E R. destruct (if_returns _ _ _ _ _ C E R) as (args&q&loc&ret&v&u&A&L&G&_).
 cbn [OPT_MMAP] in A.
 destruct (eval s x) as [a|],(eval s y) as [b|] eqn:Y,(eval s z) as [c|],(eval s out) as [d|] eqn:D;
   try discriminate A.
 injection A as V;subst args.
 unfold lookup_code,treeName in L. rewrite code_merkleize in L.
 change (binding guestFn_merkleize) with
 (Some ([(strlit "p",One);(lim,One);(strlit "limit",One);(output,One)],(routine guestFn_merkleize,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool eqn:B in L;[|discriminate L].
 injection L as Q U T;subst q loc ret.
 split.
 - intros H;injection H as H;subst b.
   match type of G with evaluate (_,?st)=_ =>
     exact (capacity st cold v u C ltac:(reflexivity) G eq_refl) end.
 - destruct d as [[w]| | ].
   2,3: apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;
     repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;discriminate.
   + exists w;split;[exact D|]. match type of G with evaluate (_,?st)=_ =>
     exact (result_address st w v u C ltac:(reflexivity) G) end.
Qed.
Theorem out_hit x y z a : touch (Call (Some (None,None)) treeName [x;y;z;a]) a.
Proof. intros s C r t E R. exact (proj2 (invoke _ _ _ _ _ _ _ C E R)). Qed.
