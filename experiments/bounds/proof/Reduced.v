From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import MainBranches Tight.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
Definition htr := strlit "htr_new_payload_request".
Definition verify := strlit "verify_stateless_new_payload".
Definition target (f:funname) : bool := bool_decide (f=htr) || bool_decide (f=verify).
Definition entry := routine guestFn_main.
Definition allowance := Eval vm_compute in (residual target readyTable entry).
Eval vm_compute in allowance.
Lemma evaluated : residual target readyTable entry = allowance.
Proof. vm_cast_no_check (eq_refl allowance). Qed.
Definition overhead := match allowance with Some b => 1+b | None => 0 end.
Lemma priced : allowance=Some (overhead-1).
Proof. reflexivity. Qed.
Theorem top i : forall (s:state 64 HostMemory), ready i s ->
 lookup_code (code s) entryName ([]:list (v 64)) = Some (entry,(FEMPTY,One)).
Proof.
 intros s R. rewrite (ready_code _ _ R).
 assert (B : FLOOKUP installed entryName = binding guestFn_main)
   by exact (eq_refl (binding guestFn_main) <: FLOOKUP installed entryName = binding guestFn_main).
 unfold lookup_code. rewrite B.
 cbn [binding guestFn_main]. destruct (_ && _)%bool eqn:G;[reflexivity|].
 cbn [params] in G. apply Bool.andb_false_iff in G as [J|J];[discriminate J|].
 match type of J with bool_decide ?P = false => assert (K:bool_decide P=true) by (apply bool_decide_spec;constructor) end;congruence.
Qed.
Local Opaque installed entry.
Definition stage (focus:Focus) (s:state 64 HostMemory) k :=
 observe focus entry (set_locals FEMPTY (dec_clock (set_clock k s))).
Theorem main_bound i s k o e : ready i s -> Minimal s entryName k o e ->
 k <= overhead + stage target s k.
Proof.
 intros R (r&u&H&Z&_).
 rewrite evaluate_unfold in H. cbn [evaluate_body OPT_MMAP code set_clock] in H.
 rewrite (top i s R) in H. cbn [clock set_clock] in H.
 destruct (k=?0) eqn:B;[apply N.eqb_eq in B;lia|].
 rewrite fix_clock_evaluate in H.
 pose proof (charged target readyTable ready_sound entry _ (eq_trans evaluated priced)
   (set_locals FEMPTY (dec_clock (set_clock k s))) (ready_code _ _ R)) as D.
 unfold stage. destruct (evaluate (entry,_)) as [[[| | | |v| | ]|] t] eqn:Q;
    cbn [clock set_locals dec_clock set_clock snd] in D.
 all: assert (O : 0<overhead) by reflexivity.
 all: try destruct (negb _) eqn:T;injection H as A U;subst r u;
    cbn [clock set_locals empty_locals] in Z;lia.
Qed.
