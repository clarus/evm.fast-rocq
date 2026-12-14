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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Triple Meter MeterCall Invoice Attach Static SliceScan Bindings.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling.
Ltac quick ok :=
 let t:=type of ok in
 lazymatch t with valid ?D ?m=>
 lazymatch goal with
 | |- cost _ ?p _ =>
  let b:=eval vm_compute in (Invoice.price noLoops m p) in
  lazymatch b with
  | Some ?a => exact (Invoice.priced D m noLoops ok (no_ok D) p a
      (eq_refl (Some a) <: Invoice.price noLoops m p=Some a))
  | None=>fail "no direct price"
  end
 end end.
Ltac path_price ok :=
 first [quick ok|
 lazymatch goal with
 | |- cost _ (Seq _ _) _ => eapply Meter.seq;[path_price ok|path_price ok]
 | |- cost _ (Dec _ _ _ _) _=> apply Meter.dec;path_price ok
 | |- cost _ (DecCall _ _ ?f _ _) _ =>
  let t:=type of ok in lazymatch t with valid ?D ?m =>
  let b:=eval vm_compute in (m f) in
  lazymatch b with Some ?a=>eapply MeterCall.after;
   [exact (ok f a (eq_refl (Some a) <: m f=Some a))|path_price ok] end end
 | |- cost _ (While _ _) _ =>
   apply promote;
   eapply (Triple.stride _ _ (strlit "txs") ix 16 (n2w 8) 0);
   [unfold hi;lia|apply Access.prefix,test_read,cmp_left,word_read|
     vm_compute;reflexivity|vm_compute;reflexivity|derive sliced_ok]
 end].
Definition computed : {b:N | cost outer (routine guestFn_run_attempt) b}.
Proof. eexists. cbn [routine guestFn_run_attempt body]. path_price outer_ok. Defined.
Definition ticks := Eval vm_compute in proj1_sig computed.
Theorem run : cost outer (routine guestFn_run_attempt) ticks.
Proof.
 assert (B:proj1_sig computed=ticks) by (vm_cast_no_check (eq_refl ticks)).
 rewrite <- B. exact (proj2_sig computed).
Qed.
Eval vm_compute in ticks.
