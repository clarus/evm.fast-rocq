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
From Candidate.Round Require Import Mapped Charge Progress Buffers Estimate Knowledge Meter MeterCall Invoice Quiet Scoped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Fixpoint budget (m:Table) (h:Info) (p:prog 64) : option N :=
 match p with
 | Dec x _ e q => budget m (replace h x (known h e)) q
 | Seq p q => joinCost N.add (budget m h p) (budget m (update h p) q)
 | If _ p q => joinCost N.max (budget m h p) (budget m h q)
 | While e q => match plan e q,budget m Knowledge.blank q with
    | Some c,Some b => Some (reserve h c q*(1+b)) | _,_ => None end
 | DecCall x _ f _ q => joinCost N.add (enter (m f)) (budget m (replace h x None) q)
 | _ => match estimate emptyTable p with
         | Some b => Some b | None => Invoice.price noLoops m p end end.
Definition rate (m:Table) := budget m Knowledge.blank.
Lemma counted h e p c b : plan e p=Some c -> Meter.finite p b ->
 scoped (facts h) (While e p) (reserve h c p*(1+b)).
Proof.
 intros C. apply (Scoped.loop _ (fun _=>True) _ _ (credit c p)).
 - intros s P A;split;[exact I|apply reserve_ok,A].
 - intros s P _ G _. destruct (certified _ _ _ C s G) as [L D].
   split;[exact L|]. intros t [_ (r&E&X)] _;split;[exact I|exact (D r t E X)].
Qed.
Definition admissible (test:Table -> prog 64 -> option N) :=
 forall m,free m -> forall p b,test m p=Some b->Meter.finite p b.
Lemma elementary m p b : free m ->
 (match estimate emptyTable p with
         | Some n => Some n | None => Invoice.price noLoops m p end)=Some b ->
 Meter.finite p b.
Proof.
 intros M H. destruct (estimate emptyTable p) as [a|] eqn:A.
 - injection H as H;subst. apply promote;exact (estimate_sound _ Charge.empty _ _ A).
 - apply exact_cost. exact (Invoice.priced _ _ _ M (no_ok _) _ _ H).
Qed.
Theorem budget_ok m : free m -> forall p h b, budget m h p=Some b -> scoped (facts h) p b.
Proof.
 intros M. fix IH 1. intros p h b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [budget] in E.
 all: try solve [apply weaken; eapply (elementary m);[exact M|exact E]].
 - eapply Scoped.dec;[intros s v;exact (known_dec h s x e v)|exact (IH _ _ _ E)].
 - destruct (budget m h p) as [a|] eqn:A,(budget m (update h p) q) as [c|] eqn:B;
   inversion E; subst. eapply Scoped.seq;[exact (IH _ _ _ A)|intros s t _;exact (update_ok h p s t)|exact (IH _ _ _ B)].
 - destruct (budget m h p) as [a|] eqn:A,(budget m h q) as [c|] eqn:B;
   inversion E; subst. apply Scoped.branch;apply IH;assumption.
 - destruct (plan e q) as [c|] eqn:G;[|discriminate E].
   destruct (budget m Knowledge.blank q) as [a|] eqn:A;[|discriminate E]. injection E as E;subst.
   eapply counted;[exact G|eapply no_test;[intros;apply blank_ok|apply IH,A]].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (budget m (replace h x None) q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply Scoped.after;[exact (M _ _ G)| |exact (IH _ _ _ A)].
   intros s v t H. apply shifted;[exact H|discriminate].
Qed.
Theorem rate_ok : admissible rate.
Proof. intros m M p b E;eapply no_test;[intros;apply blank_ok|exact (budget_ok _ M _ _ _ E)]. Qed.
Ltac derive ok :=
 match goal with
 | |- Meter.finite ?p ?b =>
  let t:=type of ok in
  lazymatch t with free ?m=>
   let v:=eval vm_compute in (rate m p) in
   lazymatch v with
   | Some ?a => exact (rate_ok m ok p a (eq_refl (Some a) <: rate m p=Some a))
   | None=>fail "no price"
   end end
 end.
Ltac use_entry ok :=
 lazymatch goal with
 | |- Meter.finite (DecCall _ _ ?f _ _) _ =>
  let t:=type of ok in lazymatch t with free ?m =>
  let b:=eval vm_compute in (m f) in
  lazymatch b with Some ?a=>eapply Quiet.after;
   [exact (ok f a (eq_refl (Some a) <: m f=Some a))|] end end
 end.
Ltac separate ok :=
 first [derive ok|
 lazymatch goal with
 | |- Meter.finite (Seq _ _) _ => eapply Quiet.seq;[separate ok|separate ok]
 | |- Meter.finite (Dec _ _ _ _) _=> apply Quiet.dec;separate ok
 | |- Meter.finite (DecCall _ _ _ _ _) _ => use_entry ok;separate ok
 | |- Meter.finite (If _ _ _) _ => eapply Quiet.branch;[separate ok|separate ok]
 | |- Meter.finite (While _ _) _ => idtac
 end].
