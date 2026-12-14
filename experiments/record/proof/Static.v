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
From Candidate.Round Require Import Mapped Charge Progress Under Progressive Estimate Sweep Knowledge.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Fixpoint budget (m:Table) (h:Info) (p:prog 64) : option N :=
 match p with
 | Dec x _ e q => budget m (replace h x (known h e)) q
 | Seq p q => joinCost N.add (budget m h p) (budget m (update h p) q)
 | If _ p q => joinCost N.max (budget m h p) (budget m h q)
 | While e q => match plan e q,budget m blank q with
    | Some c,Some b => Some (reserve h c q*(1+b)) | _,_ => None end
 | DecCall x _ f _ q => joinCost N.add (enter (m f)) (budget m (replace h x None) q)
 | _ => estimate m p end.
Definition static (m:Table) := budget m blank.
Lemma alternative P e p q a b : under P p a -> under P q b ->
 under P (If e p q) (N.max a b).
Proof.
 intros H K s C I. specialize (H _ C I);specialize (K _ C I).
 rewrite evaluate_unfold;cbn [evaluate_body]. destruct (eval s e) as [[[w]| | ]|];
 try (cbn [snd];lia). destruct (negb _);lia.
Qed.
Lemma no_facts p b : under (facts blank) p b -> bound p b.
Proof. intros H s A;exact (H _ A (blank_ok s)). Qed.
Theorem budget_ok m : menu m -> forall p h b, budget m h p=Some b -> under (facts h) p b.
Proof.
 intros M. fix IH 1. intros p h b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [budget] in E.
 all: try solve [apply forget;exact (estimate_sound _ M _ _ E)].
 - eapply define_under;[intros s v;exact (known_dec h s x e v)|exact (IH _ _ _ E)].
 - destruct (budget m h p) as [a|] eqn:A,(budget m (update h p) q) as [c|] eqn:B;
   inversion E; subst. eapply sequence;[exact (IH _ _ _ A)|intros s t _;exact (update_ok h p s t)|exact (IH _ _ _ B)].
 - destruct (budget m h p) as [a|] eqn:A,(budget m h q) as [c|] eqn:B;
   inversion E; subst. apply alternative;apply IH;assumption.
 - destruct (plan e q) as [c|] eqn:G;[|discriminate E].
   destruct (budget m blank q) as [a|] eqn:A;[|discriminate E]. injection E as E;subst.
   eapply priced_loop;[exact G|apply no_facts;apply IH,A].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (budget m (replace h x None) q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply (call_under _ _ _ _ _ _ _ _ _ (fun _=>True));[exact (M _ _ G)| | |exact (IH _ _ _ A)].
   + intros ? ? ? ? ? ? ? ? ? ? ? ?;exact I.
   + intros s t v H _. apply shifted;[exact H|discriminate].
Qed.
Theorem static_sound : valid static.
Proof. intros m M p b E;apply no_facts;exact (budget_ok _ M _ _ _ E). Qed.
Ltac derive ok :=
 match goal with
 | |- bound ?p ?b =>
  let t:=type of ok in
  lazymatch t with menu ?m=>
   let v:=eval vm_compute in (static m p) in
   lazymatch v with
   | Some ?a => exact (static_sound m ok p a (eq_refl (Some a) <: static m p=Some a))
   | None=>fail "no static price"
   end end
 end.
