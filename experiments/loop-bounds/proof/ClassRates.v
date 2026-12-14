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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Definition repeat_cost (r:Scheme) xs e p b :=
 if b=?0 then Some 0 else
 match cap xs (While e p) with
 | Some n=>Some (n*b)
 | None=>match turns r e p b with Some n=>Some (n*b)|None=>None end end.
Lemma repeat_valid (rule:Scheme) xs e p b A c : lives xs -> repeat_cost rule xs e p b=Some c ->
 spent A p b -> spent (total A) (While e p) c.
Proof.
 intros M H B. unfold repeat_cost in H. destruct (b=?0) eqn:Z.
 - apply N.eqb_eq in Z. injection H as H. subst b c. apply Population.free,B.
 - destruct (cap xs (While e p)) as [n|] eqn:C.
   + injection H as H. subst c. exact (Population.priced _ _ _ _ _ (quota _ _ _ M C) B).
   + destruct (turns _ _ _ _) as [n|] eqn:K;[|discriminate H]. injection H as H. subst c.
     destruct (evidence _ _ _ _ _ K) as [R E]. exact (Population.priced _ _ _ _ _ (ranked _ _ _ _ E) B).
Qed.
Section Cost.
Variable rule:Scheme.
Variable sites:list instance.
Variable select:N->N.
Variable fees:Table.
Variable ceilings:Table.
Fixpoint bound p : option N :=
 match p with
 | Seq l r=>joinCost N.add (bound l) (bound r)
 | If _ l r=>joinCost N.max (bound l) (bound r)
 | Dec _ _ _ a=>bound a
 | DecCall _ _ f _ a=>joinCost N.add (ceilings f) (bound a)
 | Call (Some (_,Some (_,(_,q)))) f _=>joinCost N.add (ceilings f) (bound q)
 | Call _ f _=>ceilings f
 | While e q=>match bound q with
   | Some b=>repeat_cost rule sites e q (select (weight observe_all fees e q)+b)
   | None=>None end
 | _=>Some 0 end.
Definition measure D := Classes.counts observe_all select fees D.
Theorem prove D : lives sites->fits D ceilings->forall p b,bound p=Some b->spent (measure D) p b.
Proof.
 intros X M. fix IH 1. intros p b H s L.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f args|x sh f args q| | | | | | |];
 unfold measure;cbn [Classes.counts];try apply N.le_0_l;cbn [bound] in H.
 - exact (declared _ _ _ _ _ _ (IH q b H) s L).
 - destruct (bound p) as [a|] eqn:A,(bound q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. exact (Boundaries.sequence _ _ _ _ _ (IH p a A) (IH q c C) s L).
 - destruct (bound p) as [a|] eqn:A,(bound q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. exact (Boundaries.branch _ _ _ _ _ _ (IH p a A) (IH q c C) s L).
 - destruct (bound q) as [a|] eqn:A;[|discriminate H].
   refine (repeat_valid _ _ _ _ _ _ _ X H _ s L).
   intros u P. apply N.add_le_mono_l. exact (IH q a A u P).
 - destruct k as [[vk [[id [y q]]|]]|];try exact (Boundaries.probe _ _ _ _ _ _ M H s L).
   destruct (ceilings f) as [a|] eqn:A,(bound q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. destruct (OPT_MMAP _ _) as [vs|] eqn:V;[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
   destruct (clock s=?0) eqn:Z;[apply N.le_0_l|]. apply N.add_le_mono.
   + exact (Boundaries.lookup _ _ _ _ _ _ _ _ _ _ M A G L (invoke _ _ _ _ _ _ _ _ V G Z)).
   + destruct (evaluate (p,_)) as [[[| | | | |eid v| ]|] u] eqn:E;try apply N.le_0_l.
     destruct (bool_decide _) eqn:T;[|apply N.le_0_l]. destruct (FLOOKUP _ _) eqn:F;[|apply N.le_0_l].
     destruct (_ && _)%bool eqn:B;[|apply N.le_0_l].
     exact (IH q c C _ (Successor.next _ _ _ _ L (Seen.caught _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V G Z E T F B))).
 - destruct (ceilings f) as [a|] eqn:A,(bound q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. exact (Boundaries.binding _ _ _ _ _ _ _ _ _ _ M A (IH q c C) s L).
Qed.
End Cost.
