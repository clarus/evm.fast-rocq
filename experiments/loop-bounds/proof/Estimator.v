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
From Candidate.VisitBounds Require Import VisitCap.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).

Section Scan.
Variable select : N->N.
Variable fees : Table.
Variable ceilings : Table.
Fixpoint limit p : option N :=
 match p with
 | Seq l r=>joinCost N.add (limit l) (limit r)
 | If _ l r=>joinCost N.max (limit l) (limit r)
 | Dec _ _ _ a=>limit a
 | DecCall _ _ f _ a=>joinCost N.add (ceilings f) (limit a)
 | Call (Some (_,Some (_,(_,q)))) f _=>joinCost N.add (ceilings f) (limit q)
 | Call _ f _=>ceilings f
 | While e q=>match limit q with
   | Some b=> turns_up e q (select (weight observe_all fees e q)+b)
   | None=>None end
 | _=>Some 0 end.
Definition total_for D p := Classes.counts observe_all select fees D p.
Lemma call_cap D f xs s b : key_limit D ceilings -> ceilings f=Some b->probe D f xs s<=b.
Proof.
 intros M A;unfold probe. destruct (OPT_MMAP _ _);[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|apply N.le_0_l].
 destruct (clock s=?0);[apply N.le_0_l|apply (M f b A)].
Qed.
Theorem prove D : key_limit D ceilings -> forall p b,limit p=Some b -> ceiling (total_for D) p b.
Proof.
 intros M. fix IH 1. intros p b H s.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];
 unfold total_for;cbn [Classes.counts];try apply N.le_0_l;cbn [limit] in H.
 - destruct (eval s e);[|apply N.le_0_l]. destruct (bool_decide _);[apply (IH q b H)|apply N.le_0_l].
 - destruct (limit p) as [a|] eqn:A,(limit q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. apply N.add_le_mono;[apply (IH p a A)|].
   destruct (evaluate (p,s)) as [[r|] t];[apply N.le_0_l|apply (IH q c C)].
 - destruct (limit p) as [a|] eqn:A,(limit q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l.
   destruct (negb _);[eapply N.le_trans;[apply (IH p a A)|apply N.le_max_l]|eapply N.le_trans;[apply (IH q c C)|apply N.le_max_r]].
 - destruct (limit q) as [a|] eqn:A;[|discriminate H].
   eapply single;[exact H|]. intros u. apply N.add_le_mono_l,(IH q a A).
 - destruct k as [[vk [[id [y q]]|]]|];try (apply call_cap;assumption).
   destruct (ceilings f) as [a|] eqn:A,(limit q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. destruct (OPT_MMAP _ _);[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|]. apply N.add_le_mono;[apply (M f a A)|].
   destruct (evaluate (p,_)) as [[[| | | | |eid v| ]|] u];try apply N.le_0_l.
   destruct (bool_decide _);[|apply N.le_0_l]. destruct (FLOOKUP _ _);[|apply N.le_0_l].
   destruct (_ && _)%bool;[apply (IH q c C)|apply N.le_0_l].
 - destruct (ceilings f) as [a|] eqn:A,(limit q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. destruct (OPT_MMAP _ _);[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|]. apply N.add_le_mono;[apply (M f a A)|].
   destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u];try apply N.le_0_l.
   destruct (_ && _)%bool;[apply (IH q c C)|apply N.le_0_l].
Qed.
End Scan.
