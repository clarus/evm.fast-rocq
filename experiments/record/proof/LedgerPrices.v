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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger LedgerCall.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Section Pricing.
Variable rule:Scheme.
Implicit Types (D:Policy) (m:Table).
Theorem priced D m : valid D m -> forall p b,fee rule m p=Some b -> accounted rule m D p b.
Proof.
 intros M. fix IH 1. intros p b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [fee] in E.
 all: try solve [injection E as E;subst;apply promote,leaf;exact I].
 - apply Ledger.dec;apply IH,E.
 - destruct (fee rule m p) as [a|] eqn:A,(fee rule m q) as [c|] eqn:B;
   inversion E; subst. apply Ledger.seq;apply IH;assumption.
 - destruct (fee rule m p) as [a|] eqn:A,(fee rule m q) as [c|] eqn:B;
   inversion E; subst. apply Ledger.branch;apply IH;assumption.
 - destruct (fee rule m q) as [a|] eqn:V;[|discriminate E]. injection E as E;subst b.
   eapply Ledger.loop;[exact V|apply IH,V].
 - destruct k as [[dest [[id [y q]]|]]|];destruct (m f) as [a|] eqn:G;try discriminate E.
   + destruct dest as [[vk z]|];destruct (fee rule m q) as [c|] eqn:K;try discriminate E;
     injection E as E;subst; eapply LedgerCall.caught;[exact (M _ _ G)|apply IH,K|exact (M _ _ G)|apply IH,K].
   + destruct dest as [[vk z]|];injection E as E;subst;eapply LedgerCall.direct;[exact (M _ _ G)|exact I|exact (M _ _ G)|exact I].
   + injection E as E;subst;eapply LedgerCall.direct;[exact (M _ _ G)|exact I].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (fee rule m q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply LedgerCall.after;[exact (M _ _ G)|apply IH,A].
 - injection E as E;subst. exact (promote _ _ _ tick).
Qed.
End Pricing.
