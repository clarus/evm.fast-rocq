(** Sensitivity to the empirical target. The two observed numbers enter
    only as design targets. No experimental trace is used as a proof. *)
From Galette Require Import Base.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Uniform Tight Finite ExactMaximum EndToEnd SlimResult SlimScore.
From Candidate Require Import RecordProof FinalFormula.
Open Scope N_scope.
Theorem scale b :
 (price4 b<=observedR <-> b<=1737328) /\
 (price4 b<=10*observedR <-> b<=17373295) /\
 (price4 b<=100*observedR <-> b<=173732967) /\
 (price4 b<=1000*observedR <-> b<=1737329684).
Proof. rewrite SlimResult.linear. unfold observedR. lia. Qed.
Theorem close : value4<=observedR <-> EntryBudget 1737328.
Proof. rewrite source_least. exact (proj1 (scale _)). Qed.
Theorem near : EntryBudget 17373295 ->
 exists n,n<=10*observedR /\ Certificate (priced baselineSubmission n) (finite n).
Proof.
 intro H. exists value4. split;[|exact certificate4].
 apply (proj1 (proj2 (scale _))),source_least,H.
Qed.
Theorem staged_limit :
 3167*observedR<early4 /\ early4<3168*observedR /\ early4<=model4.
Proof.
 split;[reflexivity|]. split;[reflexivity|].
 change (price4 baselineTicks<=price4 (baselineTicks+Envelope.jointPeak)).
 rewrite !SlimResult.linear. lia.
Qed.
Theorem overhead_only x :
 3167*observedR < price4 (baselineTicks+x).
Proof.
 apply (N.lt_le_trans _ early4);[reflexivity|].
 change (price4 baselineTicks<=price4 (baselineTicks+x)).
 rewrite !SlimResult.linear. lia.
Qed.
Corollary staged_cannot_match : 1000*observedR < model4.
Proof.
 destruct staged_limit as (H&_&L). unfold observedR in *;lia.
Qed.
Theorem decoder_requirement (b core:N) :
 price4 (b+core)<=10*observedR ->
 b*316<baselineTicks /\ core<=17373295.
Proof.
 intro H. apply (proj1 (proj2 (scale _))) in H.
 unfold baselineTicks;lia.
Qed.
Theorem design b r : b+200000000*r<=17373295 -> r=0.
Proof. lia. Qed.
