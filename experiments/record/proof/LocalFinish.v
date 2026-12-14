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
From Candidate.Round Require Import Mapped Charge Meter MeterCall Quiet MeasuredPhase.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import ParseBreak Reduced RollOption.
Lemma validation_cost m b: Quiet.free m->scan m Reduced.entry=Some b->StageBudget phaseB b.
Proof.
 intros M H i G s P k o e C (r&t&A&Z&F&Ev).
 pose proof (MeasuredPhase.scanned _ _ M _ _ H) as K.
 rewrite evaluate_unfold in A;cbn [evaluate_body OPT_MMAP code set_clock] in A.
 rewrite (Reduced.top _ _ P) in A. cbn [clock set_clock] in A.
 destruct (k=?0);[injection A as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in A.
 unfold phaseB,stage.
 destruct (evaluate (Reduced.entry,_)) as [z u] eqn:J.
 assert (R:z<>Some panSem.TimeOut).
 2:{ specialize (K (set_locals FEMPTY (dec_clock (set_clock k s))) _ _ (proper_ready _ _ P) J R).
     rewrite Quiet.silent,N.add_0_r in K;exact K. }
 intro E;subst z;injection A as U V;subst;contradiction.
Qed.
