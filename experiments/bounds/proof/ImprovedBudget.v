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
From Candidate Require Import Reduced.
From Candidate Require Import PreciseMain RollOption.
Local Opaque entry.
Definition refinedTicks := 15166606138.
Theorem main_bound i s k o e : ready i s -> Minimal s entryName k o e ->
 k <= refinedTicks + stage target s k.
Proof.
 intros R (r&u&H&Z&_).
 rewrite evaluate_unfold in H. cbn [evaluate_body OPT_MMAP code set_clock] in H.
 rewrite (top i s R) in H. cbn [clock set_clock] in H.
 destruct (k=?0) eqn:B;[apply N.eqb_eq in B;lia|].
 rewrite fix_clock_evaluate in H.
 pose proof (price_main
   (set_locals FEMPTY (dec_clock (set_clock k s))) (ready_code _ _ R)) as D.
 unfold stage. destruct (evaluate (entry,_)) as [[[| | | |v| | ]|] t] eqn:Q;
    cbn [clock set_locals dec_clock set_clock snd] in D.
 all: change outside with 15166606137 in D;unfold refinedTicks.
 all: try destruct (negb _) eqn:T;injection H as A U;subst r u;
    cbn [clock set_locals empty_locals] in Z;lia.
Qed.
Theorem top_bound i s k o e : ready i s -> Minimal s entryName k o e ->
 k <= 15166606138 + phaseA s k + phaseB s k.
Proof.
 intros R M. pose proof (main_bound _ _ _ _ _ R M) as B.
 unfold stage in B. rewrite split_calls in B. change refinedTicks with 15166606138 in B.
 unfold phaseA,phaseB,stage;lia.
Qed.
Theorem pieces a b : StageBudget phaseA a -> StageBudget phaseB b ->
 EntryBudget (15166606138+a+b).
Proof.
 intros A B i G s R k o e C M. specialize (A _ G _ R _ _ _ C M). specialize (B _ G _ R _ _ _ C M).
 pose proof (top_bound _ _ _ _ _ R M);lia.
Qed.
