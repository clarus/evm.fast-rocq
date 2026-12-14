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
Definition match_name (g f:funname) := bool_decide (f=g).
Definition hashing := match_name htr.
Definition validation := match_name verify.
Lemma disjoint f : hashing f=true -> validation f=false.
Proof.
 unfold hashing,validation,match_name.
 rewrite bool_decide_spec. intros H;subst.
 reflexivity.
Qed.
Lemma split_piece f c d :
 piece target f c d=piece hashing f c d+piece validation f c d.
Proof.
 unfold piece. change (target f) with (hashing f || validation f)%bool.
 destruct (hashing f) eqn:E.
 - rewrite (disjoint _ E). cbn [orb]. lia.
 - destruct (validation f);cbn [orb];lia.
Qed.
Lemma split_calls {F} p : forall s:state 64 F,
 observe target p s=observe hashing p s+observe validation p s.
Proof.
 induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |];intros s;cbn [observe];try reflexivity.
 - destruct (eval s e);[|reflexivity]. destruct (bool_decide _);[apply IH|reflexivity].
 - rewrite A. destruct (evaluate (p,s)) as [[r|] u];[lia|rewrite B;lia].
 - destruct (eval s e) as [[[w]| | ]|];try reflexivity. destruct (negb _);[apply A|apply B].
 - apply split_piece.
 - destruct (OPT_MMAP _ _) as [args|];[|reflexivity].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|reflexivity].
   destruct (clock s=?0);[reflexivity|]. destruct (evaluate (p,_)) as [r u].
   rewrite split_piece. destruct r as [[| | | |v| | ]|];try lia.
   destruct (_ && _)%bool;[rewrite IH|];lia.
Qed.
Definition phaseA := stage hashing.
Definition phaseB := stage validation.
Theorem top_bound i s k o e : ready i s -> Minimal s entryName k o e ->
 k <= 940783947759321352322 + phaseA s k + phaseB s k.
Proof.
 intros R M. pose proof (main_bound _ _ _ _ _ R M) as B.
 unfold stage in B. rewrite split_calls in B. change overhead with 940783947759321352322 in B.
 unfold phaseA,phaseB,stage;lia.
Qed.
Definition StageBudget (p:state 64 HostMemory -> N -> N) b :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events -> p s k<=b.
Theorem pieces a b : StageBudget phaseA a -> StageBudget phaseB b ->
 EntryBudget (940783947759321352322+a+b).
Proof.
 intros A B i G s R k o e C M. specialize (A _ G _ R _ _ _ C M). specialize (B _ G _ R _ _ _ C M).
 pose proof (top_bound _ _ _ _ _ R M);lia.
Qed.
