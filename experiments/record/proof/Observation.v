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
From Candidate.Round Require Import Mapped Charge Progress Estimate Requests.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import ParseBreak Reduced RollOption SmartBudget.
Fixpoint count (focus:Focus) (m:Table) (p:prog 64) : option N :=
 match p with
 | Seq l r => joinCost N.add (count focus m l) (count focus m r)
 | If _ l r => joinCost N.max (count focus m l) (count focus m r)
 | Dec _ _ _ a => count focus m a
 | DecCall _ _ f _ a =>
    joinCost N.add (if focus f then enter (m f) else Some 0) (count focus m a)
 | Call k f xs => if focus f then estimate m (Call k f xs) else Some 0
 | _ => Some 0 end.
Definition observedBound focus p b := forall s,proper s -> observe focus p s<=b.
Lemma direct_estimate focus m k f xs b :
 menu m -> (if (focus:Focus) f then estimate m (Call k f xs) else Some 0)=Some b ->
 observedBound focus (Call k f xs) b.
Proof.
 intros M A s P. cbn [observe]. unfold piece. destruct (focus f);[|lia].
 pose proof (estimate_sound _ M _ _ A s P). lia.
Qed.
Lemma after_estimate focus m x sh f xs p a b :
 menu m -> (if (focus:Focus) f then enter (m f) else Some 0)=Some a ->
 observedBound focus p b -> observedBound focus (DecCall x sh f xs p) (a+b).
Proof.
 intros M A B s P. cbn [observe].
 destruct (OPT_MMAP _ _) as [args|];[|lia].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:G;[|lia].
 destruct (clock s=?0);[lia|].
 assert (L : piece focus f (clock s) (clock (snd (evaluate (q,set_locals loc (dec_clock s))))) <= a).
 { unfold piece. destruct (focus f);[|lia].
   destruct (m f) as [n|] eqn:F;[|discriminate A]. change (Some (1+n)=Some a) in A. assert (V:1+n=a) by congruence. subst a.
   pose proof (cost_lookup _ _ _ _ _ _ _ (M _ _ F) P G). lia. }
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:J;cbn [snd] in L;try lia.
 destruct (_ && _)%bool;[|lia].
 specialize (B (set_var x v (set_locals (locals s) u)) (proper_end _ _ _ _ J P)). lia.
Qed.
Theorem count_ok focus m : menu m -> forall p b,count focus m p=Some b -> observedBound focus p b.
Proof.
 intro M. induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |];intros b E;cbn [count] in E.
 all: try solve [intros s P;cbn [observe];apply N.le_0_l].
 - intros s P. cbn [observe]. destruct (eval s e) as [v|];[|lia].
   destruct (bool_decide _);[exact (IH _ E (set_var x v s) P)|lia].
 - destruct (count focus m p) as [a|],(count focus m q) as [c|]; inversion E;subst.
   intros s P. cbn [observe]. specialize (A _ eq_refl s P).
   destruct (evaluate (p,s)) as [[r|] t] eqn:Y;[lia|].
   specialize (B _ eq_refl t (proper_end _ _ _ _ Y P));lia.
 - destruct (count focus m p) as [a|],(count focus m q) as [c|]; inversion E;subst.
   intros s P. cbn [observe]. specialize (A _ eq_refl s P). specialize (B _ eq_refl s P).
   destruct (eval s e) as [[[z]| | ]|];try lia. destruct (negb _);lia.
 - exact (direct_estimate _ _ _ _ _ _ M E).
 - destruct (if focus f then enter (m f) else Some 0) as [a|] eqn:G;
   destruct (count focus m q) as [c|]; inversion E;subst.
   eapply after_estimate;[exact M|exact G|auto].
Qed.
Definition single f b := freshPrice (fun _=>None) f b.
Lemma singleton f b : callee f b -> menu (single f b).
Proof. apply insert,Charge.empty. Qed.
Definition measuredHash := 22318162261191366671830.
Theorem hash_observed : observedBound hashing entry measuredHash.
Proof.
 apply (count_ok _ _ (singleton _ _ hash_cost)).
 vm_compute;reflexivity.
Qed.
Theorem phaseA_done : StageBudget phaseA measuredHash.
Proof.
 intros i G s P k o e C M. unfold phaseA,stage.
 apply hash_observed. exact (proper_ready _ _ P).
Qed.
Theorem phaseB_by_calls b : callee verify b -> StageBudget phaseB (1+b).
Proof.
 intros H i G s P k o e C M. unfold phaseB,stage.
 apply (count_ok _ _ (singleton _ _ H));[|exact (proper_ready _ _ P)].
 change (Some ((1+b)+0)=Some (1+b)). rewrite N.add_0_r;reflexivity.
Qed.
Definition allowance := 935062886854843829480161543967-measuredHash.
Theorem source_if : StageBudget phaseB allowance ->
 EntryBudget 935062886854843829485664474217.
Proof. exact (SmartBudget.pieces measuredHash allowance phaseA_done). Qed.
Eval vm_compute in allowance.
