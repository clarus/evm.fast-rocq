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
Definition low_test x bound := Cmp Less (Var Local x) (panLang.Const (n2w bound)) : exp 64.
Section Analysis.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma for_test x b s : number x s < 2^63 -> b < 2^63 ->
 enabled (low_test x b) s -> exists a, has x a s /\ number x s=w2n a /\ number x s<b.
Proof.
 intros P B H. destruct (test true _ _ _ H) as (a&z&A&Z&L).
 cbn [eval] in A,Z. injection Z as Z. subst z. unfold number in *. rewrite A in *.
 exists a. split;[exact A|]. split;[reflexivity|]. cbn [ValWord] in P |- *.
 unfold index in L. rewrite w2n_n2w,N.mod_small in L by
   (change (dimword 64) with (2^64);lia).
 change (2^63) with 9223372036854775808 in *.
 rewrite !(proj2 (N.leb_gt _ _) P),!(proj2 (N.leb_gt _ _) B) in L;lia.
Qed.
Lemma line x b k p a env :
 0<k -> b+k<2^63 -> motion (Plus (n2w k)) x p=Some true ->
 @Cost F env p a ->
 @Under F x 0 env (While (low_test x b) p) (((b+k-1)/k)*(1+a)).
Proof.
 intros K B M G s C N.
 set (R:=fun s:state 64 F => units false (number x s) b k).
 assert (A : pays (low_test x b) p (fun u=>code u=env /\ number x u<2^63)
   (fun s=>R s*(1+a))).
 { apply (ranked env);[exact G|intros u H;exact (proj1 H)| |].
   - intros u [_ L] H. destruct (for_test x b u L ltac:(lia) H) as (w&_&_&V).
     exact (proj1 (progress false _ b k K V)).
   - intros u r v [E L] H T S. destruct (for_test x b u L ltac:(lia) H) as (w&W&D&V).
     assert (Y : Motion.returns r) by (destruct r as [[]|];try contradiction;constructor).
     destruct (sound _ _ _ _ M w (dec_clock u) _ _ W T Y) as [_ J].
     assert (P : number x v=number x u+k).
     { unfold number at 1. unfold has in J. rewrite J.
       change (w2n (word_add w (n2w k))=number x u+k).
       rewrite after_add;rewrite w2n_n2w,N.mod_small by (change (dimword 64) with (2^64);lia);
        unfold last;lia. }
     split;[split;[exact (same_code env _ _ _ _ T E)|lia]|].
     unfold R;rewrite P. exact (proj2 (progress false _ b k K V)). }
 pose proof (Loops.loop_budget _ _ _ _ A s (conj C (ltac:(lia):number x s < 2^63))) as L.
 unfold R,units,endpoint in L. replace (number x s) with 0 in L by lia.
 rewrite N.sub_0_r in L. exact L.
Qed.
Lemma initialize x sh p b env : @Under F x 0 env p b ->
 @Cost F env (Dec x sh (panLang.Const (n2w 0)) p) b.
Proof.
 intros A s H. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn;lia].
 match goal with |- context[evaluate (p,?u)] =>
   assert (I : number x u =0) by (unfold number;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;
    destruct (decide (x=x));[reflexivity|contradiction]);
   specialize (A u H ltac:(lia)); destruct (evaluate (p,u))
 end. exact A.
Qed.
Lemma branch x n e p q b env :
 @Under F x n env p b -> @Under F x n env q b ->
 @Under F x n env (If e p q) b.
Proof.
 intros A B s C H. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [[[z]| | ]|];try (cbn [snd];lia).
 destruct (negb _);[apply A|apply B];assumption.
Qed.
End Analysis.
