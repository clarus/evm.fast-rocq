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
Section Rule.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64) (focus:Focus).
Local Opaque installed.
Lemma tail_rule focus t f x sh xs q a b :
 @Sound F installed t -> (if focus f then Some 0 else enter (t f))=Some a ->
 @bill F focus q b -> @bill F focus (DecCall x sh f xs q) (a+b).
Proof.
 intros S A Q s C. rewrite evaluate_unfold;cbn [observe evaluate_body].
 destruct (OPT_MMAP _ _) as [args|];[|cbn [snd];lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate.
 assert (D : clock s <= a+piece focus f (clock s) (clock (snd (evaluate (p,set_locals loc (dec_clock s)))))+
          clock (snd (evaluate (p,set_locals loc (dec_clock s))))).
 { unfold piece. destruct (focus f);[lia|].
   destruct (t f) as [k|] eqn:Y;[|discriminate A]. change (Some (1+k)=Some a) in A. assert (J:1+k=a) by congruence;subst a.
   pose proof (lookup_charge _ _ _ _ _ _ _ _ _ S Y C G);lia. }
 destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u] eqn:T;cbn [snd] in D;
   try (cbn [snd clock set_locals empty_locals];lia).
 destruct (_ && _)%bool;[|cbn [snd];lia].
 specialize (Q (set_var x v (set_locals (locals s) u)) (same_code _ _ _ _ _ T C)).
 destruct (evaluate (q,_)) as [r z]. cbn [clock snd set_var set_locals] in Q |- *;lia.
Qed.
Lemma direct focus t k f xs b :
 @Sound F installed t -> (if focus f then Some 0 else handling t k f xs)=Some b ->
 @bill F focus (Call k f xs) b.
Proof.
 intros S H s C. cbn [observe];unfold piece. destruct (focus f);[lia|].
 pose proof (priced_call _ k _ _ _ S H s C);lia.
Qed.
Lemma charged focus t : @Sound F installed t ->
 forall p b, residual focus t p = Some b -> @bill F focus p b.
Proof.
 intros S. induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E;cbn [residual] in E.
 all: try solve [intros s C;pose proof (predict_sound _ S _ _ E s C);lia].
 - intros s C. cbn [observe]. rewrite evaluate_unfold;cbn [evaluate_body].
   destruct (eval s e) as [v|];[|cbn [snd];lia].
   destruct (bool_decide _);[|cbn [snd];lia].
   specialize (IH _ E (set_var x v s) C). unfold set_var in IH |- *.
   destruct (evaluate (q,_)). exact IH.
 - destruct (residual focus t p) as [a|],(residual focus t q) as [d|];try discriminate E.
   injection E as E;subst. intros s C. rewrite evaluate_unfold. cbn [observe].
   cbn [evaluate_body]. rewrite fix_clock_evaluate. specialize (A _ eq_refl s C).
   destruct (evaluate (p,s)) as [[r|] u] eqn:T;cbn [snd] in A.
   + cbn [snd];lia.
   + specialize (B _ eq_refl u (same_code _ _ _ _ _ T C));lia.
 - destruct (residual focus t p) as [a|],(residual focus t q) as [d|];try discriminate E.
   injection E as E;subst. intros s C. rewrite evaluate_unfold. cbn [observe].
   cbn [evaluate_body]. specialize (A _ eq_refl s C). specialize (B _ eq_refl s C).
   destruct (eval s e) as [[[w]| | ]|];try (cbn [snd];lia).
   destruct (negb _);lia.
 - apply (direct focus t);assumption.
 - destruct (if focus f then Some 0 else enter (t f)) as [a|] eqn:Y,
     (residual focus t q) as [d|];try discriminate E.
   injection E as E;subst. exact (tail_rule _ _ _ _ _ _ _ _ _ S Y (IH _ eq_refl)).
Qed.
End Rule.
