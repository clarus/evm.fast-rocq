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
From Candidate.Round Require Import Mapped Progress Affine Access Buffers PairInput CopySpan CopyReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck Propagate InputGuard.
Implicit Types (R:word 64 -> Prop).
Definition requires x R p :=
 forall s w v t, proper s -> has x w s ->
 evaluate (p,s)=(Some (panSem.Return v),t) -> R w.
Definition on_pass x R p :=
 forall s w t, proper s -> has x w s -> evaluate (p,s)=(None,t) -> R w.
Lemma vacuous x R p : @no_value HostMemory p -> requires x R p.
Proof. intros A s w v t C W E. exfalso;exact (A _ _ _ E). Qed.
Lemma keep_var x R y sh e p : y<>x -> requires x R p ->
 requires x R (Dec y sh e p).
Proof.
 intros D A s w v t C W E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [a|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:G. injection E as L T;subst r.
 exact (A (set_var y a s) w v u C (fresh_scope _ _ _ _ _ D W) G).
Qed.
Lemma keep_call x R y sh f xs p : y<>x -> requires x R p ->
 requires x R (DecCall y sh f xs p).
Proof.
 intros D A s w v t C W E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:Y;try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r z] eqn:G. injection E as L T;subst r.
 pose proof (proper_end _ _ _ _ Y C) as U.
 exact (A (set_var y a (set_locals (locals s) u)) w v z U
   (fresh_scope x y w (set_locals (locals s) u) a D W) G).
Qed.
Lemma chain x R p q : requires x R p -> motion unitUp x p=Some false ->
 requires x R q -> requires x R (Seq p q).
Proof.
 intros A M B s w v t C W E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[r|] u] eqn:G.
 - injection E as X Z;subst. exact (A _ _ _ _ C W G).
 - exact (B u w v t (proper_end _ _ _ _ G C) (proj2 (MotionProof.sound _ _ _ _ M w _ _ _ W G I)) E).
Qed.
Lemma before x R p q : @no_value HostMemory p -> motion unitUp x p=Some false ->
 requires x R q -> requires x R (Seq p q).
Proof. intros V. apply chain, vacuous,V. Qed.
Lemma alternatives x R e p q : requires x R p -> requires x R q -> requires x R (If e p q).
Proof.
 intros A B s w v t C W E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ _ _ C W E)|exact (B _ _ _ _ C W E)].
Qed.
Lemma first x R p q : @no_value HostMemory p -> on_pass x R p ->
 requires x R (Seq p q).
Proof.
 intros A B s w v t C W E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[r|] u] eqn:G.
 - injection E as X Z;subst. exfalso;exact (A _ _ _ G).
 - exact (B _ _ _ C W G).
Qed.
Lemma permit x p : touch p (Var Local x) -> on_pass x mapped p.
Proof.
 intros H s w u C W E. destruct (H _ C _ _ E I) as (a&A&L).
 change (has x a s) in A. unfold has in *. rewrite W in A. injection A as E';subst;exact L.
Qed.
Lemma copy_effect s x y z n r t : proper s -> eval s z=Some (ValWord (n2w n)) ->
 32<=n<2^64 -> evaluate (Call (Some (None,None)) copyName [x;y;z],s)=(r,t) ->
 stays r -> reads s x /\ n<2^35.
Proof.
 intros C Z H E R. destruct (if_returns _ _ _ _ _ C E R) as (args&q&loc&ret&v&u&A&L&G&_).
 cbn [OPT_MMAP] in A. rewrite Z in A.
 destruct (eval s x) as [a|] eqn:B,(eval s y) as [b|];try discriminate A.
 injection A as D;subst args.
 unfold lookup_code,copyName in L. rewrite copy_binding in L.
 change (binding guestFn_memcpy) with
 (Some ([(dst,One);(strlit "src",One);(lim,One)],(routine guestFn_memcpy,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U T;subst q loc ret.
 match type of G with evaluate (_,?st)=_ =>
   destruct (copy_result n st v u C ltac:(reflexivity) H G) as [(w&W&M) K] end.
 change (Some a=Some (ValWord w)) in W. injection W as W;subst a.
 split;[exists w;auto|exact K].
Qed.
Lemma copy32 x y : touch (Call (Some (None,None)) copyName [x;y;panLang.Const (n2w 32)]) x.
Proof.
 intros s C r t E R. exact (proj1 (copy_effect s x y (panLang.Const (n2w 32)) 32 _ _ C eq_refl ltac:(lia) E R)).
Qed.
