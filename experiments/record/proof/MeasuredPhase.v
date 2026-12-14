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
From Candidate.Round Require Import Mapped Charge Meter MeterCall Invoice Attach Wrapped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import ParseBreak Reduced RollOption.
Implicit Types (D:Policy).
Definition observer D p b := forall s r t,proper s ->
 evaluate (p,s)=(r,t) -> r<>Some panSem.TimeOut ->
 observe validation p s<=b+inspect D p s.
Fixpoint scan (m:Table) p :=
 match p with
 | Seq l r=>joinCost N.add (scan m l) (scan m r)
 | If _ l r=>joinCost N.max (scan m l) (scan m r)
 | Dec _ _ _ a=>scan m a
 | DecCall _ _ f _ a=>joinCost N.add (if validation f then enter (m f) else Some 0) (scan m a)
 | Call _ f _=>if validation f then None else Some 0
 | _=>Some 0 end.
Lemma later D m x sh f xs p a b :
 valid D m -> (if validation f then enter (m f) else Some 0)=Some a ->
 observer D p b -> observer D (DecCall x sh f xs p) (a+b).
Proof.
 intros M A B s r t C E R. cbn [observe inspect].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|lia].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:G;[|lia].
 destruct (clock s=?0);[lia|].
 rewrite fix_clock_evaluate in E. fold (Meter.entry s loc) in E |- *.
 destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:J.
 assert (T:z<>Some panSem.TimeOut) by (intro H;subst z;injection E as U V;subst;contradiction).
 assert (L:piece validation f (clock s) (clock u)<=a+calls D f q (Meter.entry s loc)).
 { unfold piece. destruct (validation f);[|lia].
   destruct (m f) as [n|] eqn:F;[|discriminate A]. change (Some (1+n)=Some a) in A. assert (V:1+n=a) by congruence. subst a.
   pose proof (MeterCall.lookup _ _ _ _ _ _ _ _ _ _ (M _ _ F) C G J T);lia. }
 destruct z as [[| | | |v| | ]|];try lia.
 destruct (_ && _)%bool;[|lia].
 fold (Meter.later s x v u) in E |- *.
 destruct (evaluate (p,Meter.later s x v u)) as [y i] eqn:K.
 injection E as U V;subst r t. specialize (B (Meter.later s x v u) _ _ (proper_end _ _ _ _ J C) K R). lia.
Qed.
Theorem scanned D m : valid D m -> forall p b,scan m p=Some b -> observer D p b.
Proof.
 intros M. induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |];intros b Y;cbn [scan] in Y.
 all: try solve [intros s r t C E R;cbn [observe];apply N.le_0_l].
 - intros s r t C E R. cbn [observe inspect]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s e) as [v|];[|lia]. destruct (bool_decide _);[|lia].
   destruct (evaluate (q,_)) as [z u] eqn:G. injection E as U V;subst r t.
   exact (IH b Y (set_var x v s) _ _ C G R).
 - destruct (scan m p) as [a|] eqn:F,(scan m q) as [c|];inversion Y;subst.
   intros s r t C E R. cbn [observe inspect].
   rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite fix_clock_evaluate in E.
   destruct (evaluate (p,s)) as [[z|] u] eqn:G.
   + injection E as U V;subst. specialize (A _ eq_refl s _ _ C G R);lia.
   + specialize (A _ eq_refl s _ _ C G ltac:(discriminate)).
     specialize (B _ eq_refl u _ _ (proper_end _ _ _ _ G C) E R);lia.
 - destruct (scan m p) as [a|],(scan m q) as [c|];inversion Y;subst.
   intros s r t C E R. cbn [observe inspect].
   rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s e) as [[[z]| | ]|];try lia.
   destruct (negb _);[specialize (A _ eq_refl s _ _ C E R)|specialize (B _ eq_refl s _ _ C E R)];lia.
 - intros s r t C E R;cbn [observe]. unfold piece. destruct (validation f);[discriminate Y|lia].
 - destruct (if validation f then enter (m f) else Some 0) as [a|] eqn:G;
   destruct (scan m q) as [c|];inversion Y;subst.
   eapply later;[exact M|exact G|auto].
Qed.
Definition debt D s k := inspect (schedule D) Reduced.entry (set_locals FEMPTY (dec_clock (set_clock k s))).
Theorem accounting D b : cost D (routine guestFn_run_attempt) b ->
 forall i s k o e,ready i s -> Minimal s entryName k o e ->
 phaseB s k<=9+b+debt D s k.
Proof.
 intros H i s k o e P (r&t&A&Z&F&Ev).
 assert (K:observer (schedule D) Reduced.entry (9+b)).
 { apply (scanned _ _ (entry_cost _ _ H)).
   change (Some (1+(8+b)+0)=Some (9+b)). f_equal;lia. }
 rewrite evaluate_unfold in A;cbn [evaluate_body OPT_MMAP code set_clock] in A.
 rewrite (Reduced.top _ _ P) in A. cbn [clock set_clock] in A.
 destruct (k=?0);[injection A as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in A.
 unfold phaseB,stage,debt.
 destruct (evaluate (Reduced.entry,_)) as [z u] eqn:J.
 refine (K (set_locals FEMPTY (dec_clock (set_clock k s))) _ _ (proper_ready _ _ P) J _).
 intro E;subst z;injection A as U V;subst;contradiction.
Qed.
