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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero DigitFlow MergeInner.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (x y:varname) (a:word 64).
Definition cap y := If (Cmp Lower (ref lim) (ref y)) (Assign Local y (ref lim)) Skip.
Definition stage x y p := Dec y One (Op Add [ref x;ref width]) (Seq (cap y) p).
Definition fields n w s := has lim (W n) s /\ has width (W w) s.
Lemma fields_shift y v n w s : y<>lim -> y<>width -> fields n w s ->
 fields n w (set_var y v s).
Proof. intros X Y [A B]. split;apply fresh_scope;assumption. Qed.
Lemma slice x y s n w i : n<2^64 -> i+w<2^64 -> y<>lim -> y<>width ->
 fields n w s -> has x (W i) s ->
 exists u, evaluate (cap y,set_var y (V (W (i+w))) s)=(None,u) /\
   fields n w u /\ has y (W (N.min (i+w) n)) u.
Proof.
 intros N U X Y P H.
 set (m:=set_var y (V (W (i+w))) s).
 assert (B:fields n w m) by (apply fields_shift;assumption).
 assert (J:has y (W (i+w)) m) by apply WordData.local.
 pose proof (WordData.lower m (ref lim) (ref y) _ _ (proj1 B) J N U) as G.
 unfold cap. rewrite evaluate_unfold;cbn [evaluate_body]. unfold Contract.test in G;rewrite G.
 destruct (n<?i+w) eqn:D;cbn [ValWord].
 - change (negb (bool_decide (n2w 1=n2w 0:>word 64))) with true. cbn beta iota.
   apply N.ltb_lt in D;rewrite N.min_r by lia. rewrite evaluate_unfold;cbn [evaluate_body].
   change (eval m (ref lim)) with (FLOOKUP (locals m) lim). unfold is_valid_value,lookup_kvar.
   cbn beta iota. unfold has in J. destruct B as [B1 B2];unfold has in B1.
   rewrite B1,J. assert (L:bool_decide (shape_of (ValWord (W n))=shape_of (ValWord (W (i+w))))=true) by (apply bool_decide_spec;reflexivity). rewrite L.
   exists (set_var y (V (W n)) m). split;[reflexivity|]. split;[apply fields_shift;auto;split;assumption|apply WordData.local].
 - apply N.ltb_ge in D;rewrite N.min_l by lia. exists m;split;[change (evaluate (Skip,m)=(None,m));rewrite evaluate_unfold;reflexivity|auto].
Qed.
Definition sets x y p := forall s t,evaluate (p,s)=(None,t)-> forall a,has y a s->has x a t.
Lemma last x y : sets x y (Assign Local x (ref y)).
Proof. intros s t E a X;pose proof (DigitFlow.assigned _ _ _ _ _ (WordData.var _ _ _ X) E);subst;apply WordData.local. Qed.
Lemma seq x y p q : motion unitUp y p=Some false -> sets x y q -> sets x y (Seq p q).
Proof.
 intros M A s t E a H. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 exact (A _ _ G _ (shrinks _ _ M _ _ _ H F)).
Qed.
Lemma returned x y s t a : x<>y -> has x a t -> has x a (restore y s t).
Proof. intros X Y;unfold has;rewrite (restored _ _ _ _ X);exact Y. Qed.
Lemma unwrap x y z sh e p : z<>x -> z<>y -> sets x y p -> sets x y (Dec z sh e p).
Proof.
 intros X Y A s t E a H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F;injection E as R T;subst r t.
 apply (returned _ z s u _ (not_eq_sym X));exact (A _ _ F _ (fresh_scope _ _ _ _ _ Y H)).
Qed.
Ltac derive := first [apply last|apply seq;[reflexivity|derive]|apply unwrap;[discriminate|discriminate|derive]].
Lemma progress x y p n w i s t : n<2^64 -> i+w<2^64 -> y<>lim -> y<>width ->
 fields n w s -> has x (W i) s -> evaluate (stage x y p,s)=(None,t) ->
 exists u v,fields n w u /\ has y (W (N.min (i+w) n)) u /\ evaluate (p,u)=(None,v) /\ t=restore y s v.
Proof.
 intros N U X Y P H E. destruct (slice _ _ _ _ _ _ N U X Y P H) as (m&A&B&D).
 unfold stage in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 pose proof (WordData.add_n s (ref x) (ref width) _ _ H (proj2 P)) as K;unfold gives in K;rewrite K in E.
 destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (Seq _ _,_)) as [r v] eqn:F;injection E as R T;subst r t.
 destruct (AtZero.join _ _ (set_var y (V (W (i+w))) s) _ F) as [z [Q R]].
 rewrite A in Q;injection Q as Q;subst z. exists m,v;auto.
Qed.
