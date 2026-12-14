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
From Candidate.Round Require Import Mapped Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (e x y:exp 64).
Definition reads s e := exists w, eval s e=Some (ValWord w) /\ mapped w.
Definition touch p e :=
 forall s, proper s -> forall r t, evaluate (p,s)=(r,t) -> stays r -> reads s e.
Definition shifts p e d :=
 forall s w, eval s e=Some (ValWord w) ->
 forall r t, evaluate (p,s)=(r,t) -> stays r ->
 eval t e=Some (ValWord (word_add w (n2w d))).
Lemma shift_var p a d : motion (Plus (n2w d)) a p=Some true -> shifts p (Var Local a) d.
Proof.
 intros M s w H r t E R. assert (K : Motion.returns r)
 by (destruct r as [[]|];try contradiction;exact I).
 exact (proj2 (MotionProof.sound _ _ _ _ M w s r t H E K)).
Qed.
Lemma fixed_var p a : motion unitUp a p=Some false -> shifts p (Var Local a) 0.
Proof.
 intros M s w H r t E R. assert (K : Motion.returns r)
 by (destruct r as [[]|];try contradiction;exact I).
 rewrite (proj1 WORD_ADD_0).
 exact (proj2 (MotionProof.sound _ _ _ _ M w s r t H E K)).
Qed.
Lemma fixed_lit p v : shifts p (panLang.Const v) 0.
Proof. intros s w H r t E R. rewrite (proj1 WORD_ADD_0). exact H. Qed.
Lemma sum_eval s x y w : eval s (Op Add [x;y])=Some (ValWord w) <->
 exists a b,eval s x=Some (ValWord a) /\ eval s y=Some (ValWord b) /\ w=word_add a b.
Proof.
 cbn [eval OPT_MMAP]. destruct (eval s x) as [[[a]| | ]|],(eval s y) as [[[b]| | ]|];
   try solve [split;[discriminate|intros (?&?&A&B&_);discriminate]].
 match goal with |- _ <-> ?Q => change (Some (ValWord (word_add a (word_add b (n2w 0))))=Some (ValWord w) <-> Q) end.
 rewrite (proj1 WORD_ADD_0). split.
 - intros H;injection H as H;subst;exists a,b;repeat split;reflexivity.
 - intros (c&d&A&B&->). injection A as A;injection B as B;subst;reflexivity.
Qed.
Lemma sum_shifts p x y d k : shifts p x d -> shifts p y k -> shifts p (Op Add [x;y]) (d+k).
Proof.
 intros X Y s w H r t E R. apply sum_eval in H as (a&b&A&B&->).
 apply sum_eval. eexists _,_. split;[exact (X _ _ A _ _ E R)|].
 split;[exact (Y _ _ B _ _ E R)|].
 rewrite <- word_add_n2w. rewrite !WORD_ADD_ASSOC.
 rewrite <- (WORD_ADD_ASSOC a b), (WORD_ADD_COMM b (n2w d)), WORD_ADD_ASSOC. reflexivity.
Qed.
Lemma mul_eval s x k w : eval s (Panop Mul [x;panLang.Const (n2w k)])=Some (ValWord w) <->
 exists a,eval s x=Some (ValWord a) /\ w=word_mul a (n2w k).
Proof.
 cbn [eval OPT_MMAP]. destruct (eval s x) as [[[a]| | ]|];
 try solve [split;[discriminate|intros (c&A&_);discriminate]].
 match goal with |- _ <-> ?Q => change (Some (ValWord (word_mul a (n2w k)))=Some (ValWord w) <-> Q) end.
 split;[intros H;injection H as H;subst;exists a;split;reflexivity|].
 intros (c&A&->);injection A as A;subst;reflexivity.
Qed.
Lemma mul_shifts p x d k : shifts p x d ->
 shifts p (Panop Mul [x;panLang.Const (n2w k)]) (d*k).
Proof.
 intros X s w H r t E R. apply mul_eval in H as (a&A&->).
 apply mul_eval. eexists;split;[exact (X _ _ A _ _ E R)|].
 rewrite WORD_RIGHT_ADD_DISTRIB,word_mul_n2w. reflexivity.
Qed.
Definition observed s e := match eval s e with Some (Val (Word w))=>w2n w | _=>0 end.
Lemma step e p x d : d<=hi -> touch p x -> shifts p x d ->
 walk e p (fun s=>observed (dec_clock s) x) d.
Proof.
 intros D A X s P G r u E R.
 destruct (A (dec_clock s) P r u E R) as (w&W&M).
 specialize (X _ _ W _ _ E R).
 unfold observed. change (eval (dec_clock u) x) with (eval (set_clock (clock u - 1) u) x).
 rewrite eval_set_clock, W,X. split;[exact M|].
 change (w2n (word_add w (n2w d))=w2n w+d). rewrite after_add.
 - rewrite w2n_n2w. apply f_equal. apply N.mod_small. change (dimword 64) with (2^64). unfold hi in D;lia.
 - unfold mapped,hi in *. unfold last. rewrite w2n_n2w. change (dimword 64) with (2^64).
   rewrite N.mod_small by lia. lia.
Qed.
Theorem affine e p x d b : 0<d<=hi -> touch p x -> shifts p x d -> bound p b ->
 bound (While e p) (slots d*(1+b)).
Proof. intros [A B] T S. eapply walked;[exact A|exact (step _ _ _ _ B T S)]. Qed.
