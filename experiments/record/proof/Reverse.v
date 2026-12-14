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
From Candidate.Round Require Import Mapped Progress Affine WordData Access.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition retreats p (x:exp 64) d :=
 forall s w, gives s x w -> forall r t,evaluate (p,s)=(r,t) -> stays r ->
 gives t x (word_sub w (W d)).
Lemma prev_var p i : motion MinusOne i p=Some true -> retreats p (ref i) 1.
Proof.
 intros M s w H r t E R.
 exact (proj2 (MotionProof.sound _ _ _ _ M w s r t H E
   ltac:(destruct r as [[]|];try contradiction;exact I))).
Qed.
Lemma no_change p a : motion unitUp a p=Some false -> retreats p (ref a) 0.
Proof.
 intros M s w H r t E R.
 pose proof (fixed_var _ _ M _ _ H _ _ E R) as U.
 unfold W,word_sub;rewrite WORD_NEG_0;exact U.
Qed.
Lemma prev_mul p x d k : retreats p x d -> retreats p (Panop Mul [x;lit k]) (d*k).
Proof.
 intros X s w H r t E R. apply mul_eval in H as (a&A&->).
 apply mul_eval. eexists;split;[exact (X _ _ A _ _ E R)|].
 unfold W. rewrite WORD_RIGHT_SUB_DISTRIB,word_mul_n2w. reflexivity.
Qed.
Lemma prev_add p x y d h : retreats p x d -> retreats p y h -> retreats p (Op Add [x;y]) (d+h).
Proof.
 intros X Y s w H r t E R.
 apply sum_eval in H as (a&b&A&B&->). apply sum_eval.
 eexists _,_. split;[exact (X _ _ A _ _ E R)|]. split;[exact (Y _ _ B _ _ E R)|].
 unfold W,word_sub. rewrite <- word_add_n2w,WORD_NEG_ADD.
 rewrite !WORD_ADD_ASSOC, <- (WORD_ADD_ASSOC a b), (WORD_ADD_COMM b (word_2comp (n2w d))), WORD_ADD_ASSOC.
 reflexivity.
Qed.
Lemma prev_both p a i d :
 motion unitUp a p=Some false -> motion MinusOne i p=Some true ->
 retreats p (Op Add [ref a;Panop Mul [ref i;lit d]]) d.
Proof.
 intros A B. pose proof (prev_add _ _ _ _ _ (no_change _ _ A) (prev_mul _ _ _ d (prev_var _ _ B))) as K.
 rewrite N.add_0_l,N.mul_1_l in K;exact K.
Qed.
Definition reflect a := hi-1+lo-a.
Lemma smaller w d : mapped w -> d<=lo -> reflect (w2n (word_sub w (W d)))=reflect (w2n w)+d.
Proof.
 intros L H. unfold mapped in L. rewrite word_sub_w2n.
 - rewrite natural by (unfold lo in *;lia). unfold reflect;lia.
 - rewrite word_ls_w2n,natural by (unfold lo in *;lia). apply N.leb_le;lia.
Qed.
Lemma backwards e p x d : d<=lo -> touch p x -> retreats p x d ->
 walk e p (fun s=>reflect (observed (dec_clock s) x)) d.
Proof.
 intros D A X s P G r u E R.
 destruct (A (dec_clock s) P r u E R) as (w&W&M).
 specialize (X _ _ W _ _ E R). unfold gives,V in X.
 unfold observed. change (eval (dec_clock u) x) with (eval (set_clock (clock u - 1) u) x).
 rewrite eval_set_clock,W,X.
 split;[change (lo<=reflect (w2n w)<hi);unfold reflect;unfold mapped in M;lia|exact (smaller _ _ M D)].
Qed.
Theorem back e p x d b : 0<d<=lo -> touch p x -> retreats p x d -> bound p b ->
 bound (While e p) (slots d*(1+b)).
Proof.
 intros [L D] A B. apply (walked _ _ _ _ _ L (backwards _ _ _ _ D A B)).
Qed.
Lemma init_loop e p a i b :
 touch p (Op Add [ref a;Panop Mul [ref i;lit 8]]) ->
 motion unitUp a p=Some false -> motion MinusOne i p=Some true -> bound p b ->
 bound (While e p) (slots 8*(1+b)).
Proof.
 intros A H K. apply (back _ _ _ 8 _ ltac:(unfold lo;lia) A (prev_both _ _ _ _ H K)).
Qed.
