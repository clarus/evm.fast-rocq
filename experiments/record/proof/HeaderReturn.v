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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards WordData BlockCode RlpRead.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition len := strlit "len".
Definition ptr := strlit "p".
Definition firstByte := strlit "b".
Definition lenSize := strlit "ll".
Definition head3 h d k := panSem.RStruct [V (W h);V (W d);V (W k)].
Definition sizes n h d k := 0<h+d /\ h+d<=n /\ k<=1 /\ (k<>0 -> 0<h).
Definition response s n (a:v 64) t :=
 still s t /\ exists h d k,a=head3 h d k /\ sizes n h d k.
Lemma strengthen s f xs a (S:Result) :
 proper s -> target s f xs a S -> target s f xs a (fun v t=>proper t /\ S v t).
Proof.
 intros C A args p loc ret E L r t K. destruct (A _ _ _ _ E L _ _ K) as [P Q].
 split;[exact P|]. destruct r as [[| | | |v| | ]|];try exact Q.
 split;[exact (proper_end _ _ _ _ K C)|exact Q].
Qed.
Lemma header_done s t n h d k x y b (Q:Next) :
 still s t -> gives t x (W h) -> gives t y (W d) -> sizes n h d k ->
 cert t (panLang.Return (panLang.RStruct [x;y;lit k])) b Q (response s n).
Proof.
 intros A X Y Z. eapply (Contract.done _ _ (head3 h d k)).
 - apply triple;[exact X|exact Y|reflexivity].
 - split;[exact A|exists h,d,k;auto].
Qed.
Lemma check_pair s e d xs p b (Q:Next) (R:Result) :
 proper s -> cert s p b Q R ->
 cert s (Seq (If e (If d (Call (Some (None,None)) failName xs) Skip) Skip) p) (1+b) Q R.
Proof.
 intros H A. eapply (Contract.seq _ _ _ _ _ (fun t=>t=s)).
 - apply split_if;intros;[apply split_if;intros;[apply no_rlp;[exact H|lia]|]|];apply skip;reflexivity.
 - intros t ->;exact A.
Qed.
Lemma one_less s n : has len (W n) s -> 0<n -> n<2^64 ->
 gives s (Op Sub [ref len;lit 1]) (W (n-1)).
Proof. intros A B H. apply sub_n;[exact A|reflexivity|lia|exact H]. Qed.
Lemma forbid s x y p b a d es (Q:Next) (R:Result) :
 proper s -> 1<=b -> gives s x (W a) -> gives s y (W d) -> a<2^64 -> d<2^64 ->
 (d<=a -> cert s p b Q R) ->
 cert s (Seq (If (Cmp Lower x y) (Call (Some (None,None)) failName es) Skip) p) b Q R.
Proof.
 intros C L A D H U K. eapply Guards.guard;[exact (lower _ _ _ _ _ A D H U)| |].
 - intros;apply no_rlp;assumption.
 - intros G;apply N.ltb_ge in G;apply K,G.
Qed.
Lemma short s t n d k es (Q:Next) :
 proper t -> still s t -> has len (W n) t -> has lim (W d) t ->
 0<n -> n<2^64 -> d<2^64 -> k<=1 ->
 cert t (Seq (If (Cmp Lower (Op Sub [ref len;lit 1]) (ref lim))
   (Call (Some (None,None)) failName es) Skip)
   (panLang.Return (panLang.RStruct [lit 1;ref lim;lit k]))) 12 Q (response s n).
Proof.
 intros C A N D P U L K. eapply (forbid _ _ _ _ _ (n-1) d);
 [exact C|lia|apply one_less;assumption|exact D|lia|lia|].
 intros E;apply (header_done s _ _ 1 d);[assumption|reflexivity|exact D|unfold sizes;lia].
Qed.
Lemma short_string s t n d e f es fs (Q:Next) :
 proper t -> still s t -> has len (W n) t -> has lim (W d) t ->
 0<n -> n<2^64 -> d<2^64 ->
 cert t (Seq (If (Cmp Lower (Op Sub [ref len;lit 1]) (ref lim))
   (Call (Some (None,None)) failName es) Skip)
 (Seq (If e (If f (Call (Some (None,None)) failName fs) Skip) Skip)
   (panLang.Return (panLang.RStruct [lit 1;ref lim;lit 0])))) 12 Q (response s n).
Proof.
 intros C A N D P U L. eapply (forbid _ _ _ _ _ (n-1) d);
 [exact C|lia|apply one_less;assumption|exact D|lia|lia|].
 intros E;apply (check_pair _ _ _ _ _ 11);[assumption|].
 apply (header_done s _ _ 1 d);[assumption|reflexivity|exact D|unfold sizes;lia].
Qed.
Definition long_body es fs gs x y k := Seq
 (If (Cmp Lower (Op Sub [ref len;lit 1]) (ref lenSize))
   (Call (Some (None,None)) failName es) Skip)
 (DecCall lim One RlpRead.name [x;ref lenSize]
  (Seq (If y (Call (Some (None,None)) failName fs) Skip)
   (Seq (If (Cmp Lower (Op Sub [Op Sub [ref len;lit 1];ref lenSize]) (ref lim))
      (Call (Some (None,None)) failName gs) Skip)
    (panLang.Return (panLang.RStruct [Op Add [lit 1;ref lenSize];ref lim;lit k]))))).
Theorem long s t n l k es fs gs x y (Q:Next) :
 proper t -> still s t -> has len (W n) t -> has lenSize (W l) t ->
 0<n -> n<2^64 -> l<=8 -> k<=1 ->
 cert t (long_body es fs gs x y k) 12 Q (response s n).
Proof.
 intros C A N L P U B K. unfold long_body.
 eapply (forbid _ _ _ _ _ (n-1) l);[exact C|lia|apply one_less;assumption|exact L|lia|lia|].
 intros E. eapply (Invoke.call _ _ _ 9 2).
 - exact (strengthen t _ _ _ _ C (call_price l t x (ref lenSize) C B L)).
 - intros v u [D [H (w&->)]]. apply Guards.ignore;[intros;apply no_rlp;[exact D|lia]|].
   set (j:=set_var lim (V w) (set_locals (locals t) u)).
   assert (I:has lenSize (W l) j).
   { apply fresh_scope;[discriminate|exact L]. }
   assert (J:has len (W n) j).
   { apply fresh_scope;[discriminate|exact N]. }
   assert (M:has lim (W (w2n w)) j) by (rewrite id_n;apply local).
   eapply (forbid _ _ _ _ _ (n-1-l) (w2n w));
    [exact D|lia|apply sub_n;[apply one_less;assumption|exact I|lia|lia]|exact M|lia|apply word_span|].
   intros F. apply (header_done s _ _ (1+l) (w2n w)).
   + exact (still_join _ _ _ A H).
   + apply add_n;[reflexivity|exact I].
   + exact M.
   + unfold sizes;lia.
Qed.
Lemma choose_lt s a b e p q n (Q:Next) (R:Result) :
 gives s e (W a) -> a<2^64 -> b<2^64 ->
 (a<b -> cert s p n never R) -> (b<=a -> cert s q n Q R) ->
 cert s (Seq (If (Cmp Lower e (lit b)) p Skip) q) n Q R.
Proof.
 intros V L D A B. eapply Contract.cases;[exact (lower _ _ _ _ _ V (lit_ok s b) L D)| |].
 - intros H;apply N.ltb_lt in H;auto.
 - intros H;apply N.ltb_ge in H;auto.
Qed.
Lemma choose_le s a b e p q n (Q:Next) (R:Result) :
 gives s e (W a) -> a<2^64 -> b<2^64 ->
 (a<=b -> cert s p n never R) -> (b<a -> cert s q n Q R) ->
 cert s (Seq (If (Cmp NotLower (lit b) e) p Skip) q) n Q R.
Proof.
 intros V L D A B. eapply Contract.cases;[exact (atleast _ _ _ _ _ (lit_ok s b) V D L)| |].
 - intros H;apply N.leb_le in H;auto.
 - intros H;apply N.leb_gt in H;auto.
Qed.
