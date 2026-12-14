From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body Loops.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import Motion MotionProof ReachGuard Credits RankCost.
Definition endpoint (chunks:bool) b k := if chunks then b else b+k-1.
Definition units chunks i b k := (endpoint chunks b k-i) / k.
Lemma progress (chunks:bool) i b k : 0<k ->
 (if chunks then i+k <= b else i < b) ->
 0 < units chunks i b k /\ units chunks (i+k) b k < units chunks i b k.
Proof.
 intros A B. unfold units. set (z:=endpoint chunks b k).
 assert (K : i+k<=z) by (unfold z,endpoint;destruct chunks;lia).
 assert (E : (z-i)/k=1+(z-(i+k))/k).
 { replace (z-i) with (1*k+(z-(i+k))) by lia. rewrite N.div_add_l by lia. reflexivity. }
 lia.
Qed.
Definition guard (chunks:bool) x e (w:word 64) :=
 if chunks then Cmp NotLower e (Op Add [Var Local x;panLang.Const w])
 else Cmp Lower (Var Local x) e.
Definition fits (chunks:bool) i b k :=
 (0 <? k) && (b+k <=? last) && (if chunks then i+k <=? last else true).
Section Rule.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p : prog 64) (e : exp 64).
Definition limit p e s := end_index false p e s last.
Definition start x s := value false x s.
Definition offer chunks x e (w:word 64) p s :=
 let i:=start x s in let b:=limit p e s in let k:=w2n w in
 if fits chunks i b k then Some (units chunks i b k) else None.
Lemma guard_holds chunks x e w s :
 enabled (guard chunks x e w) s ->
 exists a b, has x a s /\ eval s e = Some (ValWord b) /\
 (if chunks then w2n (word_add a w) <= w2n b else w2n a < w2n b).
Proof.
 destruct chunks.
 - intros (z&G&T&_). cbn [guard eval OPT_MMAP] in G.
   destruct (eval s e) as [[[b]| | ]|];try discriminate.
   destruct (FLOOKUP (locals s) x) as [[[a]| | ]|] eqn:H;try discriminate.
   exists a,b. split;[exact H|]. split;[reflexivity|].
   change (Some (ValWord (if negb (word_lo b (word_add a (word_add w (n2w 0))))
     then n2w 1 else n2w 0)) = Some (Val (Word z))) in G.
   rewrite (proj1 WORD_ADD_0),word_lo_w2n in G.
   destruct (_ <? _) eqn:C;[injection G as G;subst;discriminate|apply N.ltb_ge;assumption].
 - intro G. destruct (test false (Var Local x) e s G) as (a&b&A&B&L).
   exists a,b;auto.
Qed.
Lemma after_add (a w:word 64) : w2n a + w2n w <= last ->
 w2n (@word_add 64 a w) = w2n a + w2n w.
Proof.
 unfold word_add,last. rewrite w2n_n2w. change (dimword 64) with 18446744073709551616.
 intro. apply N.mod_small;lia.
Qed.
Lemma success chunks x e w p s n :
 motion (Plus w) x p = Some true -> fixed p e = true ->
 enabled (guard chunks x e w) s -> offer chunks x e w p s = Some n ->
 0<n /\ forall r u, evaluate (p,dec_clock s) = (r,u) -> stays r ->
  exists m, offer chunks x e w p u = Some m /\ m<n.
Proof.
 intros M J G. destruct (guard_holds _ _ _ _ _ G) as (a&b&A&B&L).
 assert (I : start x s = w2n a) by exact (value_has false _ _ _ A).
 assert (D : limit p e s = w2n b) by (unfold limit,end_index;rewrite J,B;reflexivity).
 unfold offer. rewrite I,D. destruct (fits _ _ _ _) eqn:OK;[|discriminate].
 intro H;injection H as H;subst.
 unfold fits in OK. rewrite !Bool.andb_true_iff,N.ltb_lt,N.leb_le in OK.
 destruct OK as [[P Q] C].
 assert (T : if chunks then w2n a+w2n w<=w2n b else w2n a<w2n b).
 { destruct chunks;[|exact L]. rewrite after_add in L by (apply N.leb_le;assumption). exact L. }
 destruct (progress chunks _ _ _ P T) as [U V].
 split;[assumption|]. intros r u E R.
 assert (Y : returns r) by (destruct r as [[]|];try contradiction;constructor).
 destruct (sound (Plus w) x p true M a (dec_clock s) _ _ A E Y) as [_ W].
 assert (I' : start x u = w2n a+w2n w).
 { unfold start. rewrite (value_has _ _ _ _ W). change (w2n (word_add a w)=w2n a+w2n w).
   apply after_add. destruct chunks;lia. }
 assert (D' : limit p e u=w2n b).
 { unfold limit. rewrite (stable _ _ _ _ _ _ _ _ B E R);exact D. }
 rewrite I',D'. assert (OK : fits chunks (w2n a+w2n w) (w2n b) (w2n w) = true).
 { unfold fits. rewrite !Bool.andb_true_iff,N.ltb_lt,N.leb_le. split;[auto|].
   destruct chunks;[apply N.leb_le;lia|reflexivity]. }
 rewrite OK. eexists;split;[reflexivity|exact V].
Qed.
End Rule.
