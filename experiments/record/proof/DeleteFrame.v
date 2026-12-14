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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow ScratchForty HeapFlow HeapTest Protected.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition functions := [strlit "memcpy";strlit "memeq";strlit "min";strlit "mpt_fail";
 strlit "node_invalidate";strlit "alloc";strlit "common_prefix_length";strlit "nibbles_concat";
 strlit "node_new_leaf";strlit "node_new_ext";strlit "_collapse_branch";strlit "_delete_ext_finish"].
Definition pool := Protected.extend Protected.start functions.
Theorem intact : Protected.valid arena pool.
Proof. apply Protected.checked;[apply Protected.initial|vm_cast_no_check (eq_refl true)]. Qed.
Lemma exposed (w:word 64) : mapped (word_add w (W 16))->mapped w \/ lo-16<=w2n w<lo.
Proof.
 unfold mapped,lo,hi,word_add. rewrite w2n_n2w.
 change (w2n (W 16)) with 16;change (dimword 64) with (2^64).
 pose proof (word_span w);lia.
Qed.
Definition rankWord (w:word 64) := 1+(N.min (hi+40) (w2n w)-(lo-16))/40.
Lemma lower (w:word 64) : mapped (word_add (next w) (W 16)) -> rankWord (next w)<rankWord w.
Proof.
 intros A. pose proof (exposed _ A) as B.
 assert (J:w2n (next w)+40<=w2n w).
 { destruct B as [B|B];[apply below,B|].
   unfold next in B |- *. rewrite w2n_align in B |- *. change (2^3) with 8 in B |- *.
   pose proof (word_span w). unfold lo in B.
   destruct (N.le_gt_cases 40 (w2n w)) as [K|K].
   - rewrite word_sub_w2n;[|rewrite word_ls_w2n;apply N.leb_le;exact K].
     change (w2n (W 40)) with 40;lia.
   - rewrite w2n_sub in B. change (dimword 64) with (2^64) in B.
     change (w2n (W 40)) with 40 in B. rewrite N.mod_small in B by lia;lia. }
 unfold rankWord. unfold mapped in B. unfold hi,lo in *;lia.
Qed.
Definition height s := match Protected.cell arena s with
 |Some (Val (Word w))=>rankWord w
 |_=>0 end.
Lemma seen s w : here s arena w -> height s=rankWord w.
Proof. unfold here,height,Protected.cell;intros C;rewrite C;reflexivity. Qed.
Lemma bounded s : height s<=777623950.
Proof.
 unfold height,rankWord;destruct (Protected.cell _ _) as [[[w]| | ]|];unfold hi,lo;lia.
Qed.
Lemma kept p s t : Protected.flow arena p -> proper s -> evaluate (p,s)=(None,t) ->
 height t=height s.
Proof. intros M C E;unfold height;rewrite (M _ _ _ C E I);reflexivity. Qed.
Definition footprint x p := forall s t w,proper s->has x w s->evaluate (p,s)=(None,t)->
 mapped (word_add w (W 16)).
Lemma touched x e p : scalar e -> footprint x (Seq (Store (Op Add [ref x;lit 16]) e) p).
Proof.
 intros S s t w C H E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 destruct (word_write _ _ S s C _ _ F I) as [a [A B]].
 pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ H) (lit_ok s 16)) as L.
 unfold gives,V in L;rewrite L in A;injection A as A;subst;exact B.
Qed.
Lemma prefix x p q : motion unitUp x p=Some false ->footprint x q->footprint x (Seq p q).
Proof.
 intros M A s t w C H E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 exact (A _ _ _ (proper_end _ _ _ _ F C) (shrinks _ _ M _ _ _ H F) G).
Qed.
