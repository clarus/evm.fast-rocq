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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances HeapFlow Protected JournalStore MoreCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund NoReturn JournalUndo.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall.
Import JournalUndo.

Definition count := JournalStore.count.
Definition base := JournalStore.journal.
Definition idx := JournalStore.rec.
Definition point j n := word_add j (word_mul (word_sub n (W 1)) (W 32)).
Definition after_pop m n :=
 world (FUPDATE (FrameFields.reg m) (count,V (word_sub n (W 1)))) (mem m).
Definition apply_item m a s t :=
 let table_v:=V (read m a 0) in
 let key_v:=V (read m a 8) in
 (read m a 16=W 0 /\ returns s del_item [table_v;key_v] t) \/
 (read m a 16<>W 0 /\ returns s set_item [table_v;key_v;V (read m a 24)] t).
Definition single m m1 :=
 exists j n s t,ptr m base j /\ ptr m count n /\ 0<w2n n /\
 proper s /\ image s=after_pop m n /\ apply_item m (point j n) s t /\ image t=m1.
Lemma at_slot s a k v0 : has idx a s ->eval s (peek k)=Some v0->
 v0=V (read (image s) a k).
Proof.
 intros P A. destruct (Access.load _ _ _ A) as (w&E&_&T).
 assert (K:gives s (Op Add [ref idx;lit k]) (plus a k)) by (apply add;[exact P|reflexivity]).
 unfold gives,V,idx in K. rewrite K in E;injection E as E;subst w.
 rewrite T. unfold V,read;cbn [image mem]. destruct (memory _ _);reflexivity.
Qed.
Lemma first_word s a v0 : has idx a s ->eval s (panLang.Load One (ref idx))=Some v0->
 v0=V (read (image s) a 0).
Proof.
 intros P A. destruct (Access.load _ _ _ A) as (w&E&_&T).
 change (FLOOKUP (locals s) idx=Some (ValWord w)) in E. unfold has in P.
 rewrite P in E;injection E as E;subst w.
 rewrite T. unfold V,read;cbn [image mem]. rewrite Cyclic.zero. destruct (memory _ _);reflexivity.
Qed.
Lemma update_ok s a t : proper s->has idx a s->
 has table (read (image s) a 0) s ->has key (read (image s) a 8) s ->
 run update s None t ->exists u,apply_item (image s) a s u /\ image t=image u.
Proof.
 intros P A B C E. destruct (nonzero_case _ _ _ _ _ _ E) as [[Y H]|(w&Y&W0&H)];
 destruct (regular _ _ _ _ P H) as (vs&u&G&R&->);
 exists u;split;try reflexivity;
 cbn [OPT_MMAP] in G;pose proof (var _ _ _ B) as T;pose proof (var _ _ _ C) as K;
 unfold gives in T,K;rewrite T,K in G.
 - injection G as <-. left. split;[|exact R]. pose proof (at_slot _ _ _ _ A Y) as Q. injection Q as Q;auto.
 - destruct (eval s (peek 24)) as [v|] eqn:V0;[|discriminate G].
   rewrite (at_slot _ _ _ _ A V0) in G. injection G as <-.
   right. split;[|exact R]. pose proof (at_slot _ _ _ _ A Y) as Q. injection Q as Q;congruence.
Qed.
Lemma place s n s0 v : s0=set_global count (V (word_sub n (W 1))) s ->
 eval s0 (JournalStore.address JournalStore.current)=Some v ->
 exists j,ptr (image s) base j /\ v=V (point j n).
Proof.
 intros L H. destruct (FrameStore.sum _ _ _ _ H) as (j&x&J&X&T).
 exists j;split.
 - subst s0. change (Protected.cell base (set_global count (V (word_sub n (W 1))) s)=Some (V j)) in J.
   rewrite JournalStore.known in J. exact J.
 - apply mul_eval in X as (y&Y&->). subst s0.
   pose proof (ScratchArena.here_set s count (word_sub n (W 1))) as F.
   change (ScratchArena.here (set_global count (V (word_sub n (W 1))) s) count y) in Y. unfold ScratchArena.here in Y,F.
   rewrite F in Y. injection Y as <-;exact T.
Qed.

Theorem exactly s t : proper s->enabled cond s->run undo (dec_clock s) None t ->
 single (image s) (image t).
Proof.
 intros P G [E H]. destruct (JournalUndo.lower _ G) as (n&N&B).
 destruct (JournalStore.opened _ _ _ _ E Logic.I) as (w&W0&K).
 change (ptr (image s) count w) in W0.
 unfold count in W0. unfold ptr in W0,N;rewrite N in W0;injection W0 as <-.
 set (s0:=set_global count (V (word_sub n (W 1))) (dec_clock s)) in *.
 destruct (Unpack.scope _ _ _ _ _ _ _ (conj K H)) as (v&u&V0&_&M&->).
 destruct (place (dec_clock s) n s0 v eq_refl V0) as (j&J&->).
 set (a:=point j n) in *.
 set (s1:=set_var idx (V a) s0) in *.
 assert (A:has idx a s1) by apply WordData.local.
 destruct (Unpack.scope _ _ _ _ _ _ _ M) as (v1&u1&V1&_&M1&->).
 rewrite (first_word _ _ _ A V1) in M1.
 set (s2:=set_var table (V (read (image s1) a 0)) s1) in *.
 assert (A2:has idx a s2) by (apply other;[discriminate|exact A]).
 assert (T2:has table (read (image s1) a 0) s2) by apply WordData.local.
 destruct (Unpack.scope _ _ _ _ _ _ _ M1) as (v2&u2&V2&_&M2&->).
 rewrite (at_slot _ _ _ _ A2 V2) in M2.
 set (s3:=set_var key (V (read (image s2) a 8)) s2) in *.
 assert (A3:has idx a s3) by (apply other;[discriminate|exact A2]).
 assert (T3:has table (read (image s1) a 0) s3) by (apply other;[discriminate|exact T2]).
 destruct (update_ok s3 a u2 P A3 T3 (WordData.local _ _ _) M2) as (h&R&U).
 exists j,n,s3,h;split;[exact J|split;[exact N|split;[exact B|]]].
 split;[exact P|split;[reflexivity|split;[exact R|symmetry;exact U]]].
Qed.
