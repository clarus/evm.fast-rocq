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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition node := strlit "node".
Definition slot := strlit "slot".
Definition level := strlit "level".
Definition out := strlit "result".
Definition go := strlit "go".
Definition rName := strlit "r".
Definition nn:=strlit "next_node".
Definition ns:=strlit "next_slot".
Definition nl:=strlit "next_level".
Definition dead s := has go (W 0) s.
Definition linked s := forall a b,has slot a s -> has node b s->a<>W 0->b<>W 0->memory s a=Word b.
Definition start s := linked s /\ exists w,has out w s.
Definition ready s := has go (W 1) s /\ exists a b c d,
 has node a s /\ has slot b s /\ has level c s /\ has out d s.
Definition others x := x<>go /\ x<>out /\ x<>slot /\ x<>node /\ x<>level.
Definition frame s t := forall x,others x->Frame.same x s t.
Definition track s t := Erode.link s t /\ frame s t.
Lemma ident s : track s s.
Proof. split;[apply Erode.id|intros x H;reflexivity]. Qed.
Lemma join s t u : track s t->track t u->track s u.
Proof.
 intros [A B] [C D];split;[exact (Erode.trans _ _ _ A C)|].
 intros x X;exact (eq_trans (D x X) (B x X)).
Qed.
Definition radix:=18446744073709551616.
Definition tag s := if number go s=?0 then 0 else
 1+number node s+radix*(number slot s+radix*(number level s+radix*(number out s+radix*volume (memory s)))).
Definition total := 2^321.
Lemma width x s : number x s<radix.
Proof.
 unfold number. destruct (FLOOKUP _ _) as [[[w]| | ]|];try reflexivity;apply word_span.
Qed.
Lemma bounded s : tag s<total.
Proof.
 pose proof (width node s);pose proof (width slot s);pose proof (width level s);
 pose proof (width out s);pose proof (Erode.limit (memory s)).
 unfold tag,total. unfold radix in *;destruct (_=?_);lia.
Qed.
Lemma equal_words x s t a b : has x a s->has x b t ->number x s=number x t->Frame.same x s t.
Proof.
 intros A B H. rewrite (numeric _ _ _ A),(numeric _ _ _ B) in H.
 apply word_eq_w2n in H;subst;exact (eq_trans B (eq_sym A)).
Qed.
Lemma unpack s t : ready s->ready t ->tag s=tag t->
 volume (memory s)=volume (memory t) /\ (frame s t->locals s=locals t).
Proof.
 intros [G (a&b&c&d&A&B&C&D)] [H (v&w&x&y&V&U&X&Y)] J.
 unfold tag in J;rewrite (numeric _ _ _ G),(numeric _ _ _ H) in J.
 change (w2n (W 1)=?0) with false in J. cbn beta iota in J.
 pose proof (width node s);pose proof (width slot s);pose proof (width level s);pose proof (width out s).
 pose proof (width node t);pose proof (width slot t);pose proof (width level t);pose proof (width out t).
 unfold radix in *. split;[lia|].
 intros F;symmetry;apply fmap_ext;intro z.
 destruct (decide (z=go)) as [->|];[exact (eq_trans H (eq_sym G))|].
 destruct (decide (z=node)) as [->|];[apply (equal_words _ _ _ _ _ A V);lia|].
 destruct (decide (z=slot)) as [->|];[apply (equal_words _ _ _ _ _ B U);lia|].
 destruct (decide (z=level)) as [->|];[apply (equal_words _ _ _ _ _ C X);lia|].
 destruct (decide (z=out)) as [->|];[apply (equal_words _ _ _ _ _ D Y);lia|].
 apply F;unfold others;auto.
Qed.
Lemma lock s t : track s t->ready s->ready t->tag s=tag t-> Echo.erase s=Echo.erase t.
Proof.
 intros [[M B] F] A C T. destruct (unpack _ _ A C T) as [E H].
 apply reconstruct;[symmetry;exact M|symmetry;apply pin;auto|exact (H F)].
Qed.
Lemma distinguish s t : ready s->dead t->tag s<>tag t.
Proof.
 intros [G _] H. unfold tag. rewrite (numeric _ _ _ G),(numeric _ _ _ H).
 change (w2n (W 1)=?0) with false;change (w2n (W 0)=?0) with true;cbn beta iota;lia.
Qed.
Lemma sink s : dead s->~enabled (nz go) s.
Proof.
 intros Z G. destruct (live _ _ G) as [w [X V]].
 unfold dead,has in Z;unfold has in X;rewrite Z in X;injection X as X;subst;discriminate V.
Qed.
