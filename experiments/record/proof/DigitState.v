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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Cyclic ZeroProduct ZeroCalls Carried DigitFlow DigitStore DigitOut DigitLength LastDigit DigitBounds DigitCall DigitMemory.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition up := strlit "u".
Definition vp := strlit "v".
Definition divisor := strlit "d".
Definition input s := has mm (W 8) s /\ (exists w,has up w s) /\ exists d,contains s divisor d /\ d<>zero.
Definition terrain a s := anchor a s /\ has dq (plus a 216) s /\ has dr (plus a 352) s /\ has vp (plus a 560) s.
Definition seeded a s := terrain a s /\ input s /\ digits (plus a 560) s.
Definition top n := 560+(n-1)*8.
Definition leading a n s := 1<=n<=8 /\ exists d,0<d<2^32 /\ saved a (top n) (W d) s.
Definition known a s := terrain a s /\ input s /\ exists n,has lim (W n) s /\ leading a n s.
Definition counts a s := terrain a s /\ exists n m,has lim (W n) s /\ has leftLen (W m) s /\
 leading a n s /\ m<=8.
Definition passed a s := counts a s /\ number lim s<=number leftLen s.
Definition invariant a s := terrain a s /\ input s.
Lemma other s x y z v : y<>x -> contains s x v -> contains (set_var y z s) x v.
Proof. unfold contains;intros D E;rewrite (Carried.other _ _ _ _ D);assumption. Qed.
Lemma new_input s x z : x<>mm -> x<>up -> x<>divisor -> input s -> input (set_var x z s).
Proof.
 intros M U D [A [[w B] [v [C E]]]];split;[apply fresh_scope;assumption|].
 split;[exists w;apply fresh_scope;assumption|exists v;split;[apply other;assumption|assumption]].
Qed.
Lemma add_terrain s t a x z : x<>dq -> x<>dr -> x<>vp -> terrain a s -> globals t=globals s ->
 terrain a (set_var x z (set_locals (locals s) t)).
Proof.
 intros D R V0 (A&B&C&F) G. split.
 - unfold anchor. cbn [set_var set_locals globals];rewrite G;exact A.
 - split;[apply DigitFlow.fresh;assumption|split;apply DigitFlow.fresh;assumption].
Qed.
Lemma produced a : normal (invariant a)
 (Call (Some (None,None)) DigitOut.name [ref vp;ref divisor]) (seeded a).
Proof.
 eapply DigitFlow.call with (a:=0) (S:=fun s=>emitted s (plus a 560)).
 - intros s P [[_ [_ [_ H]]] [_ [_ (d&D&Z)]]]. eapply DigitOut.aim;[exact P|exact H|exact D|exact Z].
 - intros s v t [[A [B [C D]]] H] [G T]. split;[|split;[exact H|exact T]].
   split;[unfold anchor;cbn [set_locals globals];rewrite G;exact A|].
   split;[exact B|split;[exact C|exact D]].
Qed.
Lemma heads s a (v:v 64) t : seeded a s -> LastDigit.answer s (plus a 560) v t ->
 known a (set_var lim v (set_locals (locals s) t)).
Proof.
 intros [R [U [P (i&L&w&H&F)]]] [[M G] (n&->&B&D)].
 split;[apply add_terrain;[discriminate|discriminate|discriminate|exact R|assumption]|].
 split;[apply new_input;[discriminate|discriminate|discriminate|exact U]|].
 exists n;split;[apply WordData.local|]. destruct D as [[Z K]|[A (b&Y&E)]].
 - exfalso;apply F. specialize (K i L);unfold at_pos in K,H;congruence.
 - split;[lia|]. destruct (P (n-1) ltac:(lia)) as (c&C&T).
   unfold at_pos in Y,C;rewrite Y in C;injection C as C;subst c.
   exists (w2n b);split.
   + split;[|exact T]. destruct (N.eq_dec (w2n b) 0) as [Z|];[|lia]. exfalso;apply E;rewrite <- Z,id_n;reflexivity.
   + unfold saved,top. cbn [set_var set_locals memory]. rewrite M,<- Cyclic.append,id_n;exact Y.
Qed.
Definition response s v t := still s t /\ exists m,v=V (W m) /\ m<=8.
Lemma second s a : proper s -> known a s ->
 target s DigitLength.name [ref up;ref mm] 8 (response s).
Proof.
 intros P [_ [[M [[w W0] _]] _]] args p loc ret E L.
 pose proof (LastDigit.aim s (ref up) (ref mm) w P W0 M args p loc ret E L) as A.
 eapply refine_result;[exact A|auto|]. intros v t [S (m&V0&B&_)];split;[assumption|exists m;auto].
Qed.
Lemma pair s a v t : known a s -> response s v t -> counts a (set_var leftLen v (set_locals (locals s) t)).
Proof.
 intros [R [_ (n&N&B&d&L&A)]] [[M G] (m&->&H)].
 split;[apply add_terrain;[discriminate|discriminate|discriminate|exact R|assumption]|].
 exists n,m;split;[apply DigitFlow.fresh;[discriminate|assumption]|].
 split;[apply WordData.local|split;[|assumption]]. split;[assumption|exists d;split;[assumption|]].
 unfold saved;cbn [set_var set_locals memory];rewrite M;assumption.
Qed.
