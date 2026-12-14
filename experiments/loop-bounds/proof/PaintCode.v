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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Quartet Buffer FrameCode FrameFields StoreFour PolyCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData FrameFields Buffer.
Implicit Types (x y c d:word 64) (i j k n:N) (copy wide:bool).

Definition src := strlit "src".
Definition dst := strlit "dst".
Definition ix := strlit "i".
Definition lim := strlit "n".
Definition at_of name j := if j=?0 then Op Add [ref name;ref ix]
 else Op Add [ref name;ref ix;lit j].
Definition poke copy wide j :=
 let x:=at_of dst j in let y:=at_of src j in
 if wide then Store x (if copy then panLang.Load One y else lit 0)
 else StoreByte x (if copy then LoadByte y else lit 0).
Definition advance k := Op Add [ref ix;lit k].
Definition step copy wide ks k :=
 List.fold_right (fun j p=>Seq (poke copy wide j) p)
 (Assign Local ix (advance k)) ks.
Definition cond k := if k=?1 then Cmp Lower (ref ix) (ref lim)
 else Cmp NotLower (ref lim) (advance k).
Definition pass copy wide ks k := While (cond k) (step copy wide ks k).
Definition block copy :=
 Seq (pass copy true [0;8;16;24] 32) (pass copy true [0] 8).
Definition choose copy := If
 (Cmp Equal (Op And [if copy then Op Or [ref dst;ref src] else ref dst;lit 7]) (lit 0))
 (block copy) Skip.
Definition tail copy := Seq (pass copy false [0;1;2;3;4;5;6;7] 8)
 (Seq (pass copy false [0] 1) (panLang.Return (lit 0))).
Definition body copy := Dec ix One (lit 0) (Seq (choose copy) (tail copy)).
Lemma copy_eq : routine guestFn_memcpy=body true.
Proof. reflexivity. Qed.
Lemma zero_eq : routine guestFn_memzero=body false.
Proof. reflexivity. Qed.
Definition delta a n s t :=
 globals t=globals s /\ be t=be s /\ limited a n (memory s) (memory t).
Lemma nil a n s : delta a n s s.
Proof. split;[reflexivity|split;[reflexivity|apply Buffer.same]]. Qed.
Lemma join a n s t u : delta a n s t->delta a n t u->delta a n s u.
Proof.
 intros [G [B M]] [H [C N]]. split;[congruence|split;[congruence|exact (Buffer.join _ _ _ _ _ M N)]].
Qed.
Definition keep a n i s :=
 has dst a s /\ has lim (W n) s /\ has ix (W i) s.
Lemma follows a n i s t : keep a n i s ->locals t=locals s->keep a n i t.
Proof. unfold keep,has. intros H E;rewrite E;exact H. Qed.
Lemma ptr s a n i j : keep a n i s->gives s (at_of dst j) (plus a (i+j)).
Proof.
 intros [D [_ X]]. unfold at_of. destruct (j=?0) eqn:B.
 - apply N.eqb_eq in B. subst j;rewrite N.add_0_r. exact (WordData.add _ _ _ _ _ (var _ _ _ D) (var _ _ _ X)).
 - unfold gives,V. apply Triple.nested. apply WordData.add;[exact D|].
   exact (add_n _ _ _ _ _ (var _ _ _ X) (lit_ok s j)).
Qed.
