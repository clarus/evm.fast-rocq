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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException.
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

Record Pair := frame { exec:word 64; cont:word 64 }.
Implicit Types (f g:Pair) (fs gs:list Pair).
Definition covers f w := (exists i,i<280 /\ w=plus (exec f) i) \/
 (exists j,j<104 /\ w=plus (cont f) j).
Definition apart f g := forall w,covers f w->covers g w->False.
Definition separate f := forall i j,i<280->j<104->plus (exec f) i<>plus (cont f) j.
Inductive distinct : list Pair->Prop :=
| nil_ok : distinct []
| cons_ok f fs : separate f->(forall g,In g fs->apart f g)->distinct fs->distinct (f::fs).
Inductive linked m : list Pair->Prop :=
| bottom f : read m (cont f) 16=W 0 ->linked m [f]
| push f g fs :
  read m (cont f) 16<>W 0 -> read m (cont f) 0=exec g ->read m (cont f) 8=cont g ->
  linked m (g::fs)->linked m (f::g::fs).
Definition current m f := ptr m ev (exec f) /\ ptr m cc (cont f).
Definition chain m f fs :=
 current m f /\ distinct (f::fs) /\ linked m (f::fs) /\ (exists x,ptr m empty x).

Definition awake m f := read m (cont f) 32=W 0 /\ read m (exec f) 104<>W 0.
Definition flag m f := if classical_dec (awake m f) then 1 else 0.
Definition gas m f := w2n (read m (exec f) 64)+w2n (read m (exec f) 192).
Definition weight m f := gas m f+1+flag m f.
Fixpoint total m fs := match fs with
 | []=>0 | f::gs=>weight m f+total m gs end.
Definition budget m n := exists f fs,chain m f fs /\ n=total m (f::fs).
Definition with_guard (Q:World->list Pair->Prop) m n :=
 exists f fs,chain m f fs /\ Q m (f::fs) /\ n=total m (f::fs).

Lemma field_eq m name a k : ptr m name a->cell m name k (read m a k).
Proof.
 intros P. exists a;split;[exact P|]. unfold read;destruct (mem _ _);reflexivity.
Qed.
Lemma on m f : current m f->(FrameFields.ready m<->awake m f).
Proof.
 intros [E C];split.
 - intros [X [w [Y Z]]]. split;[exact (known _ _ _ _ _ C X)|].
   rewrite (known _ _ _ _ _ E Y);assumption.
 - intros [X Y]. split;[rewrite <-X;apply field_eq,C|].
   eexists;split;[apply field_eq,E|exact Y].
Qed.
Lemma activity m f : current m f->active m=flag m f.
Proof.
 intros A. pose proof (on _ _ A). unfold active,flag. destruct (classical_dec _),(classical_dec _);tauto.
Qed.
Lemma leaf m f fs : chain m f fs->subframe m->exists g gs,fs=g::gs.
Proof.
 intros [[E C] [_ [L _]]] (w&H&D).
 destruct fs as [|g gs];[|eauto]. inversion L;subst.
 rewrite (known _ _ _ _ _ C H) in *. contradiction.
Qed.
Lemma one m f fs : chain m f fs->~subframe m->fs=[].
Proof.
 intros [[E C] [_ [L _]]] H. destruct fs;[reflexivity|]. inversion L;subst;exfalso.
 apply H. eexists;split;[apply field_eq,C|assumption].
Qed.
Lemma positive m f : 1<=weight m f.
Proof. unfold weight;lia. Qed.
Lemma cap m f : weight m f<=2^65.
Proof.
 unfold weight,gas,flag. pose proof (word_span (read m (exec f) 64)).
 pose proof (word_span (read m (exec f) 192)). destruct (classical_dec _);lia.
Qed.
Lemma unique m f fs : linked m (f::fs)->forall gs,linked m (f::gs)->fs=gs.
Proof.
 revert f. induction fs as [|g fs IH];intros f H gs L.
 - inversion H;subst;inversion L;subst;[reflexivity|contradiction].
 - inversion H;subst;inversion L;subst;[contradiction|].
   match goal with
    | A:read _ _ 0=exec ?h,B:read _ _ 8=cont ?h,C:linked _ (?h::_) |- _ =>
      assert (g=h) by (destruct g,h;cbn in *;congruence);subst h
   end.
   f_equal;eapply IH;eassumption.
Qed.
