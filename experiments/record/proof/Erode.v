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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
From Stdlib Require Import FunctionalExtensionality.
Definition gone : word_lab 64:=Word (W 0).
Definition below m n := forall a,m a=n a \/ m a=gone.
Lemma same m : below m m.
Proof. firstorder. Qed.
Lemma join m n h : below m n -> below n h -> below m h.
Proof. intros M N a;specialize (M a);specialize (N a);intuition congruence. Qed.
Lemma erase a m : below ((a =+ gone) m) m.
Proof. intro w;unfold UPDATE;destruct (decide _);auto. Qed.
Lemma restore a w m n : below m n -> n a=Word w -> below ((a =+ Word w) m) n.
Proof. intros M A b;unfold UPDATE;destruct (decide _) as [X|];[subst;auto|apply M]. Qed.
Fixpoint count m (xs:list (word 64)) := match xs with
 | []=>0
 | i::ls=> (if decide (m i=gone) then 0 else 1)+count m ls end.
Lemma cap m xs : count m xs<=N.of_nat (length xs).
Proof. induction xs;[reflexivity|cbn [length count];rewrite Nat2N.inj_succ;destruct (decide _);lia]. Qed.
Lemma mono m n xs : below m n -> count m xs<=count n xs.
Proof.
 intros M. induction xs as [|a l I];[reflexivity|].
 specialize (M a);cbn [count]. destruct (decide _),(decide _);try lia;intuition congruence.
Qed.
Lemma equal m n xs : below m n->count m xs=count n xs ->forall x,In x xs ->m x=n x.
Proof.
 intros M. induction xs as [|a l I];[intros _ x H;contradiction|].
 pose proof (mono _ _ l M) as K. pose proof (M a) as A.
 cbn [count]. destruct (decide _),(decide _);intros H x [<-|U];
 try lia;try solve [intuition congruence];apply I;auto;lia.
Qed.
Definition positions (k:N) := List.map (fun x=>W (N.of_nat x)) (seq 0 (N.to_nat k)).
Lemma through m k : count m (positions k)<=k.
Proof.
 pose proof (cap m (positions k)) as K.
 unfold positions in K;rewrite length_map,length_seq,N2Nat.id in K;exact K.
Qed.
Lemma on_list w k : w2n w<k -> In w (positions k).
Proof.
 intros A. unfold positions;apply in_map_iff. exists (N.to_nat (w2n w));split;
 [rewrite N2Nat.id;apply id_n|apply in_seq;lia].
Qed.
Lemma enumeration : {xs:list (word 64) | (forall m,count m xs<=2^64) /\ (forall w,In w xs)}.
Proof. exists (positions (2^64));split;[intros;apply through|intros;apply on_list,word_span]. Qed.
Definition volume m:=count m (proj1_sig enumeration).
Lemma limit m : volume m<=2^64.
Proof. exact (proj1 (proj2_sig enumeration) m). Qed.
Lemma pin m n : below m n ->volume m=volume n->m=n.
Proof.
 intros M V;apply functional_extensionality;intro w.
 exact (equal m n (proj1_sig enumeration) M V w (proj2 (proj2_sig enumeration) w)).
Qed.
Definition mask s := set_memory (fun _=>gone) (ReadOnly.fixed s).
Definition link s t := mask t=mask s /\ below (memory t) (memory s).
Lemma id s : link s s.
Proof. split;[reflexivity|apply same]. Qed.
Lemma trans s t u : link s t-> link t u->link s u.
Proof. intros [A B] [C D];split;[congruence|exact (join _ _ _ D B)]. Qed.
Lemma silent s t : inert s t->link s t.
Proof.
 intro H;split;[exact (f_equal (set_memory (fun _=>gone)) H)|].
 assert (A:memory t=memory s) by exact (f_equal memory H).
 rewrite A;apply same.
Qed.
Lemma reconstruct s t : mask s=mask t -> memory s=memory t -> locals s=locals t ->
 Echo.erase s=Echo.erase t.
Proof.
 intros M B L. pose proof (f_equal (fun v=>set_memory (memory s) (set_locals (locals s) v)) M) as X.
 cbn beta in X. rewrite B in X at 2. rewrite L in X at 2. destruct s,t;exact X.
Qed.
