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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Cyclic Affine Access RecordIO DigitBounds DigitStore DigitFlow DigitMemory DigitState DigitHead BackFill Progressive.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition fields a n m s := has un (plus a 0) s /\ has vn (plus a 144) s /\
 has mm (W m) s /\ has lim (W n) s.
Definition scaled a n m s := fields a n m s /\ exists w,high w /\ saved a (dest n) w s.
Definition hot n m s := has mm (W m) s /\ has lim (W n) s /\ exists w,has vtop w s /\ high w.
Lemma persist a n m p s t : motion unitUp un p=Some false -> motion unitUp vn p=Some false ->
 motion unitUp mm p=Some false -> motion unitUp lim p=Some false ->
 fields a n m s -> evaluate (p,s)=(None,t) -> fields a n m t.
Proof.
 intros A B C D (U&V&M&N) E.
 split;[exact (DigitFlow.remains _ _ _ _ _ A U E)|]. split;[exact (DigitFlow.remains _ _ _ _ _ B V E)|].
 split;[exact (DigitFlow.remains _ _ _ _ _ C M E)|exact (DigitFlow.remains _ _ _ _ _ D N E)].
Qed.
Lemma store a n m e f i :
 i<dest n -> dest n<2^64 -> scalar f ->
 (forall s,fields a n m s -> gives s e (plus a i)) ->
 normal (scaled a n m) (Store e f) (scaled a n m).
Proof.
 intros L H S A s t C [F (w&Y&W0)] E.
 split;[eapply persist;[| | | |exact F|exact E];reflexivity|].
 exists w;split;[exact Y|]. eapply protect;[|exact (A s F)|exact S|exact E| | |exact W0];lia.
Qed.
Definition prepare x := Assign Local ix (Op Sub [ref x;lit 1]).
Lemma result s t x m : 0<m<=8 -> has x (W m) s -> evaluate (prepare x,s)=(None,t) ->
 t=set_var ix (V (W (m-1))) s.
Proof. intros L M E;apply (assigned _ _ _ _ _ (sub_n _ _ _ _ 1 (WordData.var _ _ _ M)
 (lit_ok s 1) ltac:(lia) ltac:(lia)) E). Qed.
Lemma ready a n m : 0<m<=8 ->
 normal (scaled a n m) (prepare mm) (fun s=>scaled a n m s /\ BackFill.index 7 s).
Proof.
 intros L s t P [F H] E. destruct F as (U&V&M&N).
 pose proof (result _ _ _ _ L M E) as T. split.
 - split;[eapply persist;[| | | | |exact E];[reflexivity|reflexivity|reflexivity|reflexivity|repeat split;assumption]|].
   destruct H as (w&B&D). rewrite T. exists w;split;[assumption|exact D].
 - rewrite T. exists (m-1);split;[apply WordData.local|lia].
Qed.
Lemma kept a n m e : 2<=n<=8 -> scalar e ->
 normal (fun s=>scaled a n m s /\ BackFill.index 7 s) (BackFill.fill un e) (scaled a n m).
Proof.
 intros L S s t C [[F (w&H&W0)] J] E. split.
 - eapply persist;[| | | |exact F|exact E];reflexivity.
 - exists w;split;[exact H|].
   exact (proj2 (proj2 (BackFill.preserve a 0 un 7 (dest n) w e
    ltac:(discriminate) ltac:(lia) ltac:(unfold dest;lia) ltac:(unfold dest;lia) S _ _ C
    (conj (proj1 F) (conj J W0)) E))).
Qed.
Lemma crown a n m s v : 2<=n<=8 -> scaled a n m s ->
 eval s (panLang.Load One (at_end vn))=Some v -> hot n m (set_var vtop v s).
Proof.
 intros L [(_&V0&M&N) (w&H&W0)] E.
 assert (G:gives s (at_end vn) (plus a (dest n))).
 { apply address;[exact V0|apply sub_n;[exact N|reflexivity|lia|lia]]. }
 pose proof (inspected _ _ _ _ _ G W0 E) as K;subst v.
 split;[apply fresh_scope;[discriminate|assumption]|]. split;[apply fresh_scope;[discriminate|assumption]|].
 exists w;split;[apply WordData.local|assumption].
Qed.
Definition tail e f g h p := Seq (Store (ref vn) e) (Seq (Store (cell (ref un) (ref mm)) f)
 (Seq (prepare mm) (Seq (BackFill.fill un g)
 (Seq (Store (ref un) h) (Dec vtop One (panLang.Load One (at_end vn)) p))))).
Lemma price a n m e f g h p b : 2<=n<=8 -> 0<m<=8 ->
 scalar e -> scalar f -> scalar g -> scalar h ->
 under (hot n m) p b -> under (scaled a n m) (tail e f g h p) (7+b).
Proof.
 intros L H A B C D K. unfold tail. eapply (DigitFlow.track _ (scaled a n m) _ _ 0);[apply leaf;exact I| |].
 - eapply store with (i:=144);[unfold dest;lia|unfold dest;lia|exact A|intros s (_&V0&_);exact V0].
 - eapply (DigitFlow.track _ (scaled a n m) _ _ 0);[apply leaf;exact I| |].
   + eapply store with (i:=0+m*8);[unfold dest;lia|unfold dest;lia|exact B|].
     intros s (U&_&M&_). apply address;assumption.
   + eapply (DigitFlow.track _ (fun s=>scaled a n m s /\ BackFill.index 7 s) _ _ 0);
     [apply leaf;exact I|apply ready;assumption|].
     eapply (sequence _ (scaled a n m) _ _ 7).
     * intros s P [_ J];exact (BackFill.cost un g 7 ltac:(lia) s P J).
     * apply kept;assumption.
     * eapply (DigitFlow.track _ (scaled a n m) _ _ 0);[apply leaf;exact I| |].
       -- eapply store with (i:=0);[unfold dest;lia|unfold dest;lia|exact D|intros s (U&_);exact U].
       -- eapply define_under;[intros s v;apply crown;assumption|exact K].
Qed.
