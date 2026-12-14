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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under Contract Invoke Iteration Cyclic Progressive AtZero Carried DigitBounds DigitWindow DigitPrice DigitCall NormalCount ShiftMask DigitFlow DigitMemory DigitState DigitPrepared DigitHead BackFill Normalized.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition positions a n m s := Normalized.fields a n m s /\ has vp (plus a 560) s /\ leading a n s.
Definition loaded a n m s := Normalized.fields a n m s /\ has vp (plus a 560) s /\
 exists j d,has ShiftMask.count (W j) s /\ tight d j 1 /\ saved a (top n) (W d) s.
Definition data a n s v t := still s t /\ exists j d,v=V (W j) /\ tight d j 1 /\ saved a (top n) (W d) s.
Definition input_digit := panLang.Load One (at_end vp).
Lemma get a n m s : proper s -> positions a n m s ->
 target s NormalCount.name [input_digit] 0 (data a n s).
Proof.
 intros P [(_&_&_&N) [U [L (d&D&Y)]]] args p loc ret E F.
 cbn [OPT_MMAP] in E. destruct (eval s input_digit) as [v|] eqn:G;[|discriminate E].
 pose proof (head_at _ _ _ _ L U N Y _ G) as B;subst v.
 pose proof (NormalCount.aim _ _ _ P G D args p loc ret ltac:(cbn [OPT_MMAP];rewrite G;exact E) F) as A.
 eapply refine_result;[exact A|auto|].
 intros u t [H (j&->&J)]. split;[assumption|exists j,d;auto].
Qed.
Lemma store a n m s t v : positions a n m s -> data a n s v t ->
 loaded a n m (set_var ShiftMask.count v (set_locals (locals s) t)).
Proof.
 intros [(U&V0&M&N) [X _]] [[H G] (j&d&->&J&Y)].
 split;[unfold Normalized.fields;repeat split;apply DigitFlow.fresh;solve [discriminate|assumption]|].
 split;[apply DigitFlow.fresh;[discriminate|assumption]|]. exists j,d.
 split;[apply WordData.local|split;[exact J|]]. unfold saved;cbn [set_var set_locals memory];rewrite H;exact Y.
Qed.
Definition running a n m s := loaded a n m s /\ has ix (W (n-1)) s.
Lemma begin a n m : 2<=n<=8 -> normal (loaded a n m) (prepare lim) (running a n m).
Proof.
 intros L s t P [F [X (j&d&J&B&Y)]] E.
 pose proof (Normalized.result _ _ _ _ ltac:(split;[|exact (proj2 L)];lia) (proj2 (proj2 (proj2 F))) E) as T.
 split;[|rewrite T;apply WordData.local].
 split;[eapply persist;[| | | |exact F|exact E];reflexivity|].
 rewrite T. split;[apply fresh_scope;[discriminate|assumption]|].
 exists j,d. split;[apply fresh_scope;[discriminate|assumption]|split;[exact B|exact Y]].
Qed.
Lemma done a n m y : 2<=n<=8 ->
 normal (running a n m) (BackFill.fill vn (mix (at_i vp) y)) (scaled a n m).
Proof.
 intros L s t C [[F [X (j&d&J&B&Y)]] I] E. split.
 - eapply persist;[| | | |exact F|exact E];reflexivity.
 - exact (BackFill.first _ _ _ _ _ _ _ C L (proj1 (proj2 F)) X I J B Y E).
Qed.
Definition make y p := DecCall ShiftMask.count One NormalCount.name [input_digit]
 (Seq (prepare lim) (Seq (BackFill.fill vn (mix (at_i vp) y)) p)).
Lemma work a n m y p b : 2<=n<=8 -> under (scaled a n m) p b ->
 under (positions a n m) (make y p) (1+0+(0+(7+b))).
Proof.
 intros L B. unfold make. eapply DigitFlow.called with (Q:=loaded a n m) (S:=data a n).
 - intros;apply get with (m:=m);assumption.
 - intros;apply store;assumption.
 - eapply (DigitFlow.track _ (running a n m));[apply leaf;exact I|apply begin;exact L|].
   eapply sequence;[|apply done;exact L|exact B].
   intros s C [_ I]. eapply BackFill.cost;[lia|exact C|exists (n-1);split;[exact I|lia]].
Qed.
