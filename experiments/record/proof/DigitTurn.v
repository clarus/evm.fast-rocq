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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under Contract Invoke Iteration Cyclic Progressive AtZero Carried DigitBounds DigitWindow DigitPrice DigitCall NormalCount ShiftMask DigitFlow DigitMemory DigitState DigitPrepared DigitHead BackFill Normalized TopRead Branches HeaderRange Correction ThreeTurns Static SliceScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.

Definition both k s := small lim k s /\ tall s.
Lemma fresh k s x v : x<>lim -> x<>vtop -> both k s -> both k (set_var x v s).
Proof.
 intros M A [N (w&H&L)]. split;[apply HeaderRange.fresh;assumption|].
 exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
Lemma track k p q a b : motion unitUp lim p=Some false -> motion unitUp vtop p=Some false ->
 bound p a -> under (both k) q b -> under (both k) (Seq p q) (a+b).
Proof.
 intros M A Y Z. eapply then_under;[exact Y| |exact Z].
 intros s t _ [N T] E. split;[exact (HeaderRange.keep _ _ _ _ _ _ M N E I)|exact (ThreeTurns.keep _ _ _ _ A T E I)].
Qed.
Lemma dec k x sh e p b : x<>lim -> x<>vtop -> under (both k) p b ->
 under (both k) (Dec x sh e p) b.
Proof.
 intros M A B; eapply define_under;[|exact B]. intros;apply fresh;assumption.
Qed.
Lemma few k x p b : under (small lim k) p b ->
 under (both k) (Seq (While reduce (Correction.adjust ThreeTurns.guard x plusTop)) p) (3+b).
Proof.
 intros B. eapply sequence;[| |exact B].
 - intros s P [_ T];exact (ThreeTurns.cost x s P T).
 - intros s t _ [N _] E. eapply HeaderRange.keep;[|exact N|exact E|exact I];reflexivity.
Qed.
Lemma outer k l p b : motion MinusOne jj p=Some true -> motion unitUp lim p=Some false ->
 motion unitUp vtop p=Some false -> under (both k) p b ->
 under (fun s=>span k l s /\ tall s) (section_loop p) (l*(1+b)).
Proof.
 intros A B M K. apply (counted _ _ _ (Fall false jj (lit 0))).
 - unfold plan,Credits.choose,steps,ref,lit;cbn beta iota. rewrite A;reflexivity.
 - intros s [[(w&H&L) _] _]. cbn [Credits.credit]. rewrite (value_has _ _ _ _ H).
   cbn [ReachGuard.index];lia.
 - intros;assumption.
 - intros s r t [[(w&H&L) X] Y] G E R. split;[|exact (ThreeTurns.keep (dec_clock s) _ _ _ M Y E R)].
   pose proof (proj2 (MotionProof.sound _ _ _ _ A _ (dec_clock s) _ _ H E
     ltac:(destruct r as [[]|];try contradiction;exact I))) as Z.
   split;[|exact (HeaderRange.keep _ _ (dec_clock s) _ _ _ B X E R)].
   exists (word_sub w (W 1));split;[exact Z|].
   destruct (ReachGuard.test false _ _ _ G) as (a&z&V&U&D).
   change (has jj z s) in U. unfold has in H,U;rewrite H in U;injection U as U;subst z.
   pose proof (retreat false w ltac:(change (0<w2n w);change (w2n a<w2n w) in D;lia)) as D'.
     change (w2n (word_sub w (W 1))+1=w2n w) in D';lia.
 - intros s C [[_ X] Y];exact (K _ C (conj X Y)).
Qed.
Definition ready n m s := span n (m-n+1) s /\ tall s /\ sizes 8 s.
Lemma start n m : 2<=n<=m -> m<=8 ->
 normal (hot n m) (Assign Local jj blocks) (ready n m).
Proof.
 intros L H s t C [M [N (w&A&B)]] E.
 assert (G:gives s blocks (W (m-n+1))).
 { apply add_n;[apply sub_n;[exact M|exact N|lia|lia]|apply lit_ok]. }
 pose proof (assigned _ _ _ _ _ G E) as T;subst t.
 split;[split|split].
 - exists (W (m-n+1));split;[apply WordData.local|rewrite natural;lia].
 - exists (W n);split;[apply fresh_scope;[discriminate|assumption]|rewrite natural;lia].
 - exists w;split;[apply fresh_scope;[discriminate|assumption]|assumption].
 - apply fresh_sizes;[discriminate|discriminate|apply (Branches.fit _ _ _ M N);lia].
Qed.
Lemma main n m p q a b : 2<=n<=m -> m<=8 -> motion MinusOne jj p=Some true ->
 motion unitUp lim p=Some false -> motion unitUp mm p=Some false -> motion unitUp vtop p=Some false ->
 under (both n) p a -> under (sizes 8) q b ->
 under (hot n m) (Seq (Assign Local jj blocks) (Seq (section_loop p) q)) ((m-n+1)*(1+a)+b).
Proof.
 intros L H A B C D X Y.
 eapply (DigitFlow.track _ (ready n m) _ _ 0);[apply leaf;exact I|apply start;assumption|].
 eapply sequence;[| |exact Y].
 - intros s P [S [T _]]. exact (outer _ _ _ _ A B D X s P (conj S T)).
 - intros s t _ [_ [_ S]] E. eapply DigitBounds.remains;[| |exact S|exact E];
   unfold section_loop;cbn [motion];[rewrite C|rewrite B];reflexivity.
Qed.
Lemma head n m x sh e p b : x<>lim -> x<>mm -> x<>vtop ->
 under (hot n m) p b -> under (hot n m) (Dec x sh e p) b.
Proof.
 intros L U T B; eapply define_under;[|exact B].
 intros s v [M [N (w&A&H)]] _;split;[apply fresh_scope;assumption|split;[apply fresh_scope;assumption|]].
 exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
