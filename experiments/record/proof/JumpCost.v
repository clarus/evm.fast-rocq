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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Meter MeterCall Quiet Scoped Walks Rate Contract Carried AtZero DigitFlow JumpStep BlockCode EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition finish p := Seq p (Assign Local pc (Op Add [ref pc;ref adv])).
Definition jump p := Dec opName One (LoadByte JumpStep.cursor)
 (Dec adv One (lit 1) (finish p)).
Lemma moved p s t w : JumpStep.safe p -> motion unitUp pc p=Some false ->
 has pc w s->evaluate (jump p,s)=(None,t) ->
 exists v,has pc (word_add w v) t /\ 1<=w2n v<=33.
Proof.
 intros A M P E. unfold jump in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s _) as [x|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (Dec _ _ _ _,_)) as [z u] eqn:F;injection E as Z U;subst z t.
 rewrite evaluate_unfold in F;cbn [evaluate_body] in F.
 change (eval _ (lit 1)) with (Some (V (W 1))) in F. cbn beta iota in F.
 destruct (bool_decide _);[|discriminate F]. destruct (evaluate (finish _,_)) as [z t] eqn:G.
 injection F as Z U;subst z u.
 set (m:=set_var opName x s).
 set (k:=set_var adv (V (W 1)) m).
 destruct (AtZero.join _ _ k t G) as [y [J L]].
 assert (Y:good k) by (exists (W 1);split;[apply WordData.local|change (1<=1<=33);lia]).
 destruct (A _ _ Y J) as (v&D&Q).
 assert (B:has pc w k) by (do 2 (apply fresh_scope;[discriminate|]);assumption).
 pose proof (shrinks _ _ M _ _ _ B J) as H.
 pose proof (DigitFlow.assigned _ _ _ _ _ (WordData.add _ _ _ _ _ (WordData.var _ _ _ H) (WordData.var _ _ _ D)) L) as T.
 exists v;split;[|assumption].
 change (has pc (word_add w v) (restore opName s (restore adv m t))).
 unfold has. rewrite (restored pc opName _ _ ltac:(discriminate)),(restored pc adv _ _ ltac:(discriminate)),T.
 apply WordData.local.
Qed.
Definition left s := 1+(hi-N.max lo (observed (dec_clock s) JumpStep.cursor)).
Lemma decreasing e p : JumpStep.safe p -> motion unitUp pc p=Some false ->
 motion unitUp src (jump p)=Some false ->
 rank e (jump p) left (1+(hi-lo)).
Proof.
 intros A M U;split;[intros;unfold left;lia|].
 intros s C G;split;[unfold left;lia|]. intros r t E R.
 destruct (declare_read opName One _ _ _ (byte_read JumpStep.cursor) (dec_clock s) C _ _ E R) as (z&H&B).
 apply sum_eval in H as (x&w&X&W0&->).
 destruct (MotionProof.sound _ _ _ _ U x (dec_clock s) r t X E
   ltac:(destruct r as [[]|];try contradiction;exact I)) as [-> T].
 destruct (moved _ _ _ _ A M W0 E) as (v&Y&J).
 pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ T) (WordData.var _ _ _ Y)) as L.
 pose proof (WordData.add (dec_clock s) (ref src) (ref pc) _ _ X W0) as K.
 unfold left,observed,JumpStep.cursor. unfold gives,V in K,L.
 change (eval (dec_clock t) _) with (eval (set_clock (clock t-1) t) JumpStep.cursor).
 unfold JumpStep.cursor;rewrite eval_set_clock,K,L,WORD_ADD_ASSOC.
 change (1+(hi-N.max lo (w2n (word_add (word_add x w) v))) < 1+(hi-N.max lo (w2n (word_add x w)))).
 rewrite after_add;unfold mapped,hi,lo,last in *;lia.
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn_compute_jumpdests) b}.
Proof.
 eexists. cbn [routine guestFn_compute_jumpdests body].
 Rate.separate encoded_ok. eapply Walks.repeated;[eapply decreasing;[JumpStep.solve_branch|reflexivity|reflexivity]|Rate.derive encoded_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "compute_jumpdests") fee.
Proof.
 eapply Meter.assign;[exact code_compute_jumpdests|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
