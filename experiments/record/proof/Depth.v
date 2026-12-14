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
From Candidate.Round Require Import Mapped Charge Progress Ceiling Halve Foundation Under.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Definition dl := strlit "dl".
Definition dn := strlit "dn".
Definition target := strlit "target".
Definition low x s := exists w, has x w s /\ w2n w<=63.
Definition pair x y s := low x s /\ low y s.
Lemma written x s v : small v -> low x (set_var x v s).
Proof.
 intros (w&->&H). exists w;split;[|assumption].
 unfold has. cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma kept x y s t v : y<>x -> low x s -> low x (set_var y v (set_locals (locals s) t)).
Proof. intros D (w&H&B). exists w. split;[apply fresh_scope;assumption|assumption]. Qed.
Lemma preserve x y p s t : motion unitUp x p=Some false -> motion unitUp y p=Some false ->
 pair x y s -> evaluate (p,s)=(None,t) -> pair x y t.
Proof.
 intros X Y [(a&A&L) (b&B&K)] E. split.
 - exists a;split;[exact (proj2 (MotionProof.sound _ _ _ _ X a _ _ _ A E I))|assumption].
 - exists b;split;[exact (proj2 (MotionProof.sound _ _ _ _ Y b _ _ _ B E I))|assumption].
Qed.
Lemma low_eval x s : low x s -> exists v,eval s (ref x)=Some v /\ small v.
Proof. intros (w&W&L). exists (ValWord w);split;[exact W|exists w;auto]. Qed.
Lemma log_confirms P xs : confirms P logName xs small.
Proof.
 intros s C H args A p loc ret L v t E. unfold lookup_code in L. rewrite log_bind in L.
 cbn [binding guestFn_ceil_log2] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as G J R. subst p. exact (log_result _ _ _ E).
Qed.
Lemma max_result s v t :
 low (strlit "a") s -> low (strlit "b") s ->
 evaluate (routine guestFn_max,s)=(Some (panSem.Return v),t) -> small v.
Proof.
 intros (a&A&X) (b&B&Y) E. unfold has in A,B.
 cbn [routine guestFn_max body] in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite fix_clock_evaluate in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E. rewrite A,B in E.
 cbn [ValWord] in E. destruct (negb _) in E.
 - rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E. rewrite A in E.
   destruct (_ <=? _) in E;[|discriminate E]. injection E as V U;subst v. exists a;auto.
 - rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E. rewrite B in E.
   destruct (_ <=? _) in E;[|discriminate E]. injection E as V U;subst v. exists b;auto.
Qed.
Lemma max_confirms : confirms (pair dl dn) maxName [ref dl;ref dn] small.
Proof.
 intros s C [L D] args A p loc ret Q v t E.
 destruct (low_eval _ _ L) as (a&X&w&->&W).
 destruct (low_eval _ _ D) as (b&Y&z&->&Z).
 cbn [OPT_MMAP] in A. rewrite X,Y in A. injection A as V;subst args.
 unfold lookup_code in Q;rewrite max_bind in Q;cbn [binding guestFn_max] in Q.
 destruct (_ && _)%bool in Q;[|discriminate Q]. injection Q as G J R;subst p loc ret.
 eapply max_result;[| |exact E].
 - exists w;split;[reflexivity|exact W].
 - exists z;split;[reflexivity|exact Z].
Qed.
Definition prelude p :=
 DecCall dl One logName [ref (strlit "limit")] (DecCall dn One logName [ref lim]
 (DecCall target One maxName [ref dl;ref dn] p)).
Lemma price_prelude p b : under (pair dn target) p b -> bound (prelude p) (131+b).
Proof.
 intro H. unfold prelude. apply start. replace (131+b) with (1+64+(66+b)) by lia.
 eapply (call_under _ (low dl) _ _ _ _ _ 64 (66+b) small);[exact cost_log|apply log_confirms| |].
 - intros;apply written;assumption.
 - replace (66+b) with (1+64+(1+b)) by lia. eapply (call_under _ (pair dl dn) _ _ _ _ _ 64 (1+b) small);[exact cost_log|apply log_confirms| |].
   + intros;split;[apply kept;[discriminate|assumption]|apply written;assumption].
   + eapply (call_under _ _ _ _ _ _ _ 0 b small);[exact priced_max|apply max_confirms| |exact H].
     intros r t v [_ A] B. split;[apply kept;[discriminate|assumption]|apply written;assumption].
Qed.
Definition finish_guard := Cmp Less (ref d) (ref target).
Lemma final_step p : motion unitUp d p=Some true -> motion unitUp target p=Some false ->
 forall s r t,pair d target s -> enabled finish_guard s ->
 evaluate (p,dec_clock s)=(r,t) -> stays r ->
 pair d target t /\ 63-number d t < 63-number d s.
Proof.
 intros X Y s r t [(a&A&L) (b&B&K)] G E R.
 destruct (ReachGuard.test true (ref d) (ref target) _ G) as (u&v&Q&U&M).
 change (eval s (ref d) = Some (ValWord a)) in A.
 change (eval s (ref target) = Some (ValWord b)) in B.
 rewrite A in Q;rewrite B in U. injection Q as Q;injection U as U;subst u v.
 unfold ReachGuard.index in M. rewrite (proj2 (N.leb_gt 9223372036854775808 (w2n a)) ltac:(lia)), (proj2 (N.leb_gt 9223372036854775808 (w2n b)) ltac:(lia)) in M.
 assert (Z:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
 pose proof (proj2 (MotionProof.sound _ _ _ _ X a (dec_clock s) _ _ A E Z)) as T.
 pose proof (proj2 (MotionProof.sound _ _ _ _ Y b (dec_clock s) _ _ B E Z)) as V.
 assert (N:w2n (word_add a (n2w 1))=w2n a+1).
 { rewrite after_add;change (w2n (n2w 1:word 64)) with 1;unfold last;lia. }
 change (has d a s) in A. change (has d (word_add a (n2w 1)) t) in T.
 split.
 - split;[exists (word_add a (n2w 1));split;[exact T|lia]|exists b;split;[exact V|exact K]].
 - unfold number,has in *. rewrite T,A. cbn [ValWord]. lia.
Qed.
Lemma finish_cost p b : motion unitUp d p=Some true -> motion unitUp target p=Some false ->
 bound p b -> under (pair d target) (While finish_guard p) (63*(1+b)).
Proof.
 intros X Y B. apply (rank_under _ _ _ (fun s=>63-number d s));[intros;lia| |exact (final_step p X Y)|assumption].
 intros s [(a&A&L) (c&C&K)] G.
 destruct (ReachGuard.test true (ref d) (ref target) _ G) as (u&v&Q&U&M).
 change (has d u s) in Q;change (has target v s) in U.
 unfold has in *. rewrite A in Q;rewrite C in U. injection Q as Q;injection U as U;subst u v.
 unfold ReachGuard.index in M.
 rewrite (proj2 (N.leb_gt 9223372036854775808 (w2n a)) ltac:(lia)),
 (proj2 (N.leb_gt 9223372036854775808 (w2n c)) ltac:(lia)) in M.
 unfold number. rewrite A. cbn [ValWord]. lia.
Qed.
