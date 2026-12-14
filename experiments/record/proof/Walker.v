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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData ScratchArena Cyclic SavedLists RecordIO.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base adr:word 64).
Definition pos := strlit "pos".
Definition stop := strlit "end".
Definition top := strlit "top".
Definition go := strlit "go".
Definition cond := Cmp NotEqual (ref go) (lit 0).
Definition watch base i d := 1+2*potential base i+d.
Definition frame base n i e adr d s :=
 proper s /\ i<=e /\ stack s base n adr e d /\
 has go (W 1) s /\ has pos (plus base i) s /\ has stop (plus base e) s /\ has top adr s.
Definition valid base n m s :=
 (m=0 /\ has go (W 0) s) \/
 exists i e adr d,frame base n i e adr d s /\ m=watch base i d.
Definition advance base n m := Iteration.credit (valid base n) m.
Lemma move base n i e adr d s m : frame base n i e adr d s -> watch base i d<m ->
 advance base n m s.
Proof. intros H L;exists (watch base i d);split;[exact L|right;exists i,e,adr,d;auto]. Qed.
Lemma restored base n m x s t : x<>go -> x<>pos -> x<>stop -> x<>top ->
 advance base n m t -> advance base n m (restore x s t).
Proof.
 intros A B C D (l&L&[(Z&G)|(i&e&a&d&(P&K&S&G&I&F&T)&V)]).
 - exists l;split;[assumption|left;split;[exact Z|apply after_scope;assumption]].
 - exists l. split;[exact L|]. right;exists i,e,a,d. split;[|assumption].
   split;[exact P|]. split;[assumption|]. split;[exact S|].
   repeat split;apply after_scope;assumption.
Qed.
Lemma after_scope base n m x s t b p (R:Result) :
 x<>go -> x<>pos -> x<>stop -> x<>top ->
 cert t p b (advance base n m) R ->
 cert t p b (fun u=>advance base n m (restore x s u)) R.
Proof.
 intros A B C D H. eapply refine_result;[exact H| |auto].
 intros u;apply restored;assumption.
Qed.
Lemma on_tick base n i e adr d s : frame base n i e adr d s ->
 frame base n i e adr d (dec_clock s).
Proof. intros (P&K&S&G&I&F&T);split;[exact P|]. split;[exact K|]. split;[exact S|]. repeat split;assumption. Qed.
Definition pop :=
 If (Cmp Equal (ref top) (lit 0))
   (Assign Local go (lit 0)) (fetch3 top pos stop).
Lemma pop_done base n i s b (R:Result) : has top (W 0) s ->
 cert s pop b (advance base n (watch base i 0)) R.
Proof.
 intro H. eapply Contract.choose;[exact (WordData.compare s Equal (ref top) (lit 0) _ _ H (lit_ok s 0))| |discriminate].
 intros _. eapply (assign _ _ _ _ (V (W 0)));[reflexivity|].
 exists 0;split;[unfold watch;lia|left;split;[reflexivity|apply local]].
Qed.
Lemma pop_ok base n i adr d s b (R:Result) : frame base n i i adr d s ->
 cert s pop b (advance base n (watch base i d)) R.
Proof.
 intros (P&K&S&G&I&F&T). unfold stack in S.
 inversion S as [e L|a e prev f j A B C X Y Z D H];subst.
 - apply pop_done;exact T.
 - eapply Contract.choose;[exact (WordData.compare s Equal (ref top) (lit 0) _ _ T (lit_ok s 0))| |].
   + cbn [word_cmp];unfold bool_decide;destruct (decide _);contradiction || discriminate.
   + intros _. apply (restore3 s top pos stop adr _ _ _ _ _ _ ltac:(discriminate) ltac:(discriminate) T X Y Z).
     apply (move base n i f prev j);[|unfold watch;lia].
     split;[exact P|]. split;[exact D|]. split;[exact H|].
     unfold place3. repeat split;
     repeat first [apply local|apply fresh_scope;[discriminate|]|exact G].
Qed.
Definition running base n s := exists i e adr d,frame base n i e adr d s.
Theorem active base n m s : valid base n m s -> enabled cond s ->
 exists i e adr d,frame base n i e adr d s /\ m=watch base i d.
Proof.
 intros [(Z&G)|H] E;[|exact H]. destruct E as (w&A&T&_).
 unfold has in G;cbn [cond eval ref lit] in A. rewrite G in A.
 injection A as V;subst;discriminate T.
Qed.
