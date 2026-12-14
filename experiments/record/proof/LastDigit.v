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
From Candidate.Round Require Import Mapped WordData Under HeaderRange Contract Invoke Iteration Cyclic Affine Access DivideCode DigitLength DigitStore.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition ptr := strlit "p".
Definition where_n := Op Add [ref ptr;Panop Mul [Op Sub [ref lim;lit 1];lit 8]].
Definition live := Cmp NotEqual (panLang.Load One where_n) (lit 0).
Definition run s a i t := still s t /\ i<=8 /\ has ptr a t /\ has lim (W i) t /\
 (forall j,i<=j<8 -> at_pos s a j (W 0)).
Definition answer s a v t := still s t /\ exists i,v=V (W i) /\ i<=8 /\
 ((i=0 /\ forall j,j<8 -> at_pos s a j (W 0)) \/
 (0<i /\ exists w,at_pos s a (i-1) w /\ w<>W 0)).
Lemma mul s x i k : gives s x (W i) -> gives s (Panop Mul [x;lit k]) (W (i*k)).
Proof.
 intros A. apply mul_eval. exists (W i);split;[exact A|unfold W;rewrite word_mul_n2w;reflexivity].
Qed.
Lemma index s a i : has ptr a s -> has lim (W i) s -> 0<i<=8 ->
 gives s where_n (plus a ((i-1)*8)).
Proof.
 intros H K L;apply WordData.add;[exact H|apply mul,sub_n;[exact K|reflexivity|lia|lia]].
Qed.
Lemma read s a i t v : run s a i t -> 0<i -> eval t live=Some (ValWord v) ->
 exists w,at_pos s a (i-1) w /\ (v=n2w 0 <-> w=W 0).
Proof.
 intros [[M B] [L [A [I _]]]] P E. pose proof (index _ _ _ A I ltac:(lia)) as X.
 unfold gives,V,ValWord in X. unfold live in E.
 change (eval t (Cmp NotEqual (panLang.Load One where_n) (lit 0))=Some (ValWord v)) in E.
 cbn [eval lit] in E. rewrite X,M in E. cbn [mem_load mem_load_f] in E.
 destruct (classical_dec _) as [D|];[|discriminate E].
 destruct (memory s (plus a ((i-1)*8))) as [w] eqn:C.
 exists w;split;[exact C|]. injection E as E.
 change ((if negb (bool_decide (w=n2w 0)) then n2w 1 else n2w 0)=v) in E.
 unfold bool_decide in E. destruct (decide _) as [Q|Q] in E;subst v;unfold W;split;intros;try reflexivity;try assumption;try contradiction;discriminate.
Qed.
Lemma step s a i t : run s a i t -> enabled down t ->
 0<i /\ cert (dec_clock t) (digit live) 0 (Iteration.credit (run s a) i) (answer s a).
Proof.
 intros H G. destruct H as (S&L&A&I&K).
 destruct (ReachGuard.test false _ _ _ G) as (v&z&V'&Z&P).
 change (has lim z t) in Z. unfold has in Z,I;rewrite I in Z;injection Z as X;subst z.
 change (w2n v<w2n (W i)) in P;rewrite natural in P by lia. split;[lia|].
 assert (T:run s a i (dec_clock t)) by (split;[exact S|split;[exact L|split;[exact A|split;[exact I|exact K]]]]).
 unfold digit. eapply (Contract.seq _ _ _ 0 0 (fun u=>u=dec_clock t /\ at_pos s a (i-1) (W 0))).
 - apply split_if.
   + intros w E N. destruct (read _ _ _ _ _ T ltac:(lia) E) as [y [C D]].
     eapply Contract.done;[exact (WordData.var (dec_clock t) _ _ I)|].
     split;[exact S|]. exists i;split;[reflexivity|split;[assumption|right;split;[lia|exists y;tauto]]].
   + intros E. destruct (read _ _ _ _ _ T ltac:(lia) E) as [y [C D]].
     apply Contract.skip;split;[reflexivity|rewrite <- (proj1 D eq_refl);assumption].
 - intros u [-> B]. eapply Invoke.assign with (a:=V (W (i-1)));[apply sub_n;[exact I|reflexivity|lia|lia]|].
   exists (i-1);split;[lia|]. split;[exact S|split;[lia|]].
   split;[apply fresh_scope;[discriminate|exact A]|split;[apply WordData.local|]].
   intros j J;destruct (N.eq_dec j (i-1)) as [->|];[assumption|apply K;lia].
Qed.
Lemma cost s a : has ptr a s -> has lim (W 8) s ->
 cert s (routine guestFn_digits_len) 8 (fun _=>True) (answer s a).
Proof.
 intros A B;cbn [routine guestFn_digits_len body].
 eapply (Contract.seq _ _ _ 8 0 (fun u=>still s u /\ forall j,j<8 -> at_pos s a j (W 0))).
 - eapply iterations with (b:=0) (n:=8) (J:=run s a).
   + intros i u (S&L&D&I&K) E.
     pose proof (lower u (lit 0) (ref lim) 0 i eq_refl I ltac:(lia) ltac:(lia)) as X.
     unfold Contract.test,ref,lit,lim in X;rewrite X in E. destruct (0<?i) eqn:O;[discriminate E|].
     apply N.ltb_ge in O. split;[exact S|intros;apply K;lia].
   + intros;apply step;assumption.
   + split;[apply still_id|split;[reflexivity|split;[exact A|split;[exact B|intros;lia]]]].
 - intros t [M X];eapply Contract.done;[apply lit_ok|].
   split;[exact M|]. exists 0;split;[reflexivity|split;[lia|left;auto]].
Qed.
Lemma aim s e f a : proper s -> gives s e a -> gives s f (W 8) ->
 target s DigitLength.name [e;f] 8 (answer s a).
Proof.
 intros C U H. apply target_ok;[exact C|].
 intros args p loc ret E L. cbn [OPT_MMAP] in E. unfold gives in U,H;rewrite U,H in E.
 injection E as E;subst args. unfold lookup_code,DigitLength.name in L;rewrite code_digits_len in L.
 cbn [binding guestFn_digits_len] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T Y;subst.
 eapply refine_result;[apply (cost _ a);reflexivity|auto|].
 intros r t [S F];split;[exact S|assumption].
Qed.
