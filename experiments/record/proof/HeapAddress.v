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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Implicit Types (w z:word 64).
Definition charged s z (a:v 64) t := exists w,here s hp w /\ a=V w /\ room t=space (rounded w z) /\ w2n (rounded w z)<=high /\ w2n z<=w2n (word_sub (W high) w).
Lemma alloc s w z : proper s -> here s hp w -> has lim z s ->
 cert s (routine guestFn_alloc) 2 never (charged s z).
Proof.
 intros C P N. cbn [routine guestFn_alloc body].
 eapply let_in;[exact P|].
 set (m:=set_var ptr (V w) s).
 assert (A:has ptr w m) by apply WordData.local.
 assert (B:has lim z m) by (apply fresh_scope;[discriminate|assumption]).
 pose proof (WordData.compare m Lower _ _ _ _ (WordData.sub _ _ _ _ _ (lit_ok m high) (WordData.var _ _ _ A)) (WordData.var _ _ _ B)) as D.
 cbn [word_cmp] in D;rewrite word_lo_w2n in D.
 eapply Guards.guard;[exact D|intros;apply trapped;[exact C|lia]|].
 intros J;apply N.ltb_ge in J.
 eapply let_in;[exact (expression _ _ _ A B)|].
 set (k:=set_var valueName (V (rounded w z)) m).
 assert (Y:has valueName (rounded w z) k) by apply WordData.local.
 pose proof (WordData.compare k Lower _ _ _ _ (lit_ok k high) (WordData.var _ _ _ Y)) as G.
 cbn [word_cmp] in G;rewrite word_lo_w2n,natural in G by (unfold high;lia).
 eapply Guards.guard;[exact G|intros;apply trapped;[exact C|lia]|].
 intros T;apply N.ltb_ge in T.
 eapply (write_global _ _ _ (V (rounded w z)));[exact Y|].
 eapply (Contract.done _ _ (V w)).
 - exact (fresh_scope ptr valueName w m (V (rounded w z)) ltac:(discriminate) A).
 - exists w. split;[exact P|]. split;[reflexivity|].
   split;[exact (known _ _ (here_set k hp (rounded w z)))|auto].
Qed.
Lemma pays s (args:list (v 64)) p loc ret v t : proper s -> OPT_MMAP (eval s) [lit 400]=Some args ->
 lookup_code (code s) HeapRoom.name args=Some (p,(loc,ret)) ->
 evaluate (p,set_locals loc (dec_clock s))=(Some (panSem.Return v),t) ->
 exists w, v=V w /\ here s hp w /\ room t+1<=room s /\
   (mapped w -> room t < 629145).
Proof.
 intros C A L E;cbn [OPT_MMAP lit eval] in A;injection A as A;subst args.
 rewrite (proj1 C) in L;unfold lookup_code,HeapRoom.name in L;rewrite code_alloc in L.
 cbn [binding guestFn_alloc] in L;destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U R;subst. destruct (parameters _ _ _ E) as [w [z [H N]]].
 match type of E with evaluate (_,?s0)=_ =>
   pose proof (proj2 (alloc s0 w (W 400) C H eq_refl _ _ E)) as T end.
 destruct T as [a [P [V0 [R [U J]]]]].
 exists a. split;[exact V0|]. split;[exact P|].
 change (room t=space (rounded a (W 400))) in R.
 rewrite R,(known s a P). pose proof (paid _ _ J U) as Y.
 change (space (rounded a (W 400))+1<=space a) in Y. split;[assumption|].
 intros M. unfold space;rewrite (proj2 (N.leb_le _ _) U).
 unfold mapped,lo,hi in M. unfold high,rounded.
 rewrite w2n_align,after_add.
 - change (w2n (word_add (W 400) (W 7))) with 407. change (2^3) with 8;lia.
 - change (w2n (word_add (W 400) (W 7))) with 407. unfold last;lia.
Qed.
