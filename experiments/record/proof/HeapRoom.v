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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Implicit Types (w z:word 64).
Definition hp := strlit "heap_ptr".
Definition high := 2952790016.
Definition blocks := high/400+1.
Definition space w := if w2n w<=?high then (high-w2n w)/400 else blocks.
Definition room s := match FLOOKUP (globals s) hp with
 | Some (Val (Word w))=>space w | _=>blocks end.
Definition used z := if 400<=?w2n z then 1 else 0.
Lemma cap s : room s<=blocks.
Proof.
 unfold room;destruct (FLOOKUP _ _) as [[[w]| | ]|];try lia.
 unfold space,blocks;destruct (_<=?_);lia.
Qed.
Lemma known s w : here s hp w -> room s=space w.
Proof. intros H;unfold room;rewrite H;reflexivity. Qed.
Definition rounded w z := align 3 (word_add w (word_add z (W 7))).
Lemma bounds w z : w2n w<=high -> w2n z<=w2n (word_sub (W high) w) ->
 w2n w+w2n z<=w2n (rounded w z).
Proof.
 intros A B. rewrite word_sub_w2n in B.
 - rewrite natural in B by (unfold high;lia).
   unfold rounded;rewrite w2n_align,!after_add.
   + change (w2n (W 7)) with 7. change (2^3) with 8;lia.
   + change (w2n (W 7)) with 7. unfold high,last in *;lia.
   + rewrite after_add by (change (w2n (W 7)) with 7;unfold high,last in *;lia).
     change (w2n (W 7)) with 7;unfold high,last in *;lia.
 - rewrite word_ls_w2n,natural by (unfold high;lia);apply N.leb_le;assumption.
Qed.
Lemma paid w z : w2n z<=w2n (word_sub (W high) w) -> w2n (rounded w z)<=high ->
 space (rounded w z)+used z<=space w.
Proof.
 intros A B. unfold space,used;rewrite (proj2 (N.leb_le _ _) B).
 destruct (w2n w<=?high) eqn:G.
 - apply N.leb_le in G. pose proof (bounds _ _ G A).
   destruct (400<=?w2n z) eqn:D;[apply N.leb_le in D|];lia.
 - unfold blocks;destruct (400<=?w2n z);lia.
Qed.
Definition fits := Cmp Lower (Op Sub [lit high;ref ptr]) (ref lim).
Definition formula := Op And [Op Add [ref ptr;ref lim;lit 7];Op Sub [lit 0;lit 8]].
Lemma expression s w z : has ptr w s -> has lim z s ->
 gives s formula (rounded w z).
Proof.
 intros P N;unfold gives;cbn [formula eval OPT_MMAP lit ref];unfold has in *;rewrite P,N.
 change (Some (V (word_and (word_add w (word_add z (word_add (W 7) (W 0))))
   (word_and (word_sub (W 0) (W 8)) (word_1comp (W 0))))) = Some (V (rounded w z))).
 change (word_1comp (W 0)) with (@word_T 64). unfold rounded.
 rewrite (proj1 (proj2 (WORD_AND_CLAUSES _))),align_bitwise_and.
 unfold W. rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition charged s z (a:v 64) t := room t+used z<=room s.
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
 - unfold charged. rewrite (known _ _ P).
   change (room (set_global hp (V (rounded w z)) k)+used z<=space w).
   rewrite (known _ _ (here_set _ _ _));apply paid;assumption.
Qed.
Eval vm_compute in blocks.
Lemma parameters s v t : evaluate (routine guestFn_alloc,s)=(Some (panSem.Return v),t) ->
 exists w z,here s hp w /\ has lim z s.
Proof.
 intros E;cbn [routine guestFn_alloc body] in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 change (eval s (Var Global (strlit "heap_ptr"))) with (FLOOKUP (globals s) hp) in E.
 destruct (FLOOKUP (globals s) hp) as [a|] eqn:A;[|discriminate E].
 destruct (bool_decide _) in E;[|discriminate E].
 destruct (evaluate (Seq _ _,_)) as [r u] eqn:F;injection E as R T;subst r t.
 rewrite evaluate_unfold in F;cbn [evaluate_body] in F;rewrite fix_clock_evaluate in F.
 rewrite evaluate_unfold in F;cbn [evaluate_body] in F.
 destruct (eval _ (Cmp _ _ _)) as [[[d]| | ]|] eqn:G;try discriminate F.
 cbn [eval OPT_MMAP locals set_locals] in G;rewrite !FLOOKUP_UPDATE in G.
 repeat match type of G with context[decide ?z] => destruct (decide z);try discriminate;try contradiction end.
 unfold lim. destruct a as [[w]| | ];try discriminate G;
 destruct (FLOOKUP (locals s) (strlit "n")) as [[[z]| | ]|] eqn:Y;try discriminate G.
 exists w,z;split;[exact A|exact Y].
Qed.
Definition name := strlit "alloc".
Lemma returned (args:list (v 64)) p loc ret s t v : lookup_code installed name args=Some (p,(loc,ret)) ->
 proper s -> evaluate (p,s)=(Some (panSem.Return v),t) -> room t<=room s.
Proof.
 intros L C E. unfold lookup_code,name in L;rewrite code_alloc in L.
 cbn [binding guestFn_alloc] in L;destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U R;subst p. destruct (parameters _ _ _ E) as [w [z [H N]]].
 pose proof (proj2 (alloc _ _ _ C H N _ _ E)) as T. change (room t+used z<=room s) in T;lia.
Qed.
Lemma pays s (args:list (v 64)) p loc ret v t : proper s -> OPT_MMAP (eval s) [lit 400]=Some args ->
 lookup_code (code s) name args=Some (p,(loc,ret)) ->
 evaluate (p,set_locals loc (dec_clock s))=(Some (panSem.Return v),t) ->
 room t<room s.
Proof.
 intros C A L E;cbn [OPT_MMAP lit eval] in A;injection A as A;subst args.
 rewrite (proj1 C) in L;unfold lookup_code,name in L;rewrite code_alloc in L.
 cbn [binding guestFn_alloc] in L;destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U R;subst. destruct (parameters _ _ _ E) as [w [z [H N]]].
 match type of E with evaluate (_,?s0)=_ =>
   pose proof (proj2 (alloc s0 w (W 400) C H eq_refl _ _ E)) as T end.
 change (room t+1<=room s) in T;lia.
Qed.
