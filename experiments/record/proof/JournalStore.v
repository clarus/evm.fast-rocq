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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Reverse ScratchArena HeapFlow HeapTest Protected.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition journal := strlit "journal".
Definition count := strlit "journal_n".
Definition rec := strlit "r".
Definition functions := [
 strlit "memcpy";strlit "memeq";strlit "htab_first_diff";strlit "htab_find_leaf";
 strlit "alloc";strlit "htab_del";strlit "htab_grow";strlit "htab_new_node";
 strlit "htab_new_leaf";strlit "htab_new_internal";strlit "htab_set"].
Definition pool := Protected.extend Protected.start functions.
Theorem intact : Protected.valid journal pool /\ Protected.valid count pool.
Proof.
 split;apply Protected.checked;[apply Protected.initial|vm_cast_no_check (eq_refl true)|
                                 apply Protected.initial|vm_cast_no_check (eq_refl true)].
Qed.
Definition base := Var Global journal : exp 64.
Definition current := Var Global count : exp 64.
Definition pred := Op Sub [current;lit 1].
Definition address x := Op Add [base;Panop Mul [x;lit 32]].
Definition pop p := Seq (Assign Global count pred) p.
Lemma opened p s r t : evaluate (pop p,s)=(r,t) -> stays r ->
 exists w,here s count w /\ evaluate (p,set_global count (V (word_sub w (W 1))) s)=(r,t).
Proof.
 intros E R. unfold pop in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP (globals s) count) as [[[w]| | ]|] eqn:H.
 { pose proof (WordData.sub _ current _ w _ H (lit_ok s 1)) as L.
   unfold gives in L;fold pred in L;rewrite L in E. destruct (is_valid_value _ _ _ _);[exists w;split;[exact H|exact E]|injection E as U V;subst;contradiction]. }
 all: cbn [pred current eval OPT_MMAP lit] in E;rewrite H in E;injection E as U V;subst;contradiction.
Qed.
Lemma known s z : Protected.cell journal (set_global count z s)=Protected.cell journal s.
Proof. unfold Protected.cell;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE. destruct (decide _);[discriminate|reflexivity]. Qed.
Lemma read p : touch (Dec rec One (address current) (Dec (strlit "t") One (panLang.Load One (ref rec)) p)) (address current).
Proof.
 intros s C r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s _) as [a|] eqn:A;[|reject E]. destruct (bool_decide _);[|reject E].
 destruct (evaluate (Dec _ _ _ _,_)) as [z u] eqn:F;injection E as U V;subst r t.
 destruct (declare_read _ _ _ _ _ (word_read (ref rec)) (set_var rec a s) C _ _ F R) as (w&H&L).
 change (FLOOKUP (locals (set_var rec a s)) rec=Some (ValWord w)) in H.
 cbn [set_var set_locals locals] in H;rewrite FLOOKUP_UPDATE in H.
 destruct (decide _) in H;[|congruence]. exists w;split;[rewrite A;exact H|exact L].
Qed.
Lemma moves p : Protected.flow count p -> Protected.flow journal p ->
 touch p (address current) ->
 forall s r t,proper s->evaluate (pop p,s)=(r,t)->stays r->
 exists a,gives s (address pred) a /\ mapped a /\ gives t (address pred) (word_sub a (W 32)).
Proof.
 intros H N T s r t C E R. destruct (opened _ _ _ _ E R) as (w&Y&J).
 set (u:=set_global count (V (word_sub w (W 1))) s) in *.
 destruct (T u C _ _ J R) as (a&A&M).
 apply sum_eval in A as (v&x&L&Z&->). apply mul_eval in Z as (b&B&->).
 assert (K:gives u current (word_sub w (W 1))) by exact (here_set _ _ _).
 unfold gives in K. rewrite K in B;injection B as B;subst b.
 assert (X:viable r) by (destruct r as [[]|];try contradiction;exact I).
 pose proof (WordData.sub _ current _ w _ Y (lit_ok s 1)) as L0.
 change (Protected.cell journal u=Some (V v)) in L.
 assert (P:gives s base v) by (unfold u in L;rewrite known in L;exact L).
 assert (Q:gives t base v) by (change (Protected.cell journal t=Some (V v));rewrite (N u _ _ C J X);exact L).
 assert (U:gives t current (word_sub w (W 1))) by
   (change (Protected.cell count t=Some (V (word_sub w (W 1))));rewrite (H u _ _ C J X);exact K).
 exists (word_add v (word_mul (word_sub w (W 1)) (W 32)));split;[|split;[exact M|]].
 - apply WordData.add;[exact P|apply mul_eval;eexists;split;[exact L0|reflexivity]].
 - apply sum_eval. eexists _,_. split;[exact Q|]. split.
   + apply mul_eval;eexists;split;[apply WordData.sub;[exact U|apply lit_ok]|reflexivity].
   + unfold W. rewrite !WORD_RIGHT_SUB_DISTRIB,!word_mul_n2w. unfold word_sub;rewrite !WORD_ADD_ASSOC;reflexivity.
Qed.
