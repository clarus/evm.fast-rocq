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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Carried AtZero DigitFlow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition opName := strlit "op".
Definition pc := strlit "pc".
Definition adv := strlit "adv".
Definition src := strlit "code".
Definition cursor := Op Add [ref src;ref pc].
Definition good s := exists w,has adv w s /\ 1<=w2n w<=33.
Definition safe p := forall s t,good s->evaluate (p,s)=(None,t)->good t.
Lemma stable p : motion unitUp adv p=Some false -> safe p.
Proof.
 intros M s t [w [X L]] E. exists w;split;[exact (shrinks _ _ M _ _ _ X E)|exact L].
Qed.
Lemma compose p q : safe p -> safe q -> safe (Seq p q).
Proof.
 intros A B s t H E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 exact (B _ _ (A _ _ H F) G).
Qed.
Lemma choices e p q : (forall s t w,good s -> gives s e w -> w<>W 0 ->
 evaluate (p,s)=(None,t) -> good t) -> safe q -> safe (If e p q).
Proof.
 intros A B s t H E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:K;try discriminate E.
 unfold bool_decide in E. destruct (decide _) as [X|X] in E;
 [exact (B _ _ H E)|exact (A _ _ _ H K X E)].
Qed.
Lemma both e p q : safe p -> safe q -> safe (If e p q).
Proof. intros A B. apply choices;[intros; eapply A;eassumption|assumption]. Qed.
Lemma dec x sh e p : x<>adv -> safe p -> safe (Dec x sh e p).
Proof.
 intros X A s t [w [H U]] E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [a|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F;injection E as R T;subst t r.
 destruct (A (set_var x a s) u (ex_intro _ w (conj (fresh_scope _ _ _ _ _ X H) U)) F) as (v&Y&J).
 exists v;split;[|assumption]. change (has adv v (restore x s u)). unfold has. rewrite (restored adv x s u (not_eq_sym X));exact Y.
Qed.
Lemma write s t e w : gives s e w -> 1<=w2n w<=33 ->
 evaluate (Assign Local adv e,s)=(None,t) -> good t.
Proof. intros X L E. pose proof (DigitFlow.assigned _ _ _ _ _ X E) as H. subst t. exists w;split;[apply WordData.local|assumption]. Qed.
Lemma literal n : 1<=n<=33 -> safe (Assign Local adv (lit n)).
Proof. intros H s t _ E. eapply (write s t (lit n));[apply lit_ok|rewrite natural by lia;exact H|exact E]. Qed.
Definition truth x := Cmp NotEqual (lit 0) x.
Definition check := Op And [truth (Cmp NotLower (ref opName) (lit 96));truth (Cmp NotLower (lit 127) (ref opName))].
Lemma test_pair s e f a b : Contract.test s e a -> Contract.test s f b ->
 Contract.test s (Op And [truth e;truth f]) (a && b).
Proof.
 unfold Contract.test,truth. intros A B. cbn [eval OPT_MMAP lit]. rewrite A,B.
 destruct a,b;reflexivity.
Qed.
Lemma range s w : gives s check w -> w<>W 0 ->
 exists v,has opName v s /\ 96<=w2n v<=127.
Proof.
 intros F H. pose proof F as F0. unfold gives,check,truth in F.
 cbn [eval OPT_MMAP ref lit] in F.
 destruct (FLOOKUP (locals s) opName) as [[[v]| | ]|] eqn:A;try discriminate F.
 exists v;split;[exact A|].
 change (has opName v s) in A.
 pose proof (as_n _ _ _ (WordData.var _ _ _ A)) as Y.
 pose proof (test_pair _ _ _ _ _
   (atleast _ _ _ _ _ Y (lit_ok s 96) (word_span v) ltac:(lia))
   (atleast _ _ _ _ _ (lit_ok s 127) Y ltac:(lia) (word_span v))) as K.
 unfold Contract.test in K. unfold gives,check in F0. rewrite K in F0.
 destruct ((96<=?w2n v) && (w2n v<=?127))%bool eqn:B.
 - apply Bool.andb_true_iff in B as [L U];apply N.leb_le in L,U;auto.
 - injection F0 as X;subst w;exfalso;apply H;reflexivity.
Qed.
Definition expression := Op Add [Op Sub [ref opName;lit 96];lit 2].
Lemma branch p : safe p -> safe (If check (Assign Local adv expression) p).
Proof.
 intro A. apply choices;[|exact A]. intros s t w _ F H E.
 destruct (range _ _ F H) as (v&X&L).
 eapply (write s t expression);[apply WordData.add_n;[apply WordData.sub_n;[apply as_n;exact X|apply lit_ok|lia|lia]|apply lit_ok]| |exact E].
 rewrite natural by lia;lia.
Qed.
Ltac solve_branch :=
 first [apply stable;reflexivity|apply branch;solve_branch|apply literal;lia|
        apply compose;[solve_branch|solve_branch]|apply both;[solve_branch|solve_branch]|
        apply dec;[discriminate|solve_branch]].
