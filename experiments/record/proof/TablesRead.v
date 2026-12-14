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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration QuietRead Buffers MoreCode AuditCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition item := strlit "htab_item".
Definition hasKey := strlit "htab_has".
Definition tName := strlit "t".
Definition ordinal := strlit "ordinal".
Definition field_at (a:exp 64) k := panLang.Load One (Op Add [a;lit k]).
Definition order_at a i := Op Add [field_at a 48;Panop Mul [ref i;lit 8]].
Definition ge := Cmp NotLower (ref ordinal) (field_at (ref tName) 24).
Lemma equal : pure equalName.
Proof.
 eapply QuietRead.bind;[exact equal_binding|]. cbn [routine guestFn_memeq body].
 QuietRead.inspect ltac:(fail).
Qed.
Lemma seek : pure (strlit "htab_find_leaf").
Proof.
 eapply QuietRead.bind;[exact code_htab_find_leaf|]. cbn [routine guestFn_htab_find_leaf body].
 QuietRead.inspect ltac:(fail).
Qed.
Lemma immutable : pure item.
Proof.
 eapply QuietRead.bind;[exact code_htab_item|]. cbn [routine guestFn_htab_item body].
 QuietRead.inspect ltac:(fail).
Qed.
Lemma query : pure hasKey.
Proof.
 eapply QuietRead.bind;[exact code_htab_has|]. cbn [routine guestFn_htab_has body].
 QuietRead.inspect ltac:(first [exact equal|exact seek]).
Qed.
Ltac clean_table := QuietRead.inspect ltac:(first [exact immutable|exact query|exact seek|exact equal]).
Lemma field_eq s t a b k :
 memaddrs t=memaddrs s -> structs t=structs s -> memory t=memory s ->
 eval s a=eval t b -> eval s (field_at a k)=eval t (field_at b k).
Proof.
 intros M U H K. cbn [field_at eval OPT_MMAP lit];rewrite K,M,H,U;reflexivity.
Qed.
Lemma same_order s t a b i j : memaddrs t=memaddrs s -> structs t=structs s -> memory t=memory s ->
 eval s a=eval t b -> has i (W j) s -> has ordinal (W j) t ->
 eval s (order_at a i)=eval t (order_at b ordinal).
Proof.
 intros M U H K I J. cbn [order_at eval OPT_MMAP].
 rewrite (field_eq _ _ _ _ _ M U H K), (WordData.var _ _ _ I),(WordData.var _ _ _ J).
 reflexivity.
Qed.
