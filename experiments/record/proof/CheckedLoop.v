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
From Candidate.Round Require Import Mapped Progress WordData Contract Invoke Carried JumpStep Meter Ledger Syntax.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition extra (base:Scheme) (guard:exp 64) body n (R:VM->N)
 (proof:rank guard body R n) : Scheme.
Proof.
 refine (scheme (fun e p b=>if programs (While guard body) (While e p)
    then Some n else turns base e p b) _).
 intros e p b m H. destruct (programs _ _) as [X|X].
 - injection X as E P;subst e p;injection H as Z;subst m. exists R;exact proof.
 - exact (evidence base _ _ _ _ H).
Defined.
Definition found := strlit "found".
Definition test := Op And [truth (Cmp Less (ref ix) (lit 16)); truth (Cmp Equal (ref found) (lit 0))].
Definition scan := Seq (Assign Local (strlit "child")
    (panLang.Load One (Op Add [ref (strlit "nd");lit 32;Panop Mul [ref ix;lit 8]])))
    (Seq (Assign Local ix (Op Add [ref ix;lit 1]))
    (written found (strlit "_node_needs_rlp") [ref (strlit "child")])).
Lemma live s : enabled test s -> exists w,has ix w s /\ ReachGuard.index true w<9223372036854775824.
Proof.
 intros (v&A&B&_). pose proof A as A0. cbn [test truth eval OPT_MMAP ref lit ValWord] in A.
 destruct (FLOOKUP (locals s) ix) as [[[w]| | ]|] eqn:X;try discriminate A.
 destruct (FLOOKUP (locals s) found) as [[[z]| | ]|] eqn:Y;
  try (destruct (word_cmp _ _ _) in A;discriminate A).
 pose proof (test_pair _ _ _ _ _ (WordData.compare s Less (ref ix) (lit 16) w _ X (lit_ok s 16))
    (WordData.compare s Equal (ref found) (lit 0) z _ Y (lit_ok s 0))) as G.
 unfold test in A0. unfold Contract.test in G. rewrite G in A0.
 destruct (word_cmp Less w (W 16) && word_cmp Equal z (W 0))%bool eqn:J;[|injection A0 as R;subst;discriminate B].
 apply Bool.andb_true_iff in J as [J K].
 exists w;split;[exact X|exact (lt_index true _ _ J)].
Qed.
Definition left s:=9223372036854775824-Credits.value true ix s.
Lemma checked : rank test scan left 9223372036854775824.
Proof.
 split;[intros;unfold left;lia|]. intros s P G. destruct (live _ G) as [w [X H]].
 unfold left;rewrite (value_has true _ _ _ X);split;[lia|].
 intros r t E R.
 assert (M:motion unitUp ix scan=Some true) by reflexivity.
 destruct (MotionProof.sound _ _ _ _ M w (dec_clock s) r t X E
   ltac:(destruct r as [[]|];try contradiction;exact I)) as [-> T].
 cbn [change_word unitUp] in T.
 rewrite (value_has true _ _ _ T),ReachGuard.advance by (unfold last;lia);lia.
Qed.
Definition branches := extra all_counters _ _ _ _ checked.
Eval vm_compute in (turns branches test scan 0).
