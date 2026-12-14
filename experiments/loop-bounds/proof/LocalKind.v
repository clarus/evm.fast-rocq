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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import Completion WordData FrameFields.
Implicit Types (key other:varname) (e expr arg:exp 64) (i j k len:N) (f:funname).

Definition held key sh s :=exists v,CellVars.data s key v /\ shape_of v=sh.
Definition keeps key sh p :=forall s r t, proper s->held key sh s->run p s r t->Motion.returns r->held key sh t.
Lemma set key sh s t v:held key sh s->is_valid_value s Local key v=true->
 locals t=locals (set_var key v s)->held key sh t.
Proof.
 intros (z&A&B) X Y. unfold is_valid_value,lookup_kvar in X.
 unfold CellVars.data in A;rewrite A in X. apply bool_decide_spec in X.
 exists v;split;[unfold CellVars.data;rewrite Y;apply CellVars.put|congruence].
Qed.
Definition fresh key other :=if decide (key=other) then false else true.
Lemma new key sh other s u v :fresh key other=true->held key sh s->held key sh (Meter.later s other v u).
Proof.
 unfold fresh;destruct (decide _);[discriminate|].
 intros _ (x&A&B). exists x. split;[apply CellVars.other;[assumption|exact A]|exact B].
Qed.
Lemma leave key sh other s t :fresh key other=true->held key sh t->held key sh (restore other s t).
Proof.
 unfold fresh;destruct (decide _);[discriminate|].
 intros _ (x&A&B). exists x. split;[apply CellVars.save;[assumption|exact A]|exact B].
Qed.
Lemma loop key sh e p:keeps key sh p->keeps key sh (While e p).
Proof.
 intros M s. remember (clock s) as n eqn:B;revert s B.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s B r t C A [E H] K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:V0;try reject E.
 destruct (negb _) eqn:T;[|injection E as <- <-;exact A].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 pose proof (evaluate_clock _ _ _ _ G) as Y. cbn [dec_clock set_clock clock] in Y. apply N.eqb_neq in Z.
 assert (R:Motion.returns z) by (destruct z as [[]|];try exact Logic.I;injection E as I D;subst;contradiction).
 assert (L:run p (dec_clock s) z u) by (split;[exact G|destruct z as [[]|];try contradiction;split;discriminate]).
 pose proof (M (dec_clock s) _ u C A L R) as J.
 destruct z as [[]|];try contradiction;try solve [injection E as I D;subst;exact J];
 exact (IH (clock u) ltac:(lia) u eq_refl r t (outcome_ok _ (dec_clock s) _ u C L) J (conj E H) K).
Qed.

Fixpoint checked key p :=
 match p with
 | Skip|panLang.Return _|Assign Local _ _|Store _ _=>true
 | Seq l r|If _ l r=>(checked key l && checked key r)%bool
 | Dec x _ _ q|DecCall x _ _ _ q=>(fresh key x && checked key q)%bool
 | While _ q=>checked key q
 | _=>false end.
Theorem verified key sh :forall p,checked key p=true->keeps key sh p.
Proof.
 fix IH 1. intros p A.
 destruct p as [|x s0 e p|kind x e| | | | |p q|e p q|e q| | | |x s0 f xs q| | | | | | |];
 cbn [checked] in A;try discriminate A;try apply Bool.andb_true_iff in A as [B D].
 - intros s r t P H E R;destruct (LoopCases.skip _ _ _ E) as [_ ->];exact H.
 - intros s r t P H E R. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&G&->).
   exact (leave _ _ _ s _ B (IH p D (set_var x v s) _ _ P (new _ _ _ s s v B H) G R)).
 - destruct kind;[|discriminate A]. clear IH. intros s r t P H [E Y] R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s e) as [v|];[|reject E]. destruct (is_valid_value _ _ _ _) eqn:X;[|reject E].
   injection E as <- <-. destruct (decide (key=x)) as [->|N].
   + exact (set _ _ s _ v H X eq_refl).
   + apply (new _ _ _ s s v);[unfold fresh;destruct (decide _);congruence|exact H].
 - clear IH. intros s r t P H [E Y] R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   repeat match type of E with context[match ?o with _=>_ end]=>destruct o;try discriminate E end.
   all:try solve [injection E as U V;subst;exact H|reject E].
 - intros s r t P H E R. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&J)].
   + exact (IH p B s r t P H Y R).
   + exact (IH q D _ _ _ (outcome_ok _ _ _ _ P G) (IH p B s _ _ P H G Logic.I) J R).
 - intros s r t P H E R. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&G).
   destruct (negb _);[exact (IH p B _ _ _ P H G R)|exact (IH q D _ _ _ P H G R)].
 - exact (loop _ _ _ _ (IH q A)).
 - intros s r t P H E R. destruct (binding_run _ _ _ _ _ _ _ _ P E)
   as (u&z&(vs&_&F)&[(v&h&->&_&K&->)|(S&->&_)]).
   + exact (leave _ _ _ s _ B (IH q D (Meter.later s x v u) _ _ (from_end _ _ _ _ _ P F)
      (new _ _ _ s u v B H) K R)).
   + destruct z as [[]|];contradiction.
 - intros s r t P H E R. destruct (Unpack.leave _ _ _ _ E) as (v&_&->&_);contradiction.
Qed.
