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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard TableWrites TableTrace TableDebit DeleteEffect TrimStep.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import Stationary.
Implicit Types (key otherkey:varname) (ks:list varname).
Import TableGuard.
Import TableWrites.
Import TableTrace.
Import TableDebit.
Import DeleteEffect.
Import TrimStep.

Definition amount s := match FLOOKUP (locals s) table with
 | Some (Val (Word w))=>w2n (size s w)
 | _=>0 end.
Lemma known s a : has table a s->amount s=w2n (size s a).
Proof. intros H. unfold amount. rewrite H;reflexivity. Qed.
Lemma positive s : enabled guard s->exists a,has table a s /\ 0<w2n (size s a).
Proof.
 intros (w&W&T&K). unfold guard in W. set (fld:=panLang.Load One (offset table 24)) in W. cbn [eval] in W.
 destruct (eval s (ref (strlit "n"))) as [[[n]| | ]|] eqn:N0;try discriminate W.
 destruct (eval s fld) as [[[y]| | ]|] eqn:Y;try discriminate W.
 injection W as <-. cbn [word_cmp] in T. rewrite word_lo_w2n in T.
 destruct (w2n n <? w2n y) eqn:B;[|discriminate T]. apply N.ltb_lt in B.
 destruct (Access.load _ _ _ Y) as (u&A&_&V).
 unfold offset in A. apply sum_eval in A as (a&b&P&D&H). cbn [eval lit] in D. injection D as D. subst b u.
 exists a. split;[exact P|]. injection V as M. unfold size,count_at,plus,WordData.W. rewrite <-M. cbn [theWord]. lia.
Qed.
Lemma smaller w : 0<w2n w->w2n (lower w)<w2n w.
Proof.
 intros A. unfold lower. rewrite word_sub_w2n.
 - change (w2n (W 1)) with 1;lia.
 - rewrite word_ls_w2n;apply N.leb_le. change (1<=w2n w);lia.
Qed.
Lemma drops : TableGuard.separate ->Population.drops guard step amount.
Proof.
 intros M s L G. destruct (positive _ G) as (a&A&P).
 rewrite (known _ _ A). split;[exact P|]. intros r t E O.
 pose proof (Successor.next _ _ _ _ L (Seen.body _ _ _ G)) as Y.
 pose proof (ends _ _ _ _ Y E) as U.
 pose proof (NoContinue.forwarded step _ _ _ eq_refl U O) as ->.
 destruct (run_step M _ _ _ Y A U) as [V [D|D]].
 - exfalso. exact (no_echo _ _ _ _ L G E (whole (dec_clock s) t D V)).
 - rewrite (known _ _ (CellVars.read_set _ _ _ _ A V)), D. exact (smaller _ P).
Qed.
Theorem limit : TableGuard.separate ->times Allowances.truncate (2^64-1).
Proof.
 intros M. rewrite TrimStep.certified. intros s L fuel.
 eapply N.le_trans;[exact (decreasing _ _ _ (drops M) fuel _ L)|].
 unfold amount. destruct (FLOOKUP _ _) as [[[w]| | ]|];try lia. pose proof (word_span (size s w));lia.
Qed.
