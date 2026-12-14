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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Definition scratch := strlit "scratch_alloc".
Definition frame := strlit "frame_mem_alloc".
Definition base := [scratch;frame;trapName].
Lemma top : WorldFlow.safe preserves scratch.
Proof.
 intros vs p loc ret E s v t C F. unfold lookup_code,scratch in E.
 rewrite code_scratch_alloc in E. cbn [Witness.binding guestFn_scratch_alloc] in E.
 destruct (_ && _)%bool;[|discriminate E]. injection E as <- <- <-.
 exact (ArenaOrder.shrink _ _ _ C (conj F (finished _))).
Qed.
Lemma bottom : WorldFlow.safe preserves frame.
Proof.
 intros vs p loc ret E s v t C F. unfold lookup_code,frame in E.
 rewrite PoolStart.code_frame_mem_alloc in E. cbn [Witness.binding guestFn_frame_mem_alloc] in E.
 destruct (_ && _)%bool;[|discriminate E]. injection E as <- <- <-.
 exact (ArenaOrder.growth _ _ _ C (conj F (finished _))).
Qed.
Definition more :=[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";
 strlit "htab_new_scratch";strlit "htab_count"].
Definition names :=ArenaFlow.extend base more.
Lemma tested :ArenaFlow.verify base more=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma ready :ArenaFlow.valid names.
Proof.
 apply ArenaFlow.checked;[|exact tested]. apply ArenaFlow.add;[exact top|].
 apply ArenaFlow.add;[exact bottom|exact ArenaFlow.initial].
Qed.
Theorem run p s v t n :ArenaFlow.inspect names p=true->proper s->room (image s) n->
 Completion.run p s (Some (panSem.Return v)) t->room (image t) n.
Proof. intros M C H E;exact (ArenaFlow.proof _ ready _ M _ _ _ C (proj1 E) Logic.I n H). Qed.
Lemma scratch_limit s a n v t :proper s->Spine.cursor s a->has Scratch.size (W n) s->
 Completion.run (routine guestFn_scratch_alloc) s (Some (panSem.Return v)) t->
 exists y,ptr (image s) lower y /\ w2n y<=w2n (Scratch.fresh a n).
Proof.
 intros C A K E. cbn [routine guestFn_scratch_alloc panLang.body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (A:gives s (Var Global Spine.arena) a) E) as (u&B&->).
 set (g0:=set_var Scratch.here (V a) s).
 pose proof (Trap.guarded _ _ _ g0 _ _ C B Logic.I) as M.
 pose proof (Scratch.positioned g0 a n (WordData.local _ _ _) (FrameFields.other s Scratch.here Scratch.size _ _
   ltac:(discriminate) K)) as Y.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ Y M) as (h&H&->).
 set (j:=set_var Scratch.after (V (Scratch.fresh a n)) g0) in *.
 destruct (Unpack.separate _ _ _ _ _ H) as [[W0 L]|(d&L&J)].
 - contradiction (W0 (proj1 (Trap.pass _ _ j _ _ C L Logic.I))).
 - destruct (FrameFields.compared _ _ _ _ _ _ _ _ L) as (x&y&X&V0&G).
   pose proof (WordData.var _ _ _ (WordData.local g0 Scratch.after (Scratch.fresh a n))) as A0.
   change (gives j (ref Scratch.after) x) in X. unfold gives in X,A0;fold j in A0. rewrite A0 in X. injection X as <-.
   exists y;split;[exact V0|].
   cbn [word_cmp] in G;rewrite word_lo_w2n in G.
   destruct (w2n (Scratch.fresh a n) <? w2n y) eqn:T;[exfalso;exact (Trap.trapped j _ _ _ C G Logic.I)|].
   apply N.ltb_ge in T;lia.
Qed.


Theorem first s n v t :proper s->from s scratch [V (W n)] (Some (panSem.Return v)) t->
 exists b,v=V b /\ room (image t) (w2n b) /\ w2n b mod 8=0.
Proof.
 intros P A. destruct (SpineAlloc.reserve _ _ _ _ P A) as (b&->&a&C&->&D&E).
 destruct (Scratch.spec s a n _ _ P C A Logic.I) as [_ T].
 destruct A as (p&l&ret0&L&G&_). unfold lookup_code,scratch in L;rewrite code_scratch_alloc in L.
 cbn [Witness.binding guestFn_scratch_alloc] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 match type of G with Completion.run _ ?u _ _ =>
 destruct (scratch_limit u a n _ _ P C eq_refl G) as (y&V0&B) end.
 exists (Scratch.fresh a n);split;[reflexivity|split].
 - exists y,(Scratch.fresh a n);split;[|split;[exact D|lia]].
   rewrite T. unfold ptr;cbn [Scratch.reserve reg]. rewrite FLOOKUP_UPDATE;destruct (decide _);[discriminate|exact V0].
 - unfold Scratch.fresh. rewrite w2n_align. change (2^3) with 8. apply N.mod_mul;lia.
Qed.
