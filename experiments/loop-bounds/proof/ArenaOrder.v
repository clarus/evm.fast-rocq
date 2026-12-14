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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars.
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

Definition lower :=PoolRule.frame.
Definition upper :=PoolRule.arena.
Definition room m n :=exists a b,ptr m lower a /\ptr m upper b /\ w2n a<=w2n b<=n.
Definition preserves m m1 :=forall n,room m n->room m1 n.
Lemma preorder :WorldFlow.order preserves.
Proof.
 split;[intros m n H;exact H|intros m1 m2 X m Y n H;apply X,Y,H].
Qed.
Lemma fixed m m1 :FrameFields.reg m1=FrameFields.reg m->preserves m m1.
Proof. unfold preserves,room,ptr;intros E;rewrite E;auto. Qed.
Lemma determined m key a b :ptr m key a->ptr m key b->a=b.
Proof. unfold ptr;intros A B;rewrite A in B;injection B;auto. Qed.
Lemma set_low m m1 (a:N) b w :ptr m upper b->w2n w<=w2n b<=a->
 FrameFields.reg m1=FrameFields.reg m |+ (lower,V w)->room m1 a.
Proof.
 intros P B H. exists w,b;split;[|split;[|exact B]];unfold ptr;rewrite H,FLOOKUP_UPDATE;
 destruct (decide _);try discriminate;try reflexivity;try exact P;congruence.
Qed.
Lemma set_high m m1 a w n :ptr m lower a->w2n a<=w2n w<=n->
 FrameFields.reg m1=FrameFields.reg m |+ (upper,V w)->room m1 n.
Proof.
 intros P B H. exists a,w;split;[|split;[|exact B]];unfold ptr;rewrite H,FLOOKUP_UPDATE;
 destruct (decide _);try discriminate;try reflexivity;try exact P;congruence.
Qed.
Lemma parameter s key e args p r t :
 run (Dec PoolGate.old One (Var Global key) (PoolGate.gate e (ref PoolGate.size) args p)) s r t->
 exists w,has PoolGate.size w s.
Proof.
 intros E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&G&_).
 destruct (Unpack.separate _ _ _ _ _ G) as [[W Y]|(d&Y&F)];
 destruct (FrameFields.compared _ _ _ _ _ _ _ _ Y) as (x&y&X&H&_);
 exists y;change (FLOOKUP (locals (set_var PoolGate.old v s)) PoolGate.size=Some (V y)) in H;
 cbn [set_var set_locals locals] in H;rewrite FLOOKUP_UPDATE in H;destruct (decide _);try discriminate;exact H.
Qed.
Lemma growth s r t :proper s->run (routine guestFn_frame_mem_alloc) s r t->
 preserves (image s) (image t).
Proof.
 intros C E n I. destruct I as (a&b&A&B&J).
 destruct (parameter _ _ _ _ _ _ _ E) as (w&W).
 assert (Y:forall u,globals u=globals s->gives u (Var Global upper) b).
 { intros u V0;unfold gives;cbn [eval];rewrite V0;exact B. }
 destruct (PoolGate.growing s lower (Var Global upper) [lit 6] [lit 6] a b w _ _ C A W Y E)
 as [R0|(_&L&G)].
 - exact (fixed (image s) (image t) R0 n (ex_intro _ a (ex_intro _ b (conj A (conj B J))))).
 - exact (set_low (image s) (image t) n _ _ B (conj L (proj2 J)) G).
Qed.
Lemma shrink s r t :proper s->run (routine guestFn_scratch_alloc) s r t->
 preserves (image s) (image t).
Proof.
 intros C E n I. destruct I as (a&b&A&B&J).
 destruct (parameter _ _ _ _ _ _ _ E) as (w&W).
 destruct (PoolBlock.scratch _ _ _ _ _ _ C A B W E) as [R0|(F&L&G)].
 - exact (fixed (image s) (image t) R0 n (ex_intro _ a (ex_intro _ b (conj A (conj B J))))).
 - pose proof (PoolGrow.ordered _ _ _ (proj1 J) F).
   pose proof (Scratch.room b (w2n w) ltac:(lia)). refine (set_high (image s) (image t) _ _ n A _ G). lia.
Qed.
