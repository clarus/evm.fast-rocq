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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence FillCode SafeWord.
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
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FillCode.
Import SafeWord Spine.

Definition stays p := forall s stk t,live p s->stack 48 s stk->run p s None t->
 stack 48 t stk /\ same s t.
Lemma update s stk t e w : live (SpineWrite.put top 16 e) s->stack 48 s stk-> gives s e w->
 run (SpineWrite.put top 16 e) s None t ->stack 48 t stk /\ same s t.
Proof.
 intros L [T H] V0 E.
 destruct (SpineWrite.store top _ _ _ _ _ _ _ (Seen.ok _ _ L) T V0 E) as [_ [M [Z [J Y]]]].
 split;[split;[exact (CellVars.read_set _ _ _ _ T Z)|]|exact J].
 assert (A:forall a,In a stk->memory t a=memory s a).
 { intros a I. rewrite Y. unfold UPDATE. destruct (decide _) as [X|];[|reflexivity].
   exfalso. destruct stk as [|b l];[contradiction|].
   destruct H as [[G _] [_ [P _]]]. cbn [front] in X.
   assert (F:w2n (plus b 16)=w2n b+16) by (apply Cyclic.small_add;unfold mapped,hi in G;lia).
   apply (f_equal (@w2n 64)) in X. destruct I as [I|I];[subst;lia|specialize (P a I);lia]. }
 clear M T Y. induction stk as [|a l IH];[exact Logic.I|].
 destruct H as (G&B&P&R).
 split;[exact (Spine.shift _ _ _ _ J G)|]. split;[rewrite A by (left;auto);exact B|].
 split;[exact P|]. apply IH;try assumption;try solve [intros;apply A;right;assumption].
Qed.
Lemma known e : (forall s v,eval s e=Some v ->shape_of v=One) ->stays (SpineWrite.put top 16 e).
Proof.
 intros H s stk t L I E.
 assert (exists w,gives s e w) as (w&W).
 { destruct E as [E _]. unfold SpineWrite.put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s (SpineWrite.field _ _)) as [[[u]| | ]|];try discriminate E.
   destruct (eval s e) as [v|] eqn:Q;[|discriminate E]. specialize (H _ _ Q).
   destruct v as [[w]| | ];try discriminate H. exists w;exact Q. }
 exact (update _ _ _ _ _ L I W E).
Qed.
Lemma declare key p e :
 top<>key-> motion unitUp top p=Some false->SafeWord.keeps key p->protects 48 p->
 stays (Dec key One e (Seq p (SpineWrite.put top 16 (ref key)))).
Proof.
 intros D M K P s stk t L I E.
 destruct (TableTrace.dec_run _ _ _ _ _ _ _ L E) as ([[w]| | ]&u&A&Y&B&J&->);try discriminate Y.
 set (g:=set_var key (V w) s) in *.
 destruct (SpineStep.pair _ _ _ _ B J) as (F&h&X&G&R).
 assert (Z:stack 48 g stk).
 { split;[exact (FrameFields.other _ _ _ _ _ D (proj1 I))|exact (Spine.holds 48 s g _ (Spine.skip _ _) (proj2 I))]. }
 pose proof (P _ _ F X) as U.
 assert (N:named key g) by (exists w;apply WordData.local).
 destruct (K _ _ (Seen.ok _ _ F) N X) as [y Q].
 destruct (update _ _ _ _ _ G (stack_saved _ _ _ _ _ M Z X U) Q R) as [[W O] S].
 split;[split;[apply FrameFields.save;assumption|exact (Spine.holds 48 u (restore key s u) _ (Spine.skip _ _) O)]|].
 change (same g u). unfold same in *. rewrite S. exact (proj1 U).
Qed.
