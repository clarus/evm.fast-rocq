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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill.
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


Import NewPointer.


Definition held key m :=exists x,ptr m key x.
Definition shape1 sh :=match sh with One=>true|_=>false end.
Fixpoint marked key (ds:list (decl 64)) (old:bool) :=
 match ds with
 | []=>old
 | Decl sh name _ :: rest=>marked key rest (if decide (name=key) then shape1 sh else old)
 | _::rest=>marked key rest old end.
Lemma declarations key ds s t (old:bool) :evaluate_decls s ds=Some t->
 (old=true->held key (image s))->marked key ds old=true->held key (image t).
Proof.
 revert s old;induction ds as [|d ds IH];intros s old E H M.
 - injection E as <-;apply H,M.
 - destruct d as [fn|sh nm e| |];cbn [evaluate_decls] in E.
   + destruct (_ && _)%bool;[exact (IH _ _ E H M)|discriminate E].
   + destruct (eval _ _) as [v|];[|discriminate E].
     destruct (bool_decide _) eqn:B;[|discriminate E].
     apply bool_decide_spec in B. cbn [marked] in M. eapply IH;[exact E| |exact M].
     destruct (decide _) as [->|N].
     * subst sh. destruct v as [[w]| |];try discriminate;intros _;exists w;unfold ptr.
       cbn [image reg set_globals globals];rewrite FLOOKUP_UPDATE;destruct (decide _);[reflexivity|congruence].
     * intros D. destruct (H D) as [w A]. exists w;unfold ptr.
       cbn [image reg set_globals globals];rewrite FLOOKUP_UPDATE;destruct (decide _);[congruence|exact A].
   + destruct (_ && _)%bool;[exact (IH _ _ E H M)|discriminate E].
   + exact (IH _ _ E H M).
Qed.
Lemma after key s p r t :held key (image s)->evaluate (p,s)=(r,t)->held key (image t).
Proof.
 intros [w W0] E.
 destruct (evaluate_global_shape_invariant p s r t key (V w) (conj E W0)) as ([[x]| |]&F&H);
 try discriminate H;exists x;exact F.
Qed.
Lemma returned key s id vs r t :held key (image s)->from s id vs r t->held key (image t).
Proof.
 intros H (p&loc&ret&_&[E _]&_). exact (after _ (Meter.entry s loc) _ _ _ H E).
Qed.
Lemma next key p s q t :held key (image s)->edge p s q t->held key (image t).
Proof.
 intros A E. destruct E as
  [p q s|p q s t J|e p q s w W|x sh e p s v W J|e p s G|e p s z t G J B|
   k id es s args p loc ret V0 D Z|x sh id es q s args p loc ret V0 D Z|
   k id x q fn es s args p loc ret eid v sh u V0 D Z J F B I0|x sh id es q s args p loc ret v u V0 D Z J F];
 try exact A.
 - exact (after _ _ _ _ _ A J).
 - exact (after _ (dec_clock s) _ _ _ A J).
 - exact (after _ (Meter.entry s loc) _ _ _ A J).
 - exact (after _ (Meter.entry s loc) _ _ _ A J).
Qed.
Theorem reachable key p s :marked key guestAst false=true->live p s->held key (image s).
Proof.
 intros M [L _]. induction L as [i s k o e0 G P C F|p s x t H IH E].
 - destruct P as (ctx&_&D). exact (declarations _ _ _ _ false D ltac:(discriminate) M).
 - exact (next _ _ _ _ _ IH E).
Qed.
Lemma names :marked FrameRefill.empty guestAst false=true /\ marked cc guestAst false=true.
Proof. split;vm_cast_no_check (eq_refl true). Qed.
