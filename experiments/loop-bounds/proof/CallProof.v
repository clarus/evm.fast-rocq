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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace.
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



Definition owner xs id root (d:decl 64) :=
 match d with
 | Function fd=>if unused xs (panLang.body fd) then true
  else if programs (panLang.body fd) root then bool_decide (name fd=id) else false
 | _=>true end.
Definition complete xs id root :=
 (unused xs Reduced.entry && forallb (owner xs id root) guestAst)%bool.
Definition fact xs K p :=forall s,live p s->K (image s)->scan xs p s.
Definition environment xs id K (env:Env) :=forall nm ps p ret,
 FLOOKUP env nm=Some (ps,(p,ret))->forall s,live p s->(nm=id->K (image s))->scan xs p s.
Lemma added xs id K root ds :fact xs K root->forallb (owner xs id root) ds=true->
 forall env,environment xs id K env->environment xs id K (install ds env).
Proof.
 intros M. induction ds as [|d ds IH];[auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm args p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X];[subst|eapply H;eassumption].
 injection E as <- <- <-. cbn [owner] in G.
 destruct (unused _ _) eqn:B;[intros s _ _;apply Lexical.quiet,B|].
 destruct (programs _ _) as [Y|];[|discriminate].
 apply bool_decide_spec in G. rewrite Y;intros s L U;exact (M _ L (U G)).
Qed.
Local Transparent installed.
Theorem run xs id K root :complete xs id root=true->CallSites.starts id K->fact xs K root->
 CallTrace.initial xs id K.
Proof.
 intros Z M F. unfold complete in Z. apply Bool.andb_true_iff in Z as [H D].
 split;[exact M|split;[intros s _;apply Lexical.quiet,H|]].
 assert (A:environment xs id K installed).
 { apply (added _ _ _ _ _ F D). intros nm ps p ret E;rewrite FLOOKUP_EMPTY in E;discriminate. }
 intros fn vs p loc ret E. unfold lookup_code in E. destruct (FLOOKUP _ _) as [[ps [q sh]]|] eqn:L;[|discriminate].
 destruct (_ && _)%bool;[|discriminate]. injection E as U V0 T. subst q. exact (A _ _ _ _ L).
Qed.
Local Opaque installed.
