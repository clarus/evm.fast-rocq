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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal.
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



Definition returns_key key p :=forall s v t a,proper s->has key a s->
 run p s (Some (panSem.Return v)) t->v=V a.
Definition conserved key p :=
 match p with
 | Store _ _ | Call (Some (None,None)) _ _ =>true
 | Call (Some (Some (Local,y),None)) _ _=>negb (bool_decide (y=key))
 | _=>false end.
Lemma keeps key p :conserved key p=true->Carried.keeps key p.
Proof.
 destruct p as [| | | | | | | | | | | |d fn es| | | | | | | |];try discriminate.
 - intros;apply Subfields.store.
 - destruct d as [[[[[] y]|] [h0|]]|];try discriminate.
   + intros H;apply Carried.local_keep. exact (CallSites.ne _ _ H).
   + intros;apply Carried.base;reflexivity.
Qed.
Fixpoint check key p :=match p with
 | Seq l r=>NoReturn.check l && conserved key l && check key r
 | DecCall y _ _ _ q=>negb (bool_decide (y=key)) && check key q
 | panLang.Return (Var Local y)=>bool_decide (y=key)
 | _=>false end.
Lemma proof key :forall p,check key p=true->returns_key key p.
Proof.
 fix IH 1. intros p A s v t a C X E.
 destruct p as [| | | | | | |l q| | | | | |y sh fn es q| |e| | | | |];try discriminate A.
 - cbn [check] in A. apply Bool.andb_true_iff in A as [L B]. apply Bool.andb_true_iff in L as [H D].
   destruct (NoReturn.last _ _ _ _ _ H E) as (u&G&U).
   apply (IH q B u v t a (outcome_ok _ _ _ _ C G));[|exact U].
   unfold has. rewrite (keeps _ _ D _ _ (proj1 G));exact X.
 - cbn [check] in A. apply Bool.andb_true_iff in A as [H B].
   destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&b&u&h&_&G&_&U&_).
   apply (IH q B (Meter.later s y b u) v h a (from_end _ _ _ _ _ C G));[|exact U].
   exact (CellVars.later _ _ _ _ _ _ (not_eq_sym (CallSites.ne _ _ H)) X).
 - destruct e as [|[] y| | | | | | | | | | | | | |];try discriminate A.
   cbn [check] in A;apply bool_decide_spec in A;subst y.
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ X) E) as [Y _]. now injection Y.
Qed.
Definition inner p := match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition item :=strlit "e".
Definition tail :=inner (inner (inner (routine guestFn_frame_new))).
Lemma tail_check :check item tail=true /\ ArenaFlow.inspect ArenaNew.names tail=true.
Proof. split;vm_cast_no_check (eq_refl true). Qed.
Lemma paid s a t v :proper s->room (image s) (w2n a)->has item a s->
 run tail s (Some (panSem.Return v)) t->v=V a /\ room (image t) (w2n a).
Proof.
 intros P A B E. split;[exact (proof _ _ (proj1 tail_check) _ _ _ _ P B E)|].
 exact (ArenaNew.run _ _ _ _ _ (proj2 tail_check) P A E).
Qed.
