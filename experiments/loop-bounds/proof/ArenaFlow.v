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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder.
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

Definition leaf p :=(Protected.leaf lower p && Protected.leaf upper p)%bool.
Lemma atom p : leaf p=true->WorldFlow.flow preserves p.
Proof.
 intros M s r t C E R n (a&b&A&B&J). apply Bool.andb_true_iff in M as [L U].
 exists a,b;split;[|split;[|exact J]].
 - change (Protected.cell lower t=Some (V a)). rewrite (Protected.atom _ _ L _ _ _ C E R);exact A.
 - change (Protected.cell upper t=Some (V b)). rewrite (Protected.atom _ _ U _ _ _ C E R);exact B.
Qed.
Fixpoint inspect (names:list funname) p :=
 match p with
 | Dec _ _ _ q | While _ q => inspect names q
 | DecCall _ _ fn _ q => (marked names fn && inspect names q)%bool
 | Call k fn _ => (admissible k && marked names fn)%bool
 | If _ p q | Seq p q => (inspect names p && inspect names q)%bool
 | _ => leaf p end.
Definition valid (names:list funname) := forall fn,marked names fn=true->WorldFlow.safe preserves fn.
Theorem proof names : valid names -> forall p,inspect names p=true -> WorldFlow.flow preserves p.
Proof.
 intros A. fix IH 1.
 intros p H; destruct p as [| | | | | | | | | | | | | | | | | | | |];
 try solve [apply atom;exact H];cbn [inspect] in H;try apply Bool.andb_true_iff in H as [B D].
 - apply WorldFlow.local,IH,H.
 - apply WorldFlow.compose;[apply preorder|apply IH;assumption|apply IH;assumption].
 - apply WorldFlow.choose;apply IH;assumption.
 - apply WorldFlow.repeat;[apply preorder|apply IH,H].
 - apply WorldFlow.direct;[assumption|apply A;assumption].
 - apply WorldFlow.receive;[apply preorder|apply A|apply IH];assumption.
Qed.
Lemma add fn names : WorldFlow.safe preserves fn -> valid names -> valid (fn::names).
Proof.
 intros A B g H. cbn [marked List.existsb] in H.
 apply Bool.orb_true_iff in H as [E|E];[apply bool_decide_spec in E;subst;exact A|exact (B _ E)].
Qed.
Definition start := [trapName].
Lemma initial : valid start.
Proof. apply add;[exact (WorldFlow.panic _)|]. intros fn H;discriminate H. Qed.
Definition clean names fn := match FLOOKUP installed fn with
 | Some (_, (p,_))=>inspect names p
 | _=>false end.
Lemma sound names fn : valid names -> clean names fn=true -> WorldFlow.safe preserves fn.
Proof.
 intros V H args p loc ret E s v t C F. unfold clean in H;unfold lookup_code in E.
 destruct (FLOOKUP _ _) as [[ps [q sh]]|];[|discriminate E].
 destruct (_ && _)%bool;[|discriminate E]. injection E as Q T R;subst.
 exact (proof _ V _ H _ _ _ C F I).
Qed.
Fixpoint verify names extra :=
 match extra with
 | [] =>true | fn::l => (clean names fn && verify (fn::names) l)%bool end.
Fixpoint extend names (extra:list funname) :=
 match extra with []=>names | fn::l=>extend (fn::names) l end.
Lemma checked names extra : valid names -> verify names extra=true -> valid (extend names extra).
Proof.
 revert names;induction extra as [|fn l IH];intros names A H;[exact A|].
 cbn [verify] in H. apply Bool.andb_true_iff in H as [U V].
 apply IH;[apply add;[exact (sound _ _ A U)|exact A]|exact V].
Qed.
