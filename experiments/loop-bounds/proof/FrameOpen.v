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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields.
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


Import OpenCode.


Lemma below a :Mapped.mapped (Scratch.fresh a 104)->w2n (Scratch.fresh a 104)+104<=w2n a.
Proof.
 intros M. destruct (N.le_gt_cases 104 (w2n a)) as [B|B].
 - exact (proj1 (Scratch.room a 104 B)).
 - unfold Mapped.mapped,Scratch.fresh in M. rewrite w2n_align,w2n_sub in M.
   change (dimword 64) with (2^64) in M. change (2^3) with 8 in M.
   rewrite WordData.natural,N.mod_small in M by lia. unfold Mapped.hi in M;lia.
Qed.
Lemma place s a x y v t :proper s->globals_ok (image s)->FrameNew.fresh (image s) a->
 has child a s->has kind (W 0) s->has parent x s->has msg y s->
 run allocate s (Some (panSem.Return v)) t->
 exists b,v=V a /\ FrameChain.chain (image t) (FrameChain.frame a b) [].
Proof.
 intros P C [J L] A K X Y E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ P E) as (vs&u&h&d&V0&G&_&B&->).
 injection V0 as <-.
 destruct (SpineAlloc.reserve s 104 _ _ P G) as (b&->&z&T&->&_).
 set (w:=Scratch.fresh z 104) in *. set (s0:=Meter.later s record (V w) h) in *.
 assert (D:OpenFields.values s0 a w x y).
 { unfold OpenFields.values. split;[|split;[exact (WordData.local _ _ _)|split;[|split]]].
    all: apply CellVars.later;[discriminate|assumption]. }
 pose proof (OpenFields.filled s0 _ _ _ _ _ _ (from_end s _ _ _ _ P G)
    (OpenCode.transfer _ _ _ _ _ C G) D B) as R.
 destruct J as (lo0&hi0&O&U&N).
 pose proof (ArenaOrder.determined (image s) _ _ _ U T) as F;subst hi0.
 assert (W0:w2n w+104<=w2n a).
 { pose proof (below z (proj1 (proj2 (proj2 (proj2 R))))). unfold w;lia. }
 exists w. exact (OpenFields.complete _ _ _ _ L W0 R).
Qed.
Theorem body_ok s y v t :proper s->globals_ok (image s)->has kind (W 0) s->has msg y s->
 run build s (Some (panSem.Return v)) t->
 exists f,v=V (exec f) /\ FrameChain.chain (image t) f [].
Proof.
 intros P C K Y E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as ([[x]| |]&u&_&Z&G&->);try discriminate Z.
 set (s0:=set_var parent (V x) s) in *.
 destruct (Terminal.returned _ _ _ _ _ s0 _ _ P G) as (vs&z&h&d&V0&B&_&U&->).
 destruct (FrameNew.returned s0 _ _ _ P B) as (a&->&J).
 set (s1:=Meter.later s0 child (V a) h) in *.
 assert (H:has kind (W 0) s1) by (apply CellVars.later;[discriminate|];apply FrameFields.other;[discriminate|exact K]).
 assert (X:has parent x s1) by (apply CellVars.later;[discriminate|apply WordData.local]).
 assert (A:has msg y s1) by (apply CellVars.later;[discriminate|];apply FrameFields.other;[discriminate|exact Y]).
 destruct (place s1 _ _ _ _ _ (from_end s0 _ _ _ _ P B)
 (OpenCode.transfer s0 _ _ _ _ C B) J (WordData.local _ _ _) H X A U) as (b&L&T).
 exists (FrameChain.frame a b);split;[exact L|exact T].
Qed.
Theorem root s (w:panSem.v 64) v t :proper s->globals_ok (image s)->
 from s OpenCode.name [w;V (W 0)] (Some (panSem.Return v)) t->
 exists f,v=V (exec f) /\ FrameChain.chain (image t) f [].
Proof.
 intros P C (p&l&ret0&L&G&_). unfold lookup_code,OpenCode.name in L;rewrite code_frame_open in L.
 cbn [Witness.binding guestFn_frame_open] in L.
 destruct (_ && _)%bool eqn:B in L;[|discriminate L].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;cbn [params] in M.
 destruct w as [[w]| |];inversion M;subst;try discriminate.
 injection L as J K Z;subst p l ret0.
 match type of G with run _ ?u _ _=>exact (body_ok u w _ _ P C eq_refl eq_refl G) end.
Qed.
