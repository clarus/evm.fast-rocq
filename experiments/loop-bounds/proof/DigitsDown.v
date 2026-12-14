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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop .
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
Implicit Types (base:word 64) (size count digit:N).
Import DigitsArea.
Implicit Types (L:Context).
Import DigitsScope WordData.
Import DigitsWrite.
Import DigitsLoop.

Lemma start base L key arg p q k :fresh L key=true->stable L p=true->motion MinusOne key p=Some true->
 k<=17->gives_word base L arg (W k)->
 (forall i,0<i<=k->clean base (tag key i L) p)->clean base L q->
 clean base L (Seq (Assign Local key arg) (Seq (While (down key) p) q)).
Proof.
 intros M A X K D Z B s r t Y C I E R.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (D _ I) E) as F.
 set (m0:=set_var key (V (W k)) s) in *.
 assert (I0:state_of base L m0) by exact (DigitsArea.local _ _ _ _ _ M I).
 assert (P:bounded key k m0) by (exists (W k);split;[apply WordData.local|rewrite natural by lia;lia]).
 destruct (Unpack.separate _ _ _ _ _ F) as [[W H]|(u&G&J)].
 - exact (walk _ _ _ _ _ m0 _ _ A (march _ _ _ _ _ X Z) Y C I0 P H R).
 - pose proof (walk _ _ _ _ _ m0 _ _ A (march _ _ _ _ _ X Z) Y C I0 P G Logic.I) as T.
   refine (DigitsArea.join _ m0 _ _ T (B _ _ _ Y (outcome_ok _ m0 _ _ C G) _ J R)).
   refine (DigitsArea.move _ _ m0 (While (down key) p) _ _ _ C I0 G Logic.I T).
   unfold stable in A|-*. apply forallb_forall. intros [name fact] H.
   apply forallb_forall with (x:=(name,fact)) in A;[|assumption].
   destruct fact;cbn [fst snd motion LocalKind.checked] in *;[|assumption].
   destruct (motion _ _ _) as [[|]|];try discriminate A;reflexivity.
Qed.
Lemma advance base L key i p :fresh L key=true->0<i<=17->clean base (tag key (i-1) L) p->
 clean base (tag key i L) (Seq (Assign Local key (Op Sub [ref key;lit 1])) p).
Proof.
 intros X B M s r t Y C [A H] E R.
 assert (G:has key (W i) s) by exact (H key (literal (W i)) (or_introl eq_refl)).
 assert (J:gives s (Op Sub [ref key;lit 1]) (W (i-1))) by
   (apply WordData.sub_n;[exact G|reflexivity|lia|lia]).
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ J E) as F.
 refine (M (set_var key (V (W (i-1))) s) _ _ Y C _ F R).
 apply DigitsArea.add;[apply WordData.local|apply DigitsArea.local;[exact X|]].
 split;[exact A|intros y fact U;apply H;right;exact U].
Qed.
Definition start_ptr k :=Op Add [Var Global DigitMemory.ws;lit k].
Lemma base_ptr base L key k p :fresh L key=true->
 clean base ((key,literal (plus base k))::L) p->
 clean base L (Dec key One (start_ptr k) p).
Proof.
 intros X M s r t Y C I E R.
 pose proof (WordData.add s (Var Global DigitMemory.ws) (lit k) base (W k) (proj1 I) (lit_ok s k)) as D.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ D E) as (u&F&->).
 refine (M (set_var key (V (plus base k)) s) _ _ Y C _ F R).
 apply DigitsArea.add;[apply WordData.local|apply DigitsArea.local;assumption].
Qed.
Lemma minus base L e expr i j :j<=i->i<2^64->gives_word base L e (W i)->gives_word base L expr (W j)->
 gives_word base L (Op Sub [e;expr]) (W (i-j)).
Proof. intros B K M A s H. exact (WordData.sub_n _ _ _ _ _ (M _ H) (A _ H) B K). Qed.
