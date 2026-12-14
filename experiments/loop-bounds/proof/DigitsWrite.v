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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope .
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

Definition scalar base L e := forall s v,state_of base L s->eval s e=Some v->exists w,v=V w.
Definition gives_word base L e w:=forall s,state_of base L s->WordData.gives s e w.
Lemma named base L key w :In (key,literal w) L->gives_word base L (ref key) w.
Proof. intros H s [_ I]. exact (I _ _ H). Qed.
Lemma known base L key:In (key,typed One) L->scalar base L (ref key).
Proof.
 intros A s v [_ I] E. specialize (I _ _ A). destruct I as (x&D&Y).
 pose proof (CellVars.field _ _ _ D) as F. rewrite F in E;injection E as <-.
 destruct x as [[w]| |];try discriminate Y;eexists;reflexivity.
Qed.
Lemma limb base L key :In (key,typed (Comb [One;One])) L->
 scalar base L (RField 0 (ref key)).
Proof.
 intros A s v [_ I] E. specialize (I _ _ A). destruct I as (x&D&Y).
 pose proof (CellVars.field _ _ _ D) as F. cbn [eval] in E. cbn [eval] in F;rewrite F in E.
 destruct x as [|vs|];try discriminate Y.
 destruct vs as [|[[w]| |] [|[[u]| |] [|]]];try discriminate Y;injection E as <-;eexists;reflexivity.
Qed.
Lemma op base L kind args:scalar base L (Op kind args).
Proof. intros s v _ E;eapply Iteration.operator;exact E. Qed.
Lemma shift base L kind e expr :scalar base L (panLang.Shift kind e expr).
Proof.
 intros s v _ E. cbn [eval] in E.
 destruct (eval s e) as [[[w]| | ]|],(eval s expr) as [[[b]| | ]|];try discriminate E.
 destruct (wordLang.word_sh _ _ _);try discriminate E;injection E as <-;eexists;reflexivity.
Qed.
Lemma constant base L w:scalar base L (panLang.Const w).
Proof. intros s v _;apply scalar_const. Qed.
Lemma write base L expr e k :k<640->gives_word base L expr (plus base k)->scalar base L e->
 clean base L (Store expr e).
Proof.
 intros B A M s r t Y C I [E H] R. specialize (A _ I).
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. unfold WordData.gives in A;rewrite A in E.
 destruct (eval s e) as [v|] eqn:F;[|reject E]. destruct (M _ _ I F) as (w&->).
 cbn [V ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _);[|reject E]. injection E as <- <-.
 split;[reflexivity|intros d X]. cbn [set_memory memory]. unfold UPDATE.
 destruct (decide _) as [<-|];[contradiction (X (Buffer.inside _ _ _ Y B))|reflexivity].
Qed.
Lemma address base L e expr offset i :gives_word base L e (plus base offset)->gives_word base L expr (W i)->
 gives_word base L (DigitMemory.cell e expr) (plus base (offset+i*8)).
Proof. intros M B s H. exact (DigitMemory.address s _ _ _ _ _ (M _ H) (B _ H)). Qed.
Lemma plus_n base L e expr i j :gives_word base L e (W i)->gives_word base L expr (W j)->
 gives_word base L (Op Add [e;expr]) (W (i+j)).
Proof. intros M B s H. exact (WordData.add_n _ _ _ _ _ (M _ H) (B _ H)). Qed.
