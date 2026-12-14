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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit.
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
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.
Import ArrayWalk.
Implicit Types (cost bound height:N).
Import DecodeStack.
Import PackRecord.
Import PackFields.

Import DecodeCredit.

Definition here := strlit "d".
Definition fst := RField 0 (ref here).
Definition snd := RField 1 (ref here).
Definition select e := Seq (If e (Assign Local slot (lit 1)) (Assign Local slot (lit 0))) (Assign Local mode (lit 2)).
Definition link e := Seq (Store (Op Add [snd;lit 0]) (ref top)) (Seq (Assign Local top snd) (select e)).
Definition push args e := DecCall here (Comb [One;One]) (strlit "_decode_step") args
 (If (FrameCode.eq0 fst) (Seq (Assign Local answer snd) (Assign Local mode (lit 0))) (link e)).
Lemma slots s a height bound e t : pool s ->pile s a height ->has top a s->mapped a->
 credit s height 2<bound->run (select e) s None t->paid bound t.
Proof.
 intros P L A M R E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&H&J).
 destruct (FrameFields.fork _ _ _ _ _ _ H) as (w&_&U).
 assert (K:exists v,u=set_var slot v s).
 { destruct (negb _);destruct (Unpack.setting _ _ _ _ _ U) as (v&_&_&->);eexists;reflexivity. }
 destruct K as (v&->). destruct (LoopCases.set _ _ _ _ _ _ (lit_ok _ 2) J) as [_ ->].
 right;exists a,height,2;split;[|exact R]. split;[exact P|split;[exact L|split]].
 - do 2 (apply FrameFields.other;[discriminate|]);assumption.
 - split;[apply WordData.local|right;right;auto].
Qed.
Definition write s t a b := locals t=locals s /\ globals t=globals s /\ memory t=(a=+Word b) (memory s).
Lemma record s t e a b :proper s->gives s e a->has top b s->run (Store e (ref top)) s None t->
 mapped a /\ write s t a b.
Proof.
 intros C A B [E R]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 change (eval s (ref top)=Some (ValWord b)) in B. unfold gives,V in A. rewrite A,B in E.
 cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _) as [X|];[|reject E]. injection E as <-.
 split;[exact (word_mapped _ _ C X)|repeat split;reflexivity].
Qed.
Lemma after s u t a b height : raised s u a->mapped a->pile s b height ->write u t a b->
 exists cost,pool t /\ pile t a (cost+height) /\ credit t (cost+height) 2 <credit s height 1.
Proof.
 intros H M K [L [D F]]. destruct (pushed _ _ _ _ _ H M K) as (cost&J&T&P&A&R).
 exists cost;split;[exact (same_pool u t D P)|split].
 - split;[|right;apply (old_kept u t a);[unfold same;rewrite D;reflexivity|exact A]].
   eapply next with (b:=b);[lia|exact M|rewrite F;unfold UPDATE;destruct (decide _);congruence| |].
   + eapply copied;[|exact J]. intros i I;rewrite F. unfold UPDATE;destruct (decide _) as [X|];[|reflexivity].
     apply (f_equal (@w2n 64)) in X. rewrite (DecodeStack.add a i M ltac:(lia)) in X;lia.
   + inversion T;subst;[constructor|]. eapply preserve;[exact T|right;assumption|].
     intros w W0. rewrite F;unfold UPDATE;destruct (decide _);[subst;exfalso;lia|reflexivity].
 - pose proof (headcost _ _ _ J). rewrite (coins u t _ _ ltac:(unfold same;rewrite D;reflexivity));unfold credit;lia.
Qed.
Lemma insertion s u t a b height e : proper u->(mapped a->raised s u a)->pile s b height ->
 has top b u->gives u snd a->run (link e) u None t->paid (credit s height 1) t.
Proof.
 intros C K L A X E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 pose proof (WordData.add _ _ _ _ _ X (lit_ok u 0)) as B.
 change (gives u (Op Add [snd;lit 0]) (plus a 0)) in B. rewrite Cyclic.zero in B.
 destruct (record u h _ _ _ C B A G) as [M T].
 destruct (after s u h a b height (K M) M L T) as (cost&P&I&R).
 assert (Y:gives h snd a).
 { unfold gives,snd,ref in *;cbn [eval] in X |- *;rewrite (proj1 T);exact X. }
 exact (slots (set_var top (V a) h) a (cost+height) _ _ _ P I (WordData.local _ _ _) M R
   (LoopCases.sequence _ _ _ _ _ _ _ Y J)).
Qed.
Theorem one s t a height args e : proper s->pool s->pile s a height->has top a s->
 run (push args e) s None t->paid (credit s height 1) t.
Proof.
 intros C P L A E. destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&_&B)&Y&H&->).
 restore_ok. pose proof (from_end s _ _ _ _ C B) as D.
 destruct (DecodePath.decode _ _ _ _ C P B) as [(b&->&F&T)|(b&->&K)].
 - set (g:=Meter.later s here (pair (W 0) b) u) in *.
   assert (R:credit g height 0<credit s height 1) by (rewrite (coins s g _ _ (proj1 (proj2 T)));unfold credit;lia).
   exact (choose g a height b _ snd _ (proj1 T) (move s g a height T L)
    (CellVars.later s u here top _ _ ltac:(discriminate) A) eq_refl F R
    (Unpack.choice (FrameCode.eq0 fst) true _ _ g _ _ eq_refl H)).
 - set (g:=Meter.later s here (pair (W 1) b) u) in *.
   exact (insertion s g h b a height e D K L (CellVars.later s u here top _ _ ltac:(discriminate) A) eq_refl
    (Unpack.choice (FrameCode.eq0 fst) false _ _ g _ _ eq_refl H)).
Qed.
