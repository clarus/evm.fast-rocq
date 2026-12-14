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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite.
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
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.
Import EuclidCode Degree Leading.
Import LongDivision.
Import EuclidCode LongDivision.

Lemma bind s a b quot gate linv level key v :
 key<>r0->key<>r1->key<>quo->key<>d1->key<>il->key<>d0->
 view a b quot gate linv level s->view a b quot gate linv level (set_var key v s).
Proof.
 intros D E F G H J [[A [B [C [L I]]]] K].
 unfold view,variables;repeat split;first [apply FrameFields.other;[congruence|assumption]|
   apply CellVars.other;[congruence|assumption]].
Qed.
Lemma after s a b quot gate level linv r t :
 geometry a b quot->range gate level ->view a b quot gate linv level s->
 data s tv (top (memory s) a level)->proper s->run inner_call s r t->
 result a b quot gate linv level s r t.
Proof.
 intros H K J X C E.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj1 J))))) as Y.
 assert (U:OPT_MMAP (eval s) [ref tv;ref il]=Some [top (memory s) a level;linv])
 by (cbn [OPT_MMAP];rewrite (CellVars.field _ _ _ X),(CellVars.field _ _ _ Y);reflexivity).
 destruct (CellCall.pure_call _ _ _ _ _ _ _ _ _ C pure_fq_mul U E) as (coef&u&h&P&T&D&M&B&F&->).
 set (g:=Meter.later s cf coef u) in *.
 assert (L:view a b quot gate linv level g).
 { unfold g,Meter.later;apply bind;try discriminate;exact J. }
 destruct (InnerWrite.advance g a b quot gate level linv coef _ _ H K L (CellVars.put _ _ _) T D F)
 as [-> [A (low&V0&G&R)]].
 split;[reflexivity|split;[exact (CellVars.enter _ _ _ _ _ _ A)|]].
 exists low,coef;split;[apply FrameFields.save;[discriminate|exact V0]|].
 split;[change (be g=be s) in B;rewrite B in G;exact G|split;[exact P|]].
 change (memory g=memory s) in M;rewrite M in R;exact R.
Qed.
Theorem step s a b quot gate level linv r t :
 geometry a b quot->range gate level->view a b quot gate linv level s->
 proper s->run inner_body s r t->result a b quot gate linv level s r t.
Proof.
 intros H K J C E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&M&->).
 assert (A:gives s (address r0 (ref d0)) (loc a (level-1))).
 { apply addr;[exact (proj1 (proj1 J))|].
   rewrite <-previous by (unfold range in K;lia). exact (proj2 J). }
 rewrite (Quartet.reading _ _ _ _ A V0) in M.
 set (g:=set_var tv (top (memory s) a level) s).
 assert (B:view a b quot gate linv level g) by (apply bind;try discriminate;exact J).
 destruct (after g a b quot gate level linv _ _ H K B (CellVars.put _ _ _) C M) as [-> [L (low&coef&D&F)]].
 split;[reflexivity|split;[exact (CellVars.close _ _ _ _ _ _ L eq_refl)|]].
 exists low,coef;split;[apply FrameFields.save;[discriminate|exact D]|exact F].
Qed.
