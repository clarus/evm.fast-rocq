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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading.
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

Definition r0 := strlit "r0".
Definition r1 := strlit "r1".
Definition s0 := strlit "s0".
Definition s1 := strlit "s1".
Definition quo := strlit "q".
Definition tmp := strlit "tmp".
Definition d0 := strlit "d0".
Definition d1 := strlit "d1".
Definition lv := strlit "lead".
Definition il := strlit "linv".
Definition tv := strlit "top".
Definition cf := strlit "cf".
Definition jx := strlit "j".
Definition qa := strlit "qj".
Definition qz := strlit "qz".
Definition saved := strlit "t".
Definition diff := Op Sub [ref d0;ref d1].
Definition store := Store (address quo diff) (ref cf).
Definition subtract := FrameCode.issue SubCode.name [ref r0;ref r1;ref cf;diff;ref d1].
Definition scan key := [ref key;lit 13].
Definition recount := CellCall.assign d0 DegreeScan.scan (scan r0).
Definition advance := Seq store (Seq subtract recount).
Definition inner_call := DecCall cf four CellCall.mul [ref tv;ref il] advance.
Definition inner_body := Dec tv four (panLang.Load four (address r0 (ref d0))) inner_call.
Definition test := Cmp NotLess (ref d0) (ref d1).
Definition inner := While test inner_body.
Definition temp := FrameCode.issue (strlit "memcpy") [ref tmp;ref s0;lit 416].
Definition sub_args := [ref tmp;ref s1;ref qa;ref jx;Op Sub [lit 12;ref jx]].
Definition update_aux := If (Cmp Equal (ref qz) (lit 0))
 (FrameCode.issue SubCode.name sub_args) Skip.
Definition aux_step := Seq update_aux (Assign Local jx (Op Add [ref jx;lit 1])).
Definition aux_call := DecCall qz One CellCall.sign [ref qa] aux_step.
Definition aux := Dec qa four (panLang.Load four (address quo (ref jx))) aux_call.
Definition aux_test := Cmp Lower (ref jx) (lit 13).
Definition aux_loop := While aux_test aux.
Definition put key value := Assign Local key (ref value) : prog 64.
Definition swap_code := Dec saved One (ref r0)
 (Seq (put r0 r1) (Seq (put r1 saved) (Seq (put saved s0)
  (Seq (put s0 s1) (Seq (put s1 tmp) (put tmp saved)))))).
Definition finish := Seq temp (Dec jx One (lit 0) (Seq aux_loop swap_code)).
Definition both := Seq inner finish.
Definition lead_inv := DecCall il four CellCall.inv [ref lv] both.
Definition lead_read := Dec lv four (panLang.Load four (address r1 (ref d1))) lead_inv.
Definition clear_q := FrameCode.issue (strlit "memzero") [ref quo;lit 416].
Definition before := Seq clear_q lead_read.
Definition second := DecCall d0 One DegreeScan.scan (scan r0) before.
Definition stop := Cmp NotLess (lit 0) (ref d1).
Definition exit := If stop panLang.Break Skip.
Definition start := Seq exit second.
Definition outer_body := DecCall d1 One DegreeScan.scan (scan r1) start.
Definition outer := While (lit 1) outer_body.
Lemma inner_eq : Allowances.division=inner.
Proof. reflexivity. Qed.
Lemma outer_eq : Allowances.euclidean=outer.
Proof. reflexivity. Qed.
