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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).

Definition ev := strlit "ev".
Definition cc := strlit "cur_cont".
Definition go := strlit "go".
Definition done := strlit "done".
Definition pc := strlit "pc".
Definition exception := strlit "EvmErr".
Definition handler := strlit "frame_exception".
Definition op := strlit "op_dispatch".
Definition epi := strlit "frame_epilogue".
Definition finish := strlit "finish_child".
Definition field g n := panLang.Load One (Op Add [Var Global g;lit n]) : exp 64.
Definition nz e := Cmp NotEqual e (lit 0) : exp 64.
Definition eq0 e := Cmp Equal e (lit 0) : exp 64.
Definition set k v := Assign Local k (lit v) : prog 64.
Definition issue f args := Call (Some (None,None)) f args : prog 64.
Definition attempt f args k :=
 Dec k One (lit 0) (Call (Some (None,Some (exception,(k,issue handler [ref k])))) f args).
Definition dispatch := attempt op [LoadByte (Op Add [field ev 48;ref pc])] (strlit "err").
Definition signal := set done 1.
Definition by_pc := Dec pc One (field ev 0)
 (If (Cmp NotLower (ref pc) (field ev 56)) signal dispatch).
Definition classify := If (nz (field cc 32)) signal
 (If (eq0 (field ev 104)) signal by_pc).
Definition stop :=
 Seq (Assign Global ev (field cc 0))
 (Seq (Assign Global cc (field cc 8)) (set go 0)).
Definition pop := attempt finish [] (strlit "err2").
Definition finalize := Seq Skip (Seq (issue epi []) (If (eq0 (field cc 16)) stop pop)).
Definition step := Dec done One (lit 0) (Seq classify (If (nz (ref done)) finalize Skip)).
Definition guard := nz (ref go).
Definition loop := While guard step.
Theorem certified : Allowances.frames=loop.
Proof. reflexivity. Qed.
Theorem actual_code : routine guestFn_run_frames =
 Dec go One (lit 1) (Seq loop (panLang.Return (lit 0))).
Proof. reflexivity. Qed.
