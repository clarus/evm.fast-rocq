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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Lemma code_finish_child : FLOOKUP installed (strlit "finish_child")=Witness.binding guestFn_finish_child.
Proof. exact (eq_refl (Witness.binding guestFn_finish_child) <: FLOOKUP installed (strlit "finish_child")=Witness.binding guestFn_finish_child). Qed.
Definition record := strlit "rec".
Definition parent := strlit "parent".
Definition kind := strlit "kind".
Definition account := strlit "new_account_charged".
Definition mark := strlit "child_mark".
Definition frame_mark := strlit "child_mem_mark".
Definition start := strlit "out_start".
Definition size := strlit "out_size".
Definition address := strlit "contract_address".
Definition snap := strlit "csnap".
Definition actual := strlit "actual".
Definition restore :=strlit "state_restore".
Definition create := strlit "create_finish".
Definition reset :=issue restore [ref snap].
Definition catch :=Seq reset (Seq (issue refill []) (Seq (issue halt [ref err])
 (Seq (FrameStore.put ev 120 (Var Global empty)) (FrameStore.put ev 128 (lit 0))))).
Definition build :=Dec err One (lit 0)
 (Call (Some (None,Some (exception,(err,catch)))) create [ref msg;ref child]).
Definition is_create : exp 64 :=Cmp Equal (ref kind) (lit 2).
Definition prepare :=If is_create
 (Dec snap One (at_key record 96) (If (eq0 (read_child 160)) build reset)) Skip.
Definition undo := strlit "rollback_child_access".
Definition retdata := strlit "set_retdata".
Definition stack := strlit "stack_push".
Definition mk_address := strlit "address_to_u256".
Definition copy := strlit "memcpy".
Definition release := strlit "scratch_release".
Definition drop :=strlit "frame_mem_release".
Definition bump :=strlit "pc_add".
Definition empty_ptr :=strlit "empty".
Definition av :=strlit "av".
Definition set_data :=issue retdata [read_child 120;read_child 128].
Definition push k :=issue stack [RStruct [lit k;lit 0;lit 0;lit 0]].
Definition bonus :=If (nz (ref account)) (issue Reservoir.give [lit 183600]) Skip.
Definition bad_tail :=Seq bonus (Seq set_data (push 0)).
Definition good_tail :=Seq set_data (push 1).
Definition create_tail :=Seq (issue retdata [ref empty_ptr;lit 0])
 (DecCall av (Comb [One;One;One;One]) mk_address [ref address] (issue stack [ref av])).
Definition bad :=Seq (issue undo [ref child]) (Seq (issue back [ref child]) bad_tail).
Definition settle p :=If (nz (read_child 160)) bad (Seq (issue receive [ref child]) p).
Definition dest :=Op Add [FrameCode.field ev 24;ref start].
Definition copy_if :=If (nz (ref actual)) (issue copy [dest;FrameCode.field ev 144;ref actual]) Skip.
Definition copy_back :=DecCall actual One smaller [ref size;read_child 128] copy_if.
Definition branches :=If is_create
 (Dec empty_ptr One (Var Global empty) (settle create_tail))
 (Seq (settle good_tail) copy_back).
Definition exit :=Seq (issue release [ref mark]) (Seq (issue drop [ref frame_mark])
 (Seq (issue bump [lit 1]) success)).
Definition resume :=Seq branches exit.
Definition to_parent :=Seq (Assign Global ev (ref parent))
 (Seq (Assign Global cc (at_key record 8)) resume).
Definition run_child :=Seq prepare to_parent.
Definition extras p :=Dec kind One (at_key record 16)
 (Dec msg One (at_key record 40)
 (Dec account One (at_key record 64)
 (Dec mark One (at_key record 48)
 (Dec frame_mark One (at_key record 56)
 (Dec start One (at_key record 72)
 (Dec size One (at_key record 80)
 (Dec address One (at_key record 88) p))))))).
Definition body := Dec record One (Var Global cc)
 (Dec child One (Var Global ev)
 (Dec parent One (at_key record 0) (extras run_child))).
Lemma exact_body : routine guestFn_finish_child=body.
Proof. reflexivity. Qed.
