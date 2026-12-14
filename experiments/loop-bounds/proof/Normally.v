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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord.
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

Definition plain p := forall s r t,run p s r t->viable r->r=None.
Lemma loop e p : plain p->plain (While e p).
Proof.
 intros M s. remember (clock s) as n eqn:J;revert s J.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s J r t [E H] F. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try solve [reject E].
 destruct (negb _);[|injection E as <-;reflexivity].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (Y:viable z) by (destruct z as [[]|];try exact Logic.I;reject E).
 assert (K0:good z) by (destruct z as [[]|];try contradiction;split;discriminate).
 pose proof (M _ _ _ (conj G K0) Y) as B;subst z.
 pose proof (evaluate_clock _ _ _ _ G) as K. cbn [dec_clock set_clock clock] in K. apply N.eqb_neq in Z.
 exact (IH (clock u) ltac:(lia) u eq_refl r t (conj E H) F).
Qed.
Fixpoint check p := match p with
 | Skip|Assign _ _ _ |Store _ _|StoreByte _ _|Primitive _ _ _|Call (Some (_,None)) _ _ =>true
 | Seq l q|If _ l q=>(check l && check q)%bool
 | Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>check q
 | _=>false end.
Lemma fall p : check p=true->plain p.
Proof.
 revert p. fix IH 1.
 intros p B. destruct p as [|key sh e q| | | | | |l q|e l q|e q| | |k f xs|key sh f xs q| | | | | | |];
 cbn [check] in B;try discriminate B;try apply Bool.andb_true_iff in B as [L R].
 all:try solve [apply loop,IH,B].
 all:intros s r t E V0.
 all:try solve [destruct E as [E H];rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
  repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
  injection E as U V;subst;try contradiction;reflexivity].
 - destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&A&->);exact (IH _ B _ _ _ A V0).
 - destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&J)];
   [exact (IH _ L _ _ _ Y V0)|exact (IH _ R _ _ _ J V0)].
 - destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
   destruct (negb _);[exact (IH _ L _ _ _ H V0)|exact (IH _ R _ _ _ H V0)].
 - destruct k as [[vk [h|]]|];try discriminate B.
   destruct E as [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (OPT_MMAP _ _);[|reject E]. destruct (lookup_code _ _ _) as [[p [lc ret0]]|];[|reject E].
   destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
   destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u];try solve [reject E|injection E as U T;subst;contradiction].
   destruct (negb _);[reject E|]. destruct vk as [[kind x]|];try destruct (is_valid_value _ _ _ _);
     injection E as U T;subst;try contradiction;reflexivity.
 - destruct E as [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (OPT_MMAP _ _);[|reject E]. destruct (lookup_code _ _ _) as [[p [lc ret0]]|];[|reject E].
   destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
   destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u];try solve [reject E|injection E as U T;subst;contradiction].
   destruct (_ && _)%bool;[|reject E]. destruct (evaluate (q,_)) as [z h] eqn:G.
   injection E as U T;subst z t. exact (IH _ B _ _ _ (conj G H) V0).
Qed.
