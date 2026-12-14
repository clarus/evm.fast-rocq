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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow ScratchForty HeapFlow HeapTest Protected Falls Octets Meter Ledger Syntax CheckedLoop DeleteFrame DeletePaths.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma local x sh e p : Falls.plain p -> Falls.plain (Dec x sh e p).
Proof.
 intros A s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|drop_error E]. destruct (bool_decide _);[|drop_error E].
 destruct (evaluate (p,_)) as [z u] eqn:F;injection E as R T;subst z t.
 exact (A _ _ _ F H).
Qed.
Lemma store x y : Falls.plain (Store x y).
Proof.
 intros s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s x) as [[[w]| | ]|],(eval s y) as [v|];try drop_error E.
 destruct (mem_stores _ _ _ _) as [m|];[injection E as R T;subst;reflexivity|drop_error E].
Qed.
Lemma notify f xs : Falls.plain (Call (Some (None,None)) f xs).
Proof.
 intros s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|]; [|drop_error E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E].
 destruct (clock s =? 0); [drop_error E|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
 destruct (negb _);[drop_error E|]. injection E as R T;subst;reflexivity.
Qed.
Ltac plain :=
 first [apply Falls.assign|apply Falls.after|apply store|apply notify|apply Falls.skip|
        apply Falls.choose;plain|apply Falls.seq;plain|apply Falls.dec;plain|apply local;plain].
Definition weight s := if Credits.value false go s=?0 then 0 else 1+height s.
Definition step p := Seq (Assign Local go (lit 0)) p.
Lemma progress p : proceeds p ->Falls.plain p->rank (nz go) (step p) weight 777623951.
Proof.
 intros A B;split.
 - intros s P. pose proof (bounded s). unfold weight. destruct (_=?_);lia.
 - intros s P G. destruct (Octets.live _ _ G) as [w [X Y]].
   unfold weight at 1. rewrite (value_has false _ _ _ X).
   change (ReachGuard.index false w) with (w2n w). rewrite (proj2 (N.eqb_neq (w2n w) 0) ltac:(lia)).
   split;[lia|]. intros r t E R.
   assert (U:r=None) by (apply (Falls.seq _ _ (Falls.assign _ _) B _ _ _ E);
     destruct r as [[]|];try contradiction;exact I).
   subst r. destruct (AtZero.join _ _ _ _ E) as [u [J F]].
   pose proof (DigitFlow.assigned _ _ _ _ _ (lit_ok _ _) J) as K;subst u.
   set (m:=set_var go (V (W 0)) (dec_clock s)) in *.
   unfold weight. rewrite (value_has false _ _ _ X).
   change (ReachGuard.index false w) with (w2n w). rewrite (proj2 (N.eqb_neq (w2n w) 0) ltac:(lia)).
   destruct (A m t P (WordData.local _ _ _) F) as [Z|Z].
   + unfold stopped in Z. rewrite (value_has false _ _ _ Z).
     change (0<1+height s);lia.
   + change (height t<height s) in Z. destruct (_=?_);lia.
Qed.
Definition bodyTail := match routine guestFn__mpt_delete_node_body with
 |Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ (Seq _ q)) _)))=>q
 | _=>Skip end.
Theorem checked : rank (nz go) (step bodyTail) weight 777623951.
Proof.
 apply progress;cbn [bodyTail routine guestFn__mpt_delete_node_body body].
 - DeletePaths.derive.
 - plain.
Qed.
Definition refined := CheckedLoop.extra branches _ _ _ _ checked.
Eval vm_compute in (turns refined (nz go) (step bodyTail) 0).
