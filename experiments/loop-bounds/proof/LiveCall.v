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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost.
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
Implicit Types (m:Table) (k n c:N).
Import LiveCost.

Lemma lookup f k s vs p loc ret r u :
 named f k->proper s->lookup_code (code s) f vs=Some (p,(loc,ret))->
 live p (Meter.entry s loc)->evaluate (p,Meter.entry s loc)=(r,u)->
 clock s<=1+k+clock u.
Proof.
 intros M C D H G. rewrite (proj1 C) in D. specialize (M _ _ _ _ D _ _ _ H G).
 change (clock s-1<=k+clock u) in M;lia.
Qed.
Lemma after f k x sh es q c : named f k->paid q c->paid (DecCall x sh f es q) (1+k+c).
Proof.
 intros A B s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|injection E as _ <-;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:D;[|injection E as _ <-;lia].
 destruct (clock s=?0) eqn:Z;[injection E as _ <-;cbn [clock empty_locals set_locals];lia|].
 rewrite fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
 destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ L (Seen.invokeLet _ _ _ _ _ _ _ _ _ _ V0 D Z)) as H.
 pose proof (lookup _ _ _ _ _ _ _ _ _ A (Seen.ok _ _ L) D H G) as T.
 destruct z as [[| | | |v| | ]|];try (injection E as _ <-;cbn [clock empty_locals set_locals];lia).
 destruct (_ && _)%bool eqn:I0;[|injection E as _ <-;lia].
 fold (Meter.later s x v u) in E.
 destruct (evaluate (q,Meter.later s x v u)) as [z h] eqn:J. injection E as U V;subst r t.
 specialize (B _ _ _ (Successor.next _ _ _ _ L
    (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ V0 D Z G I0)) J).
 change (clock u<=c+clock h) in B. cbn [clock set_locals];lia.
Qed.
Lemma direct f n handler es : named f n -> no_handler handler ->paid (Call handler f es) (1+n).
Proof.
 intros A B s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|injection E as _ <-;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:D;[|injection E as _ <-;lia].
 destruct (clock s=?0) eqn:Z;[injection E as _ <-;cbn [clock empty_locals set_locals];lia|].
 rewrite fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
 destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ L (Seen.invoke _ _ _ _ _ _ _ _ V0 D Z)) as H.
 pose proof (lookup _ _ _ _ _ _ _ _ _ A (Seen.ok _ _ L) D H G) as T.
 destruct handler as [[vk [[id [y q]]|]]|];try contradiction;
 destruct z as [[| | | |v| | ]|];
 repeat match type of E with context[match ?j with _ => _ end]=>destruct j end;
 injection E as U V;subst;
 cbn [clock set_locals empty_locals set_kvar set_var set_global set_globals];try rewrite kvar_clock;
 cbn [clock set_locals];lia.
Qed.
Lemma handle f n vk id x es q c : named f n ->paid q c->
 paid (Call (Some (vk,Some (id,(x,q)))) f es) (1+n+c).
Proof.
 intros A B s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|injection E as _ <-;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:D;[|injection E as _ <-;lia].
 destruct (clock s=?0) eqn:Z;[injection E as _ <-;cbn [clock empty_locals set_locals];lia|].
 rewrite fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
 destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ L (Seen.invoke _ _ _ _ _ _ _ _ V0 D Z)) as H.
 pose proof (lookup _ _ _ _ _ _ _ _ _ A (Seen.ok _ _ L) D H G) as T.
 destruct z as [[| | | |v|eid v| ]|];try (injection E as _ <-;cbn [clock empty_locals set_locals];lia).
 - destruct vk as [[kind y]|];destruct (negb _);try destruct (is_valid_value _ _ _ _);
   injection E as U V;subst;try rewrite kvar_clock;cbn [clock empty_locals set_locals];lia.
 - destruct (bool_decide _) eqn:W0;[|injection E as _ <-;cbn [clock empty_locals set_locals];lia].
   destruct (FLOOKUP _ _) as [sh|] eqn:M;[|injection E as _ <-;lia].
   destruct (_ && _)%bool eqn:I0;[|injection E as _ <-;lia].
   fold (Meter.later s x v u) in E.
   specialize (B _ _ _ (Successor.next _ _ _ _ L
    (Seen.caught _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V0 D Z G W0 M I0)) E).
   change (clock u<=c+clock t) in B;lia.
Qed.
