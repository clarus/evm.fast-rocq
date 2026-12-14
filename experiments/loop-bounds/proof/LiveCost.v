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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population.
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

Definition paid p k := forall s r t,live p s -> evaluate (p,s)=(r,t) ->clock s<=k+clock t.
Definition named f k := forall (vs:list (v 64)) p loc ret,
 lookup_code installed f vs=Some (p,(loc,ret))->paid p k.
Definition book m := forall f k,m f=Some k->named f k.
Lemma proper_fee p k : Mapped.bound p k ->paid p k.
Proof.
 intros A s r t L E. specialize (A _ (Seen.ok _ _ L));rewrite E in A;cbn [snd] in A;lia.
Qed.
Lemma known m : Quiet.free m->book m.
Proof.
 intros M f k H vs p loc ret G s r t L E.
 destruct L as [_ [P [z [u [Y [_ D]]]]]]. rewrite E in Y;injection Y as <- <-.
 specialize (M _ _ H _ _ _ _ G _ _ _ P E D);change (clock s<=k+0+clock t) in M;lia.
Qed.
Lemma dec x sh e q k : paid q k ->paid (Dec x sh e q) k.
Proof.
 intros A s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:W;[|injection E as _ <-;lia].
 destruct (bool_decide _) eqn:T;[|injection E as _ <-;lia].
 apply bool_decide_spec in T.
 destruct (evaluate (q,_)) as [z u] eqn:G;injection E as U V0;subst r t.
 pose proof (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ W T)) as B.
 exact (A _ _ _ B G).
Qed.
Lemma seq p q k n : paid p k->paid q n->paid (Seq p q) (k+n).
Proof.
 intros A B s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,s)) as [z u] eqn:J.
 specialize (A _ _ _ (Successor.next _ _ _ _ L (Seen.lhs _ _ _)) J).
 destruct z;[injection E as _ <-;lia|].
 specialize (B _ _ _ (Successor.next _ _ _ _ L (Seen.rhs _ _ _ _ J)) E). lia.
Qed.
Lemma branch e p q k n : paid p k->paid q n->paid (If e p q) (N.max k n).
Proof.
 intros A B s r t L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try (injection E as _ <-;lia).
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as D.
 destruct (negb _);[specialize (A _ _ _ D E)|specialize (B _ _ _ D E)];lia.
Qed.
Lemma measured e p k : paid p k->forall fuel s r t,
 clock s<N.of_nat fuel->live (While e p) s->evaluate (While e p,s)=(r,t)->
 clock s<=tally fuel e p Population.single s*(1+k)+clock t.
Proof.
 intros A. induction fuel as [|fuel IH];intros s r t D L E;[lia|].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;cbn [tally].
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try (injection E as _ <-;lia).
 destruct (negb _) eqn:T;[|injection E as _ <-;lia].
 destruct (clock s=?0) eqn:Z;[injection E as _ <-;cbn [empty_locals set_locals clock];lia|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (Y:enabled e s) by (exists w;auto).
 specialize (A _ _ _ (Successor.next _ _ _ _ L (Seen.body _ _ _ Y)) G).
 pose proof (evaluate_clock _ _ _ _ G) as O. cbn [dec_clock clock set_clock] in A,O.
 apply N.eqb_neq in Z. rewrite Nat2N.inj_succ in D.
 unfold Population.single at 1. rewrite N.mul_add_distr_r.
 destruct z as [[]|];cbn [onward];try (injection E as _ <-;lia);
 specialize (IH u r t ltac:(lia) (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ Y G eq_refl)) E);lia.
Qed.
Lemma repeated e p n k : Population.times (While e p) n->paid p k->paid (While e p) (n*(1+k)).
Proof.
 intros H A s r t L E.
 eapply N.le_trans;[exact (measured e p k A (Datatypes.S (N.to_nat (clock s))) s r t ltac:(lia) L E)|].
 apply N.add_le_mono_r,N.mul_le_mono_r,H,L.
Qed.
