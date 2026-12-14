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
From Candidate.Round Require Import Mapped Charge Progress Affine Meter MeterCall.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (A:Sample) (R:VM->N) (e:exp 64).
Definition onward (r:option (result 64)) := match r with
 | None | Some panSem.Continue => true
 | _=>false end.
Fixpoint tally (fuel:nat) e p A s :=
 match fuel with
 | O=>0
 | S n=>match eval s e with
        | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then
          if clock s=?0 then 0 else
          let '(r,u):= evaluate (p,dec_clock s) in
          A p (dec_clock s) + (if onward r then tally n e p A u else 0)
          else 0
        | _=>0 end
 end.
Definition total A : Sample := fun z s=>match z with
 | While e p=>tally (S (N.to_nat (clock s))) e p A s
 | _=>0 end.
Definition paid A e p R :=
 forall s,proper s->enabled e s->forall r t,evaluate (p,dec_clock s)=(r,t)->
 r<>Some panSem.TimeOut ->
 clock s+(if onward r then R t else 0)<=A p (dec_clock s)+R s+clock t.
Theorem adds A e p R n : (forall s,proper s->R s<=n) -> paid A e p R ->
 covers (total A) (While e p) n.
Proof.
 intros M H s r t C E K.
 specialize (M s C). unfold total;apply (N.le_trans _ (R s+tally (S (N.to_nat (clock s))) e p A s+clock t));[|lia].
 assert (F:forall fuel s,clock s<N.of_nat fuel->proper s->
          evaluate (While e p,s)=(r,t) -> clock s<=R s+tally fuel e p A s+clock t).
 { induction fuel as [|m IH]; intros u B U J;[lia|].
   rewrite evaluate_unfold in J;cbn [evaluate_body] in J. cbn [tally].
   destruct (eval u e) as [[[w]| | ]|] eqn:W;try (injection J as _ X;subst t;lia).
   destruct (negb _) eqn:T;[|injection J as _ X;subst t;lia].
   destruct (clock u=?0) eqn:Z;[injection J as X _;subst r;contradiction|].
   rewrite fix_clock_evaluate in J. destruct (evaluate (p,dec_clock u)) as [z v] eqn:L.
   assert (N:z<>Some panSem.TimeOut) by (intro Y;subst z;injection J as X _;subst r;contradiction).
   pose proof (H u U (ex_intro _ w (conj W (conj T Z))) z v L N) as V.
   pose proof (evaluate_clock _ _ _ _ L) as O. cbn [dec_clock clock set_clock] in O.
   apply N.eqb_neq in Z. rewrite Nat2N.inj_succ in B.
   destruct z as [[]|];cbn [onward] in V |- *;try (injection J as _ X;subst t;lia);
     specialize (IH v ltac:(lia) (proper_end _ _ _ _ L U) J);lia. }
 apply F;[lia|exact C|exact E].
Qed.
Definition traversed (D:Policy) A := policy (calls D) (total A).
Lemma transplant (D:Policy) m A : valid D m -> valid (traversed D A) m.
Proof. exact (fun H=>H). Qed.
Lemma priced (D:Policy) e p R n b : rank e p R n -> cost D p b ->
 covers (total (inspect D)) (While e p) (n*(1+b)).
Proof.
 intros [M H] B.
 eapply (adds _ _ _ (fun s=>R s*(1+b)));[intros;apply N.mul_le_mono_r,M;assumption|].
 intros s C G r t E K. destruct (H s C G) as [P J].
 specialize (B (dec_clock s) _ _ C E K). cbn [dec_clock clock set_clock] in B.
 destruct (onward r) eqn:Y;[specialize (J r t E ltac:(destruct r as [[]|];try discriminate Y;exact I))|];nia.
Qed.
Lemma cursor (D:Policy) e p x d b : 0<d<=hi -> touch p x -> shifts p x d -> cost D p b ->
 covers (total (inspect D)) (While e p) (slots d*(1+b)).
Proof.
 intros [P U] T S. apply (priced _ _ _ (fun s=>1+room (observed (dec_clock s) x) d)).
 split;[intros;apply room_cap,P|].
 intros s C G;split;[lia|]. intros r t E R.
 destruct (step _ _ _ _ U T S s C G _ _ E R) as [J D0].
 rewrite D0. apply N.add_lt_mono_l,room_drop;assumption.
Qed.
