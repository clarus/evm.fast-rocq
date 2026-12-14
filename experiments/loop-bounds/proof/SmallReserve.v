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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).


(** The first coordinate bounds work settled before a call. The other
    coordinate is charged once on each actual turn of an unpaid site. *)
Definition counter xs h e p :=
 match cap xs (While e p) with
 | Some n=>Some n
 | None=>match plan e p with
   | Some c=>Some (Knowledge.reserve h c p) | None=>None end end.
(** Refuse a full-word reserve. Even a single such tariff would be
    excessive inside many nested arithmetic routines. Always propagate
    the proven transaction and frame quotas when encountered. *)
Definition affordable k n b :=
 ((n<=?2^36) && ((n*b<=?k) || (n=?11440) || (n=?2^28)))%bool.
Definition decide_fee xs k h e p b :=
 match counter xs h e p with
 | Some n=>if affordable k n b then (n*b,0) else (0,b)
 | None=>(0,b) end.
Lemma available xs h e p n s:lives xs->counter xs h e p=Some n->facts h s->
 live (While e p) s->forall fuel,tally fuel e p Population.single s<=n.
Proof.
 intros M H F L fuel. unfold counter in H. destruct (cap _ _) as [c|] eqn:C.
 - injection H as <-. exact (quota _ _ _ M C s L fuel).
 - destruct (plan _ _) as [c|] eqn:A;[|discriminate H]. injection H as <-.
   eapply N.le_trans;[|exact (reserve_ok h c p s F)].
   apply decreasing;[|exact L]. intros u U G. destruct (certified _ _ _ A u G) as [P T].
   split;[exact P|]. intros r t E O. apply (T _ _ E).
   destruct r as [[]|];try discriminate O;exact Logic.I.
Qed.
Definition diff (A R:Sample) p b := forall s,live p s -> A p s<=b+R p s.
Lemma tally_diff (A R:Sample) e p b:diff A R p b->forall fuel s,live (While e p) s->
 tally fuel e p A s<=tally fuel e p Population.single s*b+tally fuel e p R s.
Proof.
 intros H. induction fuel as [|m IH];intros s L;[reflexivity|].
 cbn [tally]. destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:E.
 assert (U:enabled e s) by (exists w;auto).
 specialize (H (dec_clock s) (Successor.next _ _ _ _ L (Seen.body _ _ _ U))).
 unfold Population.single in IH |- *. destruct (onward z) eqn:O;[|nia].
 specialize (IH u (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ U E O))). nia.
Qed.
Lemma priced xs k h e p b s (A R:Sample): lives xs->facts h s->live (While e p) s->
 diff A R p b->total A (While e p) s<=
 fst (decide_fee xs k h e p b)+total (fun q t=>snd (decide_fee xs k h e p b)+R q t) (While e p) s.
Proof.
 intros M F L H. unfold decide_fee.
 assert (B:total A (While e p) s<=total (fun q t=>b+R q t) (While e p) s).
 { pose proof (tally_diff A (fun q t=>b+R q t) e p 0 H (S (N.to_nat (clock s))) s L) as J.
   rewrite N.mul_0_r in J. exact J. }
 destruct (counter xs h e p) as [n|] eqn:C;[|exact B].
 destruct (affordable k n b);[|exact B].
 pose proof (tally_diff A R e p b H (S (N.to_nat (clock s))) s L) as Y.
 refine (N.le_trans _ _ _ Y _). apply N.add_le_mono_r,N.mul_le_mono_r. exact (available _ _ _ _ _ _ M C F L _).
Qed.
