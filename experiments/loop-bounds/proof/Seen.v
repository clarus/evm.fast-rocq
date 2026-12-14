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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).

(* The call and branch edges here are semantic. A body that is skipped
   by a throw, or a call whose argument evaluation fails, has no edge. *)
Inductive edge : prog 64 -> VM -> prog 64 -> VM -> Prop :=
| lhs p q s : edge (Seq p q) s p s
| rhs p q s t : evaluate (p,s)=(None,t) -> edge (Seq p q) s q t
| choice e p q s w : eval s e=Some (Val (Word w)) ->
  edge (If e p q) s (if negb (bool_decide (w=n2w 0)) then p else q) s
| scope x sh e p s v : eval s e=Some v -> sh=shape_of v ->
  edge (Dec x sh e p) s p (set_var x v s)
| body e p s : enabled e s -> edge (While e p) s p (dec_clock s)
| again e p s r u : enabled e s -> evaluate (p,dec_clock s)=(r,u) -> onward r=true ->
  edge (While e p) s (While e p) u
| invoke k f xs s args p loc ret :
  OPT_MMAP (eval s) xs=Some args ->lookup_code (code s) f args=Some (p,(loc,ret)) ->
  (clock s=?0)=false -> edge (Call k f xs) s p (Meter.entry s loc)
| invokeLet x sh f xs q s args p loc ret :
  OPT_MMAP (eval s) xs=Some args ->lookup_code (code s) f args=Some (p,(loc,ret)) ->
  (clock s=?0)=false -> edge (DecCall x sh f xs q) s p (Meter.entry s loc)
| caught k id x q f xs s args p loc ret eid v sh u :
  OPT_MMAP (eval s) xs=Some args ->lookup_code (code s) f args=Some (p,(loc,ret)) ->
  (clock s=?0)=false -> evaluate (p,Meter.entry s loc)=(Some (Exception eid v),u) ->
  (bool_decide (eid=id))=true -> FLOOKUP (eshapes s) eid=Some sh ->
  andb (bool_decide (shape_of v=sh)) (is_valid_value s Local x v)=true ->
  edge (Call (Some (k,Some (id,(x,q)))) f xs) s q (Meter.later s x v u)
| resume x sh f xs q s args p loc ret v u :
  OPT_MMAP (eval s) xs=Some args ->lookup_code (code s) f args=Some (p,(loc,ret)) ->
  (clock s=?0)=false -> evaluate (p,Meter.entry s loc)=(Some (panSem.Return v),u) ->
  andb (bool_decide (shape_of v=sh)) (bool_decide (shape_of v=ret))=true ->
  edge (DecCall x sh f xs q) s q (Meter.later s x v u).

Inductive visited : prog 64 -> VM -> Prop :=
| root i s k o e : declaredGasLimit i <= 200000000 -> ready i s ->
  coveredOutcome o -> Minimal s entryName k o e ->
  visited Reduced.entry (set_locals FEMPTY (dec_clock (set_clock k s)))
| child p s q t : visited p s -> edge p s q t -> visited q t.
Definition live p s := visited p s /\ proper s /\ exists r t,Completion.run p s r t.
Lemma start i s k o e : declaredGasLimit i <= 200000000 -> ready i s ->
  coveredOutcome o -> Minimal s entryName k o e ->
  live Reduced.entry (set_locals FEMPTY (dec_clock (set_clock k s))).
Proof.
 intros G P C M. split;[exact (root _ _ _ _ _ G P C M)|].
 split;[exact (proper_ready _ _ P)|].
 destruct M as (r&t&A&Z&F&Ev).
 rewrite evaluate_unfold in A;cbn [evaluate_body OPT_MMAP code set_clock] in A.
 rewrite (Reduced.top _ _ P) in A. cbn [clock set_clock] in A.
 destruct (k=?0);[injection A as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in A.
 destruct (evaluate (Reduced.entry,_)) as [z u] eqn:J.
 exists z,u. split;[exact J|]. split;intro Y;subst z;injection A as U V;subst;contradiction.
Qed.

Lemma sub p s q t : live p s ->edge p s q t->proper t->
 (exists r u,Completion.run q t r u) -> live q t.
Proof. intros [A _] E P H. split;[exact (child _ _ _ _ A E)|auto]. Qed.
Lemma ok p s : live p s->proper s.
Proof. exact (fun H=>proj1 (proj2 H)). Qed.
Lemma exact_run p s : live p s -> exists r u,Completion.run p s r u.
Proof. exact (fun H=>proj2 (proj2 H)). Qed.
Lemma ends p s r t : live p s->evaluate (p,s)=(r,t)->Completion.run p s r t.
Proof. intros H E. destruct (exact_run _ _ H) as (z&u&J&F). rewrite E in J. injection J as U V;subst z u;split;assumption. Qed.
