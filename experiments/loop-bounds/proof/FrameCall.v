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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields.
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
Implicit Types (m:World) (J:World->N->Prop).

Definition returns s f vs t :=
 exists v,from s f vs (Some (panSem.Return v)) t.
Definition fails s f vs err t := from s f vs (Some (Exception exception err)) t.
Lemma regular s f args t : proper s->run (issue f args) s None t ->
 exists vs u,OPT_MMAP (eval s) args=Some vs /\ returns s f vs u /\ t=set_locals (locals s) u.
Proof.
 intros P A. destruct (direct (Some None) f args _ _ _ P A) as
 (u&z&(vs&H&F)&[(v&->&K)|(B&Z&_)]).
 - exists vs,u. split;[exact H|split;[exists v;exact F|exact (proj2 K)]].
 - subst z;contradiction.
Qed.
Lemma after s f vs t : proper s->returns s f vs t -> proper t.
Proof. intros P [v E]. exact (from_end _ _ _ _ _ P E). Qed.
Definition guarded f args k : prog 64 :=
 Call (Some (None,Some (exception,(k,issue handler [ref k])))) f args.
Lemma caught s f args k t : proper s->run (guarded f args k) s None t ->
 exists vs,OPT_MMAP (eval s) args=Some vs /\
 ((exists u,returns s f vs u /\ t=set_locals (locals s) u) \/
  (exists err u h,fails s f vs err u /\
   returns (Meter.later s k err u) handler [err] h /\
   t=set_locals (locals (Meter.later s k err u)) h)).
Proof.
 intros P [E H]. unfold guarded in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|] eqn:V;[|discriminate E].
 rewrite (proj1 P) in E. destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 exists vs. split;[reflexivity|]. destruct z as [[| | | |v|id v| ]|];try discriminate E.
 - destruct (negb _);[discriminate E|]. injection E as E. left. exists u;split;[|symmetry;exact E].
   exists v,p,loc,ret. split;[exact L|split;[split;[assumption|apply finished]|exact I]].
 - destruct (bool_decide _) eqn:I;[|discriminate E]. apply bool_decide_spec in I. subst id.
   destruct (FLOOKUP _ _);[|discriminate E]. destruct (_ && _)%bool;[|discriminate E].
   fold (Meter.later s k v u) in E.
   destruct (regular (Meter.later s k v u) handler [ref k] t (proper_end _ _ _ _ G P)
      (conj E normal)) as (w&h&A&B&T).
   assert (Y:OPT_MMAP (eval (Meter.later s k v u)) [ref k]=Some [v]).
   { cbn [OPT_MMAP eval ref Meter.later set_var set_locals locals].
     rewrite FLOOKUP_UPDATE. destruct (decide _);[reflexivity|congruence]. }
   rewrite Y in A. injection A as <-. right;exists v,u,h. split;[|auto].
   exists p,loc,ret;split;[exact L|split;[split;[exact G|split;discriminate]|exact I]].
Qed.
Lemma pass k j s v w t u : k<>j -> has k w s ->
 has k w (restore j s (set_locals (locals (Meter.later s j v t)) u)).
Proof. intros D X. apply save;[exact D|]. apply (other (set_locals (locals s) t) j k v w D X). Qed.
