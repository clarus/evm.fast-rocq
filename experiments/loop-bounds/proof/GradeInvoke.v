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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).

Definition invoked J name xs l :=
 forall s vs,OPT_MMAP (eval s) xs=Some vs->callee J name vs l.
Lemma binding J tgt name xs j sh p l a mid final :
 invoked J name xs a->onward_level l a=Some mid->
 ensures J tgt p mid final->ensures J tgt (DecCall j sh name xs p) l final.
Proof.
 intros M A B s k r t P I E.
 destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&V0&F)&H).
 pose proof (Grade.call _ _ _ _ _ _ _ _ _ _ (M _ _ V0) A P I F) as N.
 destruct H as [(v&h&->&_&K&->)|(Z&->&->)].
 - exact (B (Meter.later s j v u) k _ _ (from_end _ _ _ _ _ P F) N K).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
Definition target (dst:option (option (varkind*varname))) :=
 match dst with
 | None => true
 | Some None | Some (Some (Local,_))=>true
 | _=>false end.
Definition finish (dst:option (option (varkind*varname))) tgt mid :=
 match dst with
 | None=>if can_weaken mid tgt then Some Closed else None
 | Some _=>Some mid end.
Lemma direct J tgt name xs dst l a mid final :
 invoked J name xs a->onward_level l a=Some mid->
 target dst=true->finish dst tgt mid=Some final->
 ensures J tgt (Unpack.syntax dst name xs) l final.
Proof.
 intros M A X K s k r t P I E.
 destruct (Unpack.direct dst _ _ _ _ _ P E) as (u&z&(vs&V0&F)&H).
 pose proof (Grade.call _ _ _ _ _ _ _ _ _ _ (M _ _ V0) A P I F) as N.
 destruct H as [(v&->&G)|(Z&->&->)].
 - destruct dst as [[[kind j]|]|];cbn [finish] in K.
   + destruct kind;[|discriminate X]. injection K as <-. destruct G as [-> ->]. exact N.
   + injection K as <-. destruct G as [-> ->]. exact N.
   + destruct (can_weaken _ _) eqn:T;[|discriminate K]. destruct G as [-> ->].
     exact (imply _ _ _ _ _ T N).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
Lemma loop J tgt e p l mid :
 ensures J tgt p l mid ->can_weaken mid l=true ->ensures J tgt (While e p) l l.
Proof.
 intros M W0 s k r t P I [E H]. remember (clock s) as n eqn:J0. revert s J0 P I E.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s J0 P I E. pose proof E as F.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:V0;try reject E.
 destruct (negb _) eqn:T;[|injection E as U V1;subst;exact I].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (Y:good z) by (eapply body_ok;[exact F|exact H|exists w;auto|exact G]).
 pose proof (M (dec_clock s) k _ _ P I (conj G Y)) as B.
 pose proof (evaluate_clock _ _ _ _ G) as D. cbn [dec_clock clock set_clock] in D. apply N.eqb_neq in Z.
 destruct z as [[]|];try contradiction;try (injection E as U V1;subst r t;exact B).
 exact (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ G P) (imply _ _ _ _ _ W0 B) E).
Qed.
