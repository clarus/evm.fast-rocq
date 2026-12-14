From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.cakeml.compiler.backend Require Import backend_common wordLang word_depth.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs backendProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_max.
From Galette.cakeml.compiler.backend.proofs Require word_depthProof.
From Candidate Require Import Rank Depth.
Open Scope N_scope.
Section Space.
Context {c F:Type}.
Implicit Types s : state 64 c F.
Definition room s :=
 forall j r u, evaluate (wordLang.Call None (Some 64) [0] None,set_clock j s) = (r,u) ->
 r <> Some Error -> exists n, stack_max u = Some n /\ n <= stack_limit u.
Theorem sufficient s xs lim :
 stack s = [] -> stack_max s = Some 1 ->
 ranked xs (code s) (state_stack_size s) lim = true ->
 0 < grade xs 64 -> 1 + space (grade xs) lim 64 <= stack_limit s ->
 room s.
Proof.
 intros S A R G L j r u E H.
 destruct (full_bound _ _ _ _ _ R G) as [v [V B]].
 pose proof (word_depthProof.max_depth_Call_NONE 64 [0] (set_clock j s) r u (code s)
   (conj E (conj H (subspt_refl _)))) as M.
 cbn [stack_max stack state_stack_size set_clock] in M. rewrite S,A,V in M.
 change (is_true (backendProps.option_le (stack_max u) (Some (MAX 1 (1+v))))) in M.
 rewrite MAX_max,N.max_r in M by lia.
 destruct (stack_max u) as [w|] eqn:U;[|discriminate].
 exists w. split;[reflexivity|]. rewrite (stack_max.evaluate_stack_limit _ _ _ _ E).
 change (w <= stack_limit s). change ((w <=? 1+v) = true) in M. apply N.leb_le in M. lia.
Qed.
End Space.
