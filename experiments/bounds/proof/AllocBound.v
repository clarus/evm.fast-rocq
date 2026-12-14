From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang wordLang word_alloc
  word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require Import
  consts consts_with clock dec_clock code stack_swap.
From Candidate Require Import PermLight.
From Galette.cakeml.compiler.backend.proofs Require Import word_simpProof word_instProof word_cseProof
  word_copyProof word_unreachProof word_removeProof wordConvsProof.
From Candidate Require Import RegisterProof.
Open Scope N_scope.


From Candidate Require Import WordSimulation.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
From Candidate Require Import BankWord GuestWord Daylight.
From InitE.Compilation Require Import FrontendWords CompilerConfig.
From InitE.InitE Require Import SourceSemantics.
From InitE.Guest Require Import HostMemory.
From Candidate Require Import Tight.

From Candidate Require Import OptimClock.
Section Pointwise.
Context {c : Type}.
Implicit Types w : wordSem.state 64 c HostMemory.
Theorem optimized_word i w s k o e col ps :
 sourceBehaviour i = Terminate o e -> ready i s -> Minimal s entryName k o e ->
 valid_initial i w -> gc_fun_const_ok (gc_fun w) -> stack w = [] ->
 word_to_word.compile (backend.word_to_word_conf checkpointBackendConfig) ac FrontendWords.words = (col,ps) ->
 exists j, j <= 37*(k+1) /\ word_run (set_code (fromAList ps) w) j o e.
Proof.
 intros T R H V G S P.
 destruct (guest_word _ _ _ _ _ _ T R H V) as (j&J&r&t&E&X&Y).
 destruct V as (_&_&_&_&_&_&_&_&A&C).
 destruct (static_props _ no_meta) as (B&D&M).
 assert (K : fst (evaluate (wordLang.Call None (Some 64) [0] None,set_clock j w)) <> Some Error).
 { rewrite E. cbn [fst]. intros ->. discriminate. }
 assert (I0 : no_install_code (code w)) by (rewrite C;exact D).
 assert (A0 : no_alloc_code (code w)) by (rewrite C;exact B).
 pose proof (optimized_run _ _ _ _ _ w (set_code (fromAList ps) w) 64
    (conj P (conj G (conj D (conj B (conj I0
    (conj A0 (conj M (conj indices (conj S
    (conj eq_refl (conj A (conj eq_refl C)))))))))))) j K) as U.
 rewrite E in U. exists j. split;[exact J|]. unfold word_run.
 destruct (evaluate (wordLang.Call None (Some 64) [0] None,set_clock j (set_code (fromAList ps) w))) as [v u].
 cbn [fst snd] in U. destruct U as [-> F]. exists r,u.
 split;[reflexivity|]. split;[exact X|rewrite F;exact Y].
Qed.
End Pointwise.
