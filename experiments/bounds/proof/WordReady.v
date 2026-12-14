(** Finite clocks through pan_globals, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake Require Import panLang pan_globals.
From Galette.cakeml.pancake.semantics Require Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_globalsProof.
From Candidate Require Import Ending InitGlobals.
Open Scope hol_string_scope.
From InitE.InitE Require Import SourceDeclarations SourceSemantics Parameters.
From InitE.Guest Require Import Ast HostMemory.
From InitE.Compilation Require Import FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.cakeml.pancake.proofs Require pan_simpProof pan_structsProof.
From Candidate Require Import Reserve Simplify FlattenFields Tight Globalize.
From Candidate Require Import Prepared.
Definition expanded_m i (mem:word 64 -> panSem.word_lab 64) :=
 set_locals FEMPTY (set_memory mem (set_memaddrs (ordinaryDomain UNION free)
   (set_top_addr (n2w stackStart) (sourceInitialState i)))).
Lemma flex_global i s k o e mem :
 (forall a, ordinaryDomain a -> sourceMemory a = mem a) -> sourceBehaviour i = Terminate o e ->
 ready i s -> Minimal s entryName k o e ->
 launched (expanded_m i mem) entryName globals (SUC k) o e.
Proof.
 intros Same Term R M. pose proof (reorder _ _ _ _ _ R M) as L.
 pose proof (simplified_run (sourceInitialState i) entryName sourceDeclarations k o e eq_refl L) as J.
 assert (Hsem : semantics_decls (sourceInitialState i) entryName sourceDeclarations <> Fail).
 { rewrite source_declarations_behaviour,Term. discriminate. }
 assert (SR : pan_simpProof.state_rel (sourceInitialState i) (sourceInitialState i) FEMPTY).
 { split;[reflexivity|]. split;[auto|intros f v p a X;discriminate]. }
 pose proof (pan_simpProof.state_rel_imp_semantics_decls (sourceInitialState i)
   (sourceInitialState i) sourceDeclarations entryName
   (conj SR (conj unique_inputs (conj eq_refl (conj eq_refl Hsem))))) as H.
 rewrite H in Hsem. rewrite simplified_eq in Hsem,J.
 pose proof (flatten_fields (sourceInitialState i) entryName simplified k o e (conj Hsem (conj eq_refl (conj eq_refl eq_refl))) J) as U.
 pose proof (pan_structsProof.compile_top_semantics_decls (sourceInitialState i) entryName simplified
   (conj Hsem (conj eq_refl (conj eq_refl eq_refl)))) as V.
 cbn [sourceInitialState eshapes] in U,V. rewrite FMAP_MAP2_FEMPTY, structured_eq in U,V.
 rewrite V in Hsem.
 rewrite <- globals_eq.
 refine (globalize_clock (sourceInitialState i) (expanded_m i mem) entryName structured (n2w (8*globalsWords)) free mem FEMPTY _ _ _ _ U).
 split;[exact unique_structured|]. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. split;[reflexivity|]. split;[right;reflexivity|].
 rewrite structured_size. split;[reflexivity|]. split;[reflexivity|].
 split;[exact separate|]. split;[exact Same|]. split;[exact no_overlap|].
 split;[reflexivity|]. split;[exact only_structured|exact Hsem].
Qed.
