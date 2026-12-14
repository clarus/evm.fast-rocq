From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require stackLang.
Import stackLang(store_name(..)).
From Galette.cakeml.compiler.backend Require Import backend_common wordLang.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts clock code.
From Galette.cakeml.pancake Require loopLang panLang.
From Galette.cakeml.pancake Require Import loop_to_word.
From Galette.cakeml.pancake.semantics Require loopSem loopProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Open Scope N_scope.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
Open Scope N_scope.
From InitE.Compilation Require Import FrontendCrep FrontendLoops FrontendWords.
From Galette.cakeml.pancake.semantics Require crepSem.
From Candidate Require Import BankConcrete LoopWord.
Import wordLang.
Import code.
Fixpoint static (p : wordLang.prog 64) : bool :=
 match p with
 | MustTerminate _ | Alloc _ _ | Install _ _ _ _ _ => false
 | Seq x y | If _ _ _ x y => static x && static y
 | Loop _ x _ => static x
 | Call r _ _ h =>
    (match r with Some (_,(_, (x,_))) => static x | None => true end) &&
    (match h with Some (_, (x,_)) => static x | None => true end)
 | _ => true
 end.
Lemma static_ok (p : wordLang.prog 64) :
 static p = true -> no_alloc p /\ no_install p /\ no_mt p.
Proof.
 revert p. fix IH 1. intros p.
 destruct p; cbn [static]; try discriminate;
 try (intro; unfold no_alloc,no_install,no_mt;cbn [not_created_subprogs];
      repeat split;discriminate).
 all: try (apply IH).
 all: try (intro T;apply Bool.andb_true_iff in T as [A B];
   destruct (IH _ A) as [G [J L]]; destruct (IH _ B) as [H [K M]];
   unfold no_alloc,no_install,no_mt in *;cbn [not_created_subprogs];repeat split;assumption).
 2: exact (IH p).
 destruct o as [[u [v [p a]]]|],o1 as [[j [q [x y]]]|].
 all: intro T; apply Bool.andb_true_iff in T as [A B];
   try (destruct (IH _ A) as [G [J L]]); try (destruct (IH _ B) as [H [K M]]);
   unfold no_alloc,no_install,no_mt in *; cbn [not_created_subprogs];
   repeat split; try discriminate;assumption.
Qed.
Definition all_static (xs : list (N * (N * wordLang.prog 64))) :=
 forallb (fun x => static (snd (snd x))) xs.
Lemma static_props xs : all_static xs = true ->
 no_alloc_code (fromAList xs) /\ no_install_code (fromAList xs) /\ no_mt_code (fromAList xs).
Proof.
 unfold all_static. intros A. repeat split;intros k n p E; rewrite lookup_fromAList in E;
 apply ALOOKUP_In in E; pose proof (static_ok p (proj1 (forallb_forall _ _) A _ E)) as (G&H&J);
 assumption.
Qed.
Lemma no_meta : all_static FrontendWords.words = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma indices : ALL_DISTINCT (MAP FST FrontendWords.words) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
