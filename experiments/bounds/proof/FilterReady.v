From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.finite_maps Require Import alist sptree.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove
  code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
  mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.
From InitE.Target Require Import ReducedTypes Configuration ReducedEncoderCases.
From InitE.InitE Require Import SubmissionModel.
From Candidate Require Import Padding LabProof Width.
Open Scope N_scope.

(** Suffices to check a local syntactic property for each compiled line.
    Lengths are those carried by the encoded lab program, including padding. *)
From InitE.Compilation Require Import CompilerConfig.
Definition target_of (i:line 64) : option (N*N) :=
 match i with
 | LabAsm (Jump (Lab n k)) _ _ _ | LabAsm (JumpCmp _ _ _ (Lab n k)) _ _ _
 | LabAsm (LocValue _ (Lab n k)) _ _ _ => Some (n,k)
 | _ => None end.
Definition resolved n (ls:list (line 64)) (i:line 64) :=
 match target_of i with
 | Some (x,y) => (y =? 0) || ((x =? n) && existsb
    (fun z => match z with Label _ j _ => (j =? y) | _ => false end) ls)
 | None => true end.
Definition local_refs (s:sec 64) :=
 let ls:=Section_lines s in forallb (resolved (Section_num s) ls) ls.
Lemma loc_target l u : line_get_labels l u -> target_of l = Some u.
Proof.
 destruct l as [| |i w bs len];try contradiction.
 destruct i as [[n k]|c r ri [n k]| |r [n k]| | |];try contradiction;
   intros [E|[]];subst;reflexivity.
Qed.
Definition remote (xs:list (sec 64)) x y := existsb
 (fun s => if x =? Section_num s then existsb
    (fun z => match z with Label _ j _ => (j =? y) | _ => false end) (Section_lines s)
    else false) xs.
Definition resolves xs (l:line 64) :=
 match target_of l with
 | None => true
 | Some (x,y) => if y =? 0 then true else remote xs x y
 end.
Definition covers (xs:list (sec 64)) :=
 forallb (fun s => forallb (resolves xs) (Section_lines s)) xs.
Lemma resolved_targets xs : covers xs = true ->
 backendProps.restrict_nonzero (get_labels xs) SUBSET (get_code_labels xs UNION labs_domain (@LN (spt N))).
Proof.
 intros A [x y] [(S&([n ls]&->&I)&(Q&(l&->&L)&M)) Y].
 pose proof (loc_target _ _ M) as T.
 unfold covers in A. apply forallb_forall with (x:=Section_ n ls) in A;[|apply IN_set;exact I].
 apply forallb_forall with (x:=l) in A;[|apply IN_set;exact L].
 unfold resolves in A. rewrite T in A. cbn [snd] in Y.
 rewrite (proj2 (N.eqb_neq _ _) Y) in A. unfold remote in A.
 apply existsb_exists in A as ([j lines]&J&E). cbn [Section_num Section_lines] in E.
 destruct (N.eqb_spec x j) as [->|];[|discriminate].
 apply existsb_exists in E as (z&Z&E). destruct z as [i h k| |];try discriminate.
 apply N.eqb_eq in E;subst h. left.
 exists (sec_get_code_labels (Section_ j lines)). split.
 - exists (Section_ j lines);split;[reflexivity|apply IN_set;exact J].
 - right. exists y. split;[reflexivity|]. exists (line_get_code_labels (Label i y k:line 64)). split.
   + exists (Label i y k). split;[reflexivity|apply IN_set;exact Z].
   + left;reflexivity.
Qed.
Definition precheck (xs:list (sec 64)) :=
 EVERY sec_ends_with_label xs &&
 EVERY sec_labels_ok xs &&
 ALL_DISTINCT (MAP Section_num xs) &&
 EVERY (ALL_DISTINCT ∘ labProps.extract_labels ∘ Section_lines) xs &&
 covers xs && EVERY (sec_ok_pre ac) xs.
Lemma static_good xs : precheck xs = true -> basic.good_code ac (@LN (spt N)) xs.
Proof.
 unfold precheck. rewrite !Bool.andb_true_iff. intros [[[[[A B] C] D] E] F].
 split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[rewrite domain_LN;apply DISJOINT_EMPTY|]. split;[apply resolved_targets;exact E|exact F].
Qed.
