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
From Candidate.Round Require Import Mapped Charge Progress Estimate Foundation Merkle Progressive.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Definition improve (test:Table -> prog 64 -> option N) (m:Table) f :=
 match FLOOKUP installed f with
 | Some (_, (p,_)) =>
   match test m p with
   | None => m
   | Some b => if match m f with Some x => x<=?b | None => false end then m else freshPrice m f b
   end
 | None => m end.
Definition valid (test:Table -> prog 64 -> option N) :=
 forall m, menu m -> forall p b, test m p=Some b -> bound p b.
Lemma one test : valid test -> forall m f, menu m -> menu (improve test m f).
Proof.
 intros S m f A. unfold improve.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (test m p) as [b|] eqn:B;[|assumption].
 destruct (match m f with Some x => x<=?b | None => false end);[assumption|].
 apply insert;[exact A|]. intros args q loc ret L. unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as Q U K;subst. exact (S _ A _ _ B).
Qed.
Definition sweep test fs m := fold_left (improve test) fs m.
Lemma many test : valid test -> forall fs m, menu m -> menu (sweep test fs m).
Proof. intros T. induction fs;intros;[assumption|apply IHfs,one;assumption]. Qed.
Definition snapshot (fs:list funname) (m:Table) := List.combine fs (List.map m fs).
Fixpoint lookup (xs:list (funname * option N)) f : option N :=
 match xs with []=>None | (x,n)::rest=> if decide (x=f) then n else lookup rest f end.
Lemma lookup_ok fs m : menu m -> menu (lookup (snapshot fs m)).
Proof.
 intro A. induction fs as [|x fs IH].
 - exact Charge.empty.
 - intros f b. change ((if decide (x=f) then m x else lookup (snapshot fs m) f)=Some b -> callee f b).
   destruct (decide _);[subst;apply A|apply IH].
Qed.
Definition slim (fs:list funname) m := lookup (snapshot fs m).
Lemma record_menu test fs xs m ds :
 valid test -> menu m -> snapshot xs (sweep test fs m)=ds -> menu (lookup ds).
Proof. intros T M <-. apply lookup_ok,many;assumption. Qed.
Definition hashBase :=
 freshPrice (freshPrice foundation treeName merklePrice) progressiveName progressivePrice.
Lemma hashBase_ok : menu hashBase.
Proof. exact (insert _ _ _ (insert _ _ _ foundation_ok Merkle.cost) Progressive.cost). Qed.
Definition htrNames := [
 strlit "mix_in_length";strlit "pack_bytes";strlit "htr_plist_chunks";strlit "htr_pbytes";
 strlit "htr_pcontainer";strlit "htr_bytes_vector";strlit "htr_bytes_list";strlit "htr_u64_at";
 strlit "htr_withdrawal";strlit "htr_deposit";strlit "htr_wdreq";strlit "htr_cons";
 strlit "htr_bdep";strlit "htr_bexit"].
Definition keepNames := [
 strlit "alloc";strlit "heap_mark";strlit "heap_release";strlit "memcpy";
 strlit "memzero";strlit "merkleize";strlit "merkleize_progressive"]++htrNames.
Definition selected := Eval vm_compute in (List.map (sweep estimate htrNames hashBase) keepNames).
Lemma selected_ok : List.map (sweep estimate htrNames hashBase) keepNames=selected.
Proof. vm_cast_no_check (eq_refl selected). Qed.
Definition leaves := lookup (List.combine keepNames selected).
Lemma leaves_ok : menu leaves.
Proof.
 eapply (record_menu estimate htrNames keepNames hashBase);[exact estimate_sound|exact hashBase_ok|].
 unfold snapshot. rewrite selected_ok;reflexivity.
Qed.
Eval vm_compute in selected.
