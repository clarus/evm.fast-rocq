From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


From Candidate Require RawBar.
Definition credit (n:N) :=
 if List.existsb (N.eqb n) [135;249;307;309;336;664;721;787] then 1 else 0.
Lemma one n : credit n <= 1.
Proof. unfold credit;destruct List.existsb;lia. Qed.
Section Rates.
Variable sz:spt N.
Context {a:N} {c F:Type}.
Implicit Types (p q:prog a) (s u:state a c F).
Definition surcharge p q :=
 match dest_case p q with
 | Some (k,d) => match lookup d sz with
   | Some l => if k <? l then 1+credit d else 0
   | _ => 0 end
 | _ => 0 end.
Fixpoint fee p :=
 match p with
 | Seq x y => fee x + fee y + surcharge x y
 | If _ _ _ x y => N.max (fee x) (fee y)
 | Loop x => fee x
 | Call (Some (x,_)) _ h =>
    N.max (fee x) (match h with Some (y,_) => fee y | _ => 0 end)
 | _ => 0 end.
Definition item (d:N) p :=
 (fee p <=? credit d) &&
 match seq_stack_alloc p with Some m =>
 match lookup d sz with Some j => m =? j | None => false end
 | None => true end.
Definition Safe s :=
 (forall d p, lookup d (code s) = Some p -> item d p = true) /\
 (forall n, FST (SND (compile_oracle s n)) = []).
Lemma next p s r u : evaluate (p,s) = (r,u) -> Safe s -> Safe u.
Proof.
 intros E (A&B).
 destruct (evaluate_code_bitmaps p s r u E) as (k&J&L&_).
 split.
 - intros n q D. rewrite L in D.
   apply RawBar.lookup_FOLDL_union_IMP in D as [D|(m&F'&D)];[eapply A;eauto|].
   apply in_map_iff in F' as (x&<-&F').
   apply In_GENLIST_iff in F' as (i&Z&->).
   change (lookup n (fromAList (FST (SND (compile_oracle s i)))) = SOME q) in D.
   rewrite B in D. discriminate.
 - intros n. rewrite J. unfold shift_seq. apply B.
Qed.
Lemma known s d p : Safe s -> lookup d (code s) = Some p -> fee p <= 1.
Proof.
 intros (A&B) E. specialize (A _ _ E).
 apply Bool.andb_true_iff in A as [L _]. apply N.leb_le in L. pose proof (one d). lia.
Qed.
Lemma checked s d (regs0:fmap N (word_loc a)) p : Safe s -> find_code d regs0 (code s) = Some p -> fee p <= 1.
Proof.
 intros A D. destruct d as [n|i];cbn [find_code] in D;[exact (known _ _ _ A D)|].
 destruct (FLOOKUP regs0 i) as [[|n m]|];try discriminate.
 destruct (m =? 0);try discriminate. exact (known _ _ _ A D).
Qed.
Lemma body_ok s d k q : Safe s -> lookup d (code s) = Some (Seq (StackAlloc k) q) ->
 fee q <= 1 /\ fee q <= credit d /\ lookup d sz = Some k.
Proof.
 intros (A&B) E. specialize (A _ _ E).
 apply Bool.andb_true_iff in A as [R L]. apply N.leb_le in R.
 cbn [fee] in R. cbn [seq_stack_alloc] in L.
 destruct (lookup d sz) as [v|];try discriminate. apply N.eqb_eq in L;subst.
 pose proof (one d). split;[lia|]. split;[lia|reflexivity].
Qed.
Lemma surcharge_paid k l d : lookup d sz = Some l -> k < l ->
 surcharge (@StackFree a k) (Call None (inl d) None) = 1+credit d.
Proof. intros E D. unfold surcharge. cbn [dest_case]. rewrite E,(proj2 (N.ltb_lt _ _) D). reflexivity. Qed.
End Rates.
