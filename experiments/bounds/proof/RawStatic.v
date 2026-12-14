From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.cakeml.compiler.backend Require Import stackLang stack_rawcall.
From Candidate Require RawBar RemovedAll.
Open Scope N_scope.
Definition tax_here {a} index (p q:prog a) :=
 match dest_case p q with
 | None => 0
 | Some (k,d) =>
     match lookup d index with Some l => if k <? l then 1 else 0 | _ => 0 end
 end.
Fixpoint taxes {a} index (p:prog a) : N :=
 match p with
 | Seq x y => tax_here index x y + taxes index x + taxes index y
 | If _ _ _ x y => taxes index x + taxes index y
 | Loop x => taxes index x
 | Call ret _ handler =>
    (match ret with Some (x,_) => taxes index x | None => 0 end) +
    (match handler with Some (x,_) => taxes index x | None => 0 end)
 | _ => 0
 end.
Definition tax_top {a} index (p:prog a) :=
 match p with Seq x y => taxes index x + taxes index y | _ => taxes index p end.
Definition anomalous (xs:list (N * prog 64)) :=
 let index := collect_info xs LN in
 List.filter (fun x => negb (snd x =? 0)) (List.map (fun x => (fst x,tax_top index (snd x))) xs).
Definition no_alloc (x:N*prog 64) :=
 negb (fst x =? gc_stub_location) && RawBar.fixed_code (snd x).
Definition ordinary (x:N*prog 64) :=
 negb (RemovedAll.active (fst x)) || RemovedAll.regular (snd x).
Lemma no_alloc_lookup xs : forallb no_alloc xs = true ->
 forall k p, lookup k (fromAList xs) = Some p -> k <> gc_stub_location /\ RawBar.fixed_code p = true.
Proof.
 intros A k p E. rewrite lookup_fromAList in E. apply ALOOKUP_In in E.
 pose proof (proj1 (forallb_forall _ _) A _ E) as B.
 apply Bool.andb_true_iff in B as [C D]. apply Bool.negb_true_iff,N.eqb_neq in C. exact (conj C D).
Qed.
Lemma ordinary_lookup xs : forallb ordinary xs = true ->
 forall k p, lookup k (fromAList xs) = Some p -> RemovedAll.active k = true -> RemovedAll.regular p = true.
Proof.
 intros A k p E T. rewrite lookup_fromAList in E. apply ALOOKUP_In in E.
 pose proof (proj1 (forallb_forall _ _) A _ E) as B.
 unfold ordinary in B. cbn [fst snd] in B. rewrite T in B. exact B.
Qed.
