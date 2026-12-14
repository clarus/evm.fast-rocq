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
From Candidate.Round Require Import Mapped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Lemma cost_lookup f b s args p loc ret :
 callee f b -> proper s -> lookup_code (code s) f args=Some (p,(loc,ret)) ->
 clock s <= 1+b+clock (snd (evaluate (p,set_locals loc (dec_clock s)))).
Proof.
 intros A C E. rewrite (proj1 C) in E.
 specialize (A _ _ _ _ E (set_locals loc (dec_clock s)) C).
 cbn [clock set_locals dec_clock set_clock] in A. lia.
Qed.
Ltac prepare_call f b s S C :=
 rewrite evaluate_unfold; cbn [evaluate_body];
 match goal with |- context[match ?opt with _ => _ end] =>
   destruct opt as [args|]; [|cbn [snd];lia];
   destruct (lookup_code (code s) f args) as [[p [loc ret]]|] eqn:G; [|cbn [snd];lia];
   destruct (clock s =? 0) eqn:Z; [cbn [snd clock empty_locals set_locals];lia|];
   rewrite fix_clock_evaluate;
   let B := fresh "child" in
   pose proof (cost_lookup f b s args p loc ret S C G) as B;
   destruct (evaluate (p,set_locals loc (dec_clock s))) as [res u] eqn:Er;
   cbn [snd] in B
 end.
Lemma direct f b k xs : callee f b ->
 (match k with Some (_,Some _) => False | _ => True end) ->
 bound (Call k f xs) (1+b).
Proof.
 intros H K s C. prepare_call f b s H C.
 destruct k as [[rk [handler|]]|]; try contradiction;
 repeat match goal with |- context[match ?z with _ => _ end] => destruct z end;
 cbn [snd clock set_locals set_globals set_clock set_memory set_ffi empty_locals set_var set_global dec_clock]; try rewrite kvar_clock;try lia.
 all: try (progress cbn [snd clock set_locals empty_locals]; lia).
Qed.
Lemma after f b x sh xs q c : callee f b -> bound q c ->
 bound (DecCall x sh f xs q) (1+b+c).
Proof.
 intros H K s C. prepare_call f b s H C.
 match goal with Er : evaluate (?prog,?st) = (?r,?u) |- _ =>
   pose proof (proper_end prog st r u Er C) as Hu
 end.
 repeat match goal with
 | |- context[evaluate (q,?st)] => specialize (K st Hu); destruct (evaluate (q,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var] in *; lia.
Qed.
Lemma caught f b rk id x xs q c : callee f b -> bound q c ->
 bound (Call (Some (rk,Some (id,(x,q)))) f xs) (1+b+c).
Proof.
 intros H K s C. prepare_call f b s H C.
 match goal with Er : evaluate (?prog,?st) = (?r,?u) |- _ =>
   pose proof (proper_end prog st r u Er C) as Hu
 end.
 destruct rk as [[rk rt]|]; repeat match goal with
 | |- context[evaluate (q,?st)] => specialize (K st Hu); destruct (evaluate (q,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var] in *; try rewrite kvar_clock;try lia.
 all: try (progress cbn [snd clock set_locals empty_locals]; lia).
Qed.
Lemma leaf p : (match p with
 | Skip | Assign _ _ _ | Primitive _ _ _ | Store _ _ | Store32 _ _ | StoreByte _ _
 | panLang.Break | panLang.Continue | panLang.ExtCall _ _ _ _ _ | Raise _ _
 | panLang.Return _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ | Annot _ _ => True
 | _ => False end) -> bound p 0.
Proof. intro H. apply from_cost,zero_cost;exact H. Qed.
Lemma tick : bound Tick 1.
Proof.
 intros s _. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (clock s =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia.
Qed.
Lemma as_callee f fn b : FLOOKUP installed f=binding fn ->
 bound (routine fn) b -> callee f b.
Proof.
 destruct fn;try (intros E _ args p loc ret L;unfold lookup_code in L;rewrite E in L;discriminate L).
 intros E H args p loc ret L. unfold lookup_code in L. rewrite E in L.
 unfold binding in L. destruct (_ && _)%bool in L;[|discriminate].
 injection L as A B C. subst. exact H.
Qed.
Definition freshPrice (m:Table) (f:funname) b : Table :=
 fun g => if decide (f=g) then Some b else m g.
Lemma insert m f b : menu m -> callee f b -> menu (freshPrice m f b).
Proof.
 intros H K g a. unfold freshPrice. destruct (decide _);[subst g|apply H].
 intros E;injection E as E;subst;exact K.
Qed.
Lemma empty : menu (fun _=>None).
Proof. intros f b E;discriminate E. Qed.
