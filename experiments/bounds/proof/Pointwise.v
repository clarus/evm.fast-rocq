(** Selected stages charge disjoint parts of the actual execution. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable.
Open Scope hol_string_scope.
Open Scope N_scope.

From Candidate Require Import Tight FinitePeak.
From Candidate Require Import Uniform Tight FinitePeak ParseBreak Reduced RollOption.
Section Bounds.
Context {F : Type}.
Lemma consumed (p:prog 64) (s:state 64 F) :
 clock (snd (evaluate (p,s))) <= clock s.
Proof. destruct (evaluate (p,s)) as [r u] eqn:E. exact (evaluate_clock _ _ _ _ E). Qed.
Lemma no_overlap (focus:Focus) (p:prog 64) :
 forall s:state 64 F, observe focus p s + clock (snd (evaluate (p,s))) <= clock s.
Proof.
 induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |];intros s;cbn [observe].
 all: try solve [rewrite N.add_0_l;apply consumed].
 - rewrite evaluate_unfold;cbn [evaluate_body]. destruct (eval s e) as [v|];[|cbn [snd];lia].
   destruct (bool_decide _);[|cbn [snd];lia].
   specialize (IH (set_var x v s)). unfold set_var in IH |- *. destruct (evaluate (q,_));exact IH.
 - rewrite (evaluate_unfold (Seq p q) s);cbn [evaluate_body]. rewrite fix_clock_evaluate. specialize (A s).
   destruct (evaluate (p,s)) as [[r|] u];[lia|]. specialize (B u);cbn [snd] in A;lia.
 - rewrite evaluate_unfold;cbn [evaluate_body]. destruct (eval s e) as [[[w]| | ]|];try (cbn [snd];lia).
   destruct (negb _);[apply A|apply B].
 - unfold piece. pose proof (consumed (Call k f xs) s). destruct (focus f);lia.
 - rewrite (evaluate_unfold (DecCall x sh f xs q) s);cbn [evaluate_body]. destruct (OPT_MMAP _ _) as [args|];[|cbn [snd];lia].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|cbn [snd];lia].
   destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
   rewrite fix_clock_evaluate. destruct (evaluate (a,_)) as [r u] eqn:T.
   pose proof (evaluate_clock _ _ _ _ T) as U. cbn [clock set_locals dec_clock set_clock] in U.
   assert (D:piece focus f (clock s) (clock u) + clock u<=clock s)
     by (unfold piece;destruct (focus f);lia).
   destruct r as [[| | | |v| | ]|];try (cbn [snd clock set_locals empty_locals];lia).
   destruct (_ && _)%bool;[|cbn [snd];lia].
   specialize (IH (set_var x v (set_locals (locals s) u))).
   destruct (evaluate (q,_));cbn [clock snd set_var set_locals] in IH |- *;lia.
Qed.
End Bounds.
Definition joint (s:state 64 HostMemory) k := phaseA s k + phaseB s k.
Lemma charged_once s k : joint s k <= k - 1.
Proof.
 pose proof (no_overlap target entry (set_locals FEMPTY (dec_clock (set_clock k s)))) as H.
 rewrite split_calls in H. cbn [clock set_locals dec_clock set_clock] in H.
 unfold joint,phaseA,phaseB,stage;lia.
Qed.
