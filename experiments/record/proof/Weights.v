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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Ledger Catalogue Scale Counts.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Implicit Types (D E:Policy) (m:Table) (B:Book).
Section Weights.
Variable rule:Scheme.
Definition row B f : list N :=
 match amounts B f, FLOOKUP installed f with
 | None,Some (_, (p,_))=>match fee rule (amounts B) p with
   | Some _=>sites rule (amounts B) p | None=>[] end
 | _,_=>[] end.
Definition advance B f E :=
 match amounts B f with
 | Some _=>E
 | None => match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee rule (amounts B) p with
     | Some _=>policy (fun g=>if decide (f=g) then fun _=>counts rule (amounts B) E p else calls E g) none
     | None=>E end
   | None=>E end end.
Theorem step K B f E : less K (route B) E -> safe K (row B f) ->
 less K (route (extend rule B f)) (advance B f E).
Proof.
 intros M H. unfold row in H;unfold extend,advance.
 destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:J;[|assumption].
 destruct (fee rule (amounts B) p) as [b|] eqn:G;[|assumption].
 split;[|intros;apply N.le_0_l].
 intros g q s. cbn [route Catalogue.assign calls]. destruct (decide _) as [X|X].
 - subst. apply dominated;[exact M|].
   (* The table is used through its installed entry. *)
   exact H.
 - apply (proj1 M).
Qed.

Fixpoint rows fs B :=
 match fs with
 | []=>[]
 | f::gs=> row B f :: rows gs (extend rule B f) end.
Fixpoint unit_route fs B E :=
 match fs with
 | []=>E
 | f::gs=> unit_route gs (extend rule B f) (advance B f E) end.
Definition fits K (rs:list (list N)) :=
 List.forallb (List.forallb (fun w=>w<=?K)) rs.
Theorem compare K fs B E :
 less K (route B) E -> fits K (rows fs B)=true ->
 less K (route (collect rule fs B)) (unit_route fs B E).
Proof.
 revert B E. induction fs as [|f fs IH];intros B E M H;[exact M|].
 cbn [rows fits List.forallb] in H. apply Bool.andb_true_iff in H as [X Y].
 apply IH;[apply step;[exact M|]|exact Y].
 apply List.Forall_forall. intros x I;apply N.leb_le. exact (proj1 (List.forallb_forall _ _) X x I).
Qed.
Theorem initial K fs keep m :
 fits K (rows fs (start keep m))=true ->
 less K (route (collect rule fs (start keep m))) (unit_route fs (start keep m) blank).
Proof. apply compare,Scale.quiet. Qed.
End Weights.
