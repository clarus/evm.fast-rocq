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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Ledger Catalogue Counts Weights Four Classes.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Implicit Types (D E F G H:Policy) (m:Table) (B:Book).
Section Groups.
Variable rule:Scheme.
Definition advance (select:N->N) B f E :=
 match amounts B f with
 | Some _=>E
 | None => match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee rule (amounts B) p with
     | Some _=>policy (fun g=>if decide (f=g) then fun _=>Classes.counts rule select (amounts B) E p else calls E g) none
     | None=>E end
   | None=>E end end.

Theorem step B f E F G H : Four.less (route B) E F G H -> Classes.safe (Weights.row rule B f) ->
 Four.less (route (extend rule B f)) (advance frameWeight B f E) (advance txWeight B f F)
 (advance large B f G) (advance small B f H).
Proof.
 intros M A. unfold Weights.row in A;unfold extend,advance.
 destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:J;[|assumption].
 destruct (fee rule (amounts B) p) as [b|] eqn:V;[|assumption].
 split;[|intros;apply N.le_0_l].
 intros g q s. cbn [route Catalogue.assign calls]. destruct (decide _) as [X|X].
 - subst. apply Classes.dominated;[exact M|exact A].
 - apply (proj1 M).
Qed.
Fixpoint grouped (select:N->N) fs B E :=
 match fs with
 | []=>E
 | f::gs=> grouped select gs (extend rule B f) (advance select B f E) end.
Definition fits (rs:list (list N)) :=
 List.forallb (List.forallb (fun n=>n<=?Four.mix (frameWeight n) (txWeight n) (large n) (small n))) rs.
Theorem compare fs B E F G H :
 Four.less (route B) E F G H -> fits (Weights.rows rule fs B)=true ->
 Four.less (route (collect rule fs B)) (grouped frameWeight fs B E) (grouped txWeight fs B F)
 (grouped large fs B G) (grouped small fs B H).
Proof.
 revert B E F G H. induction fs as [|f fs IH];intros B E F G H M A;[exact M|].
 cbn [Weights.rows fits List.forallb] in A. apply Bool.andb_true_iff in A as [X Y].
 apply IH;[apply step;[exact M|]|exact Y].
 apply List.Forall_forall. intros x I;apply N.leb_le. exact (proj1 (List.forallb_forall _ _) X x I).
Qed.
Theorem initial fs keep m :
 fits (Weights.rows rule fs (start keep m))=true ->
 Four.less (route (collect rule fs (start keep m)))
 (grouped frameWeight fs (start keep m) blank) (grouped txWeight fs (start keep m) blank)
 (grouped large fs (start keep m) blank) (grouped small fs (start keep m) blank).
Proof. apply compare,Four.quiet. Qed.
End Groups.
