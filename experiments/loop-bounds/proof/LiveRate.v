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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Implicit Types (m:Table) (k n c:N).
Import LiveCost.

Definition admissible (fee:Table->prog 64->option N) :=
 forall m,book m->forall p k,fee m p=Some k->paid p k.
Lemma quota xs e p k n : lives xs->Allowances.allowance xs e p k=Some n->times (While e p) n.
Proof.
 intros M H. unfold Allowances.allowance in H. destruct (Ledger.turns _ _ _ _) as [c|] eqn:U.
 - injection H as H;subst c. destruct (Ledger.evidence _ _ _ _ _ U) as [R E].
   exact (Population.ranked _ _ _ _ E).
 - exact (Population.quota _ _ _ M H).
Qed.
Theorem priced sites : lives sites->admissible (LocalRate.fee sites).
Proof.
 intros S m M. fix IH 1. intros p b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f args|x sh f args q| | | | | | |];cbn [LocalRate.fee] in E.
 all: try solve [injection E as E;subst;apply LiveCost.proper_fee,Charge.leaf;exact I].
 - apply LiveCost.dec;apply IH,E.
 - destruct (LocalRate.fee sites m p) as [a|] eqn:A,(LocalRate.fee sites m q) as [c|] eqn:B;
   inversion E; subst. apply LiveCost.seq;apply IH;assumption.
 - destruct (LocalRate.fee sites m p) as [a|] eqn:A,(LocalRate.fee sites m q) as [c|] eqn:B;
   inversion E; subst. apply LiveCost.branch;apply IH;assumption.
 - destruct (LocalRate.fee sites m q) as [a|] eqn:V;[|discriminate E].
   destruct (Allowances.allowance sites e q a) as [n|] eqn:K;[|discriminate E]. injection E as E;subst b.
   apply LiveCost.repeated;[exact (quota _ _ _ _ _ S K)|apply IH,V].
 - destruct k as [[dest [[id [y q]]|]]|];destruct (m f) as [a|] eqn:G;try discriminate E.
   + destruct dest as [[vk z]|];destruct (LocalRate.fee sites m q) as [c|] eqn:K;try discriminate E;
     injection E as E;subst; eapply LiveCall.handle;[exact (M _ _ G)|apply IH,K|exact (M _ _ G)|apply IH,K].
   + destruct dest as [[vk z]|];injection E as E;subst;eapply LiveCall.direct;[exact (M _ _ G)|exact I|exact (M _ _ G)|exact I].
   + injection E as E;subst;eapply LiveCall.direct;[exact (M _ _ G)|exact I].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (LocalRate.fee sites m q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply LiveCall.after;[exact (M _ _ G)|apply IH,A].
 - injection E as E;subst. exact (proper_fee _ _ Charge.tick).
Qed.
Lemma add m f k : book m->named f k->book (freshPrice m f k).
Proof.
 intros H K g a. unfold freshPrice. destruct (decide _);[subst g|apply H].
 intros E;injection E as E;subst;exact K.
Qed.
Lemma one test : admissible test -> forall m f, book m -> book (Sweep.improve test m f).
Proof.
 intros S m f A. unfold Sweep.improve.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (test m p) as [b|] eqn:B;[|assumption].
 destruct (match m f with Some x => x<=?b | None => false end);[assumption|].
 apply add;[exact A|]. intros args q loc ret L. unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as Q U K;subst. exact (S _ A _ _ B).
Qed.
Lemma many test : admissible test -> forall fs m, book m -> book (sweep test fs m).
Proof. intros T. induction fs;intros;[assumption|apply IHfs,one;assumption]. Qed.
Lemma lookup_ok fs m : book m -> book (Sweep.lookup (snapshot fs m)).
Proof.
 intro A. induction fs as [|x fs IH].
 - intros f b E;change (None=Some b) in E;discriminate E.
 - intros f b. change ((if decide (x=f) then m x else Sweep.lookup (snapshot fs m) f)=Some b -> named f b).
   destruct (decide _);[subst;apply A|apply IH].
Qed.
Theorem menu test fs names m ds :
 admissible test->book m->snapshot names (sweep test fs m)=ds->book (Sweep.lookup ds).
Proof. intros T M <-. apply lookup_ok,many;assumption. Qed.
