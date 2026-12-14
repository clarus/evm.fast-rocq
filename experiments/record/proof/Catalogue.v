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
From Candidate.Round Require Import Mapped Charge Sweep Progress Meter Stream Quiet Ledger LedgerPrices.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Record Book := book { amounts:Table; route:Policy }.
Definition good B := valid (route B) (amounts B).
Section Pricing.
Variable rule:Scheme.
Implicit Types (D:Policy) (m:Table) (B:Book).
Definition assign B f (A:Sample) b :=
 book (freshPrice (amounts B) f b)
      (policy (fun g=>if decide (f=g) then A else calls (route B) g) none).
Lemma assign_ok B f A b ps p sh : good B ->
 FLOOKUP installed f=Some (ps,(p,sh)) -> covers A p b -> good (assign B f A b).
Proof.
 intros M E H g c V. cbn [assign amounts] in V. unfold freshPrice in V.
 destruct (decide _) as [X|X].
 - subst g. injection V as V;subst c. intros args q loc ret L. unfold lookup_code in L.
   rewrite E in L. destruct (_ && _)%bool in L;[|discriminate L]. injection L as Q U K;subst q.
   cbn [assign route calls]. destruct (decide _);[exact H|congruence].
 - specialize (M _ _ V). intros args q loc ret L.
   cbn [assign route calls]. destruct (decide _);[contradiction|apply M with args loc ret;exact L].
Qed.
Definition extend B f :=
 match amounts B f with
 | Some _=>B
 | None => match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee rule (amounts B) p with
     | Some n=>assign B f (fun _=>visits rule (amounts B) (route B) p) n
     | None=>B end
   | None=>B end end.
Theorem extend_ok B f : good B -> good (extend B f).
Proof.
 intros M. unfold extend. destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (fee rule _ _) as [b|] eqn:G;[|assumption].
 eapply assign_ok;[exact M|exact E|exact (priced rule _ _ M _ _ G)].
Qed.
Definition collect fs B := fold_left extend fs B.
Theorem collect_ok fs B : good B -> good (collect fs B).
Proof. revert B. induction fs;intros;[assumption|apply IHfs,extend_ok;assumption]. Qed.
Definition choose (keep:funname -> N -> bool) m f :=
 match m f with Some n=>if keep f n then Some n else None|None=>None end.
Definition start keep m := book (choose keep m) blank.
Theorem start_ok keep m : Quiet.free m -> good (start keep m).
Proof.
 intros M f b V. change (choose keep m f=Some b) in V;unfold choose in V.
 destruct (m f) as [n|] eqn:G;[|discriminate V]. destruct (keep f n);[|discriminate V].
 injection V as V;subst;exact (M _ _ G).
Qed.
Definition retain limit (_:funname) n := n<=?limit.
Definition build limit m fs := collect fs (start (retain limit) m).
Theorem build_ok limit m fs : Quiet.free m -> good (build limit m fs).
Proof. intros M. apply collect_ok,start_ok,M. Qed.
End Pricing.
Definition reduce fs B := book (Sweep.slim fs (amounts B)) (route B).
Theorem reduce_ok fs B : good B -> good (reduce fs B).
Proof.
 intros M. induction fs as [|x fs IH].
 - intros f b V;discriminate V.
 - intros f b. change ((if decide (x=f) then amounts B x else Sweep.slim fs (amounts B) f)=Some b->child (route B) f b).
   destruct (decide _);[subst;apply M|apply IH].
Qed.
Theorem direct rule B x n : good B -> fee rule (amounts B) x=Some n ->
 accounted rule (amounts B) (route B) x n.
Proof. intros M;exact (priced rule _ _ M x n). Qed.
