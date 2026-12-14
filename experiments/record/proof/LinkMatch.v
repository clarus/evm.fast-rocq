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
From Candidate.Round Require Import Mapped WordData Access Octets Cyclic FiniteWalk Link LinkInverse LinkFrame.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (m:bool) (w z b:word 64).
Definition equal s t x := FLOOKUP (locals s) x=FLOOKUP (locals t) x.
Definition common s t := memory s=memory t /\ memaddrs s=memaddrs t /\ be s=be t /\ structs s=structs t.
Lemma agreement m a s t : locked m a s -> locked m a t ->
 common s t /\ equal s t nodes /\ equal s t key /\ equal s t (lastKey m).
Proof.
 intros [[P D] [M [B [S [N [K L]]]]]] [[Q E] [U [C [T [Y [Z F]]]]]].
 unfold common,equal;repeat split;congruence.
Qed.
Lemma node s t d : common s t -> equal s t nodes -> equal s t n ->
 eval s (get d)=eval t (get d).
Proof.
 intros (M&D&B&S) A C. unfold equal in A,C.
 cbn [get slot eval OPT_MMAP ref lit]. rewrite A,C,M,D,S;reflexivity.
Qed.
Lemma limit m s t : equal s t bit -> equal s t (lastKey m) ->
 eval s (check m)=eval t (check m).
Proof.
 unfold equal;intros A B;cbn [check eval ref]. rewrite A,B;reflexivity.
Qed.
Lemma computation s t : common s t -> equal s t key -> equal s t bit ->
 eval s direction=eval t direction.
Proof.
 intros (M&D&B&S) A C. unfold equal in A,C.
 cbn [direction eval OPT_MMAP ref lit]. rewrite A,C,M,D,B;reflexivity.
Qed.
Lemma freeze m s t w b : common s t -> common (middle m s b w) (middle m t b w).
Proof. destruct m;auto. Qed.
Lemma shadow m s t w b x : equal s t x -> equal (middle m s b w) (middle m t b w) x.
Proof.
 unfold equal;intros X. destruct m;cbn [middle start set_var set_locals dec_clock set_clock locals];
 repeat rewrite FLOOKUP_UPDATE;rewrite X;reflexivity.
Qed.
Lemma typed m s t w b : equal (middle m s b w) (middle m t b w) bit.
Proof.
 unfold equal;destruct m;cbn [middle start set_var set_locals dec_clock set_clock locals];
 repeat rewrite FLOOKUP_UPDATE;repeat (destruct (decide _);try contradiction);reflexivity.
Qed.
Lemma copy m a s t w b z :
 locked m a s -> locked m a t -> has n w s -> has n w t -> arc m s w b z -> arc m t w b z.
Proof.
 intros A B U V [G [[l [L R]] [v [D C]]]].
 destruct (agreement _ _ _ _ A B) as [P [H [J K]]].
 assert (E:equal s t n) by (unfold equal,has in *;congruence).
 split.
 - unfold gives. rewrite <- (node (dec_clock s) (dec_clock t) 24 P H E);exact G.
 - split.
   + exists l;split;[|assumption]. unfold gives.
     rewrite <- (limit m (start s b) (start t b) (typed false s t w b) (shadow false s t w b _ K));exact L.
   + exists v. unfold gives. pose proof (freeze m s t w b P) as Y.
     rewrite <- (computation _ _ Y (shadow m s t w b _ J) (typed m s t w b)),
             <- (node _ _ _ Y (shadow m s t w b _ H) (shadow m s t w b _ E)).
     split;assumption.
Qed.
Lemma live_again m s t w :
 has n w s -> has n w t -> enabled guard s -> done guard (trace m) t -> enabled guard t.
Proof.
 intros A B [v [E [V K]]] T.
 assert (F:eval t guard=Some (ValWord v)).
 { unfold has in A,B. cbn [guard nz eval ref lit] in E |- *. rewrite A in E;rewrite B;exact E. }
 exists v;split;[exact F|split;[assumption|]].
 unfold done in T. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 unfold ValWord in F. rewrite F,V in T. destruct (clock t=?0);[exfalso;apply T|];reflexivity.
Qed.
