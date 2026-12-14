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
From Candidate.Round Require Import Mapped WordData Access Octets Cyclic FiniteWalk Link LinkInverse.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (m:bool) (w z b:word 64).
Definition locked m (a:VM) s :=
 proper s /\ memory s=memory a /\ be s=be a /\ structs s=structs a /\
 FLOOKUP (locals s) nodes=FLOOKUP (locals a) nodes /\
 FLOOKUP (locals s) key=FLOOKUP (locals a) key /\
 FLOOKUP (locals s) (lastKey m)=FLOOKUP (locals a) (lastKey m).
Definition stamp m (a:VM) s x :=
 x<width /\ Link.valid m s /\ FLOOKUP (locals s) n=Some (Val (memory a (W (lo+x)))).
Definition arrive m s b w z := close s (edge (middle m s b w) z).
Ltac lookup_local :=
 cbn [arrive close middle edge start set_var set_locals dec_clock set_clock locals];
 rewrite ?FLOOKUP_pan_res_var_thm;
 repeat rewrite FLOOKUP_UPDATE;
 repeat (destruct (decide _); try discriminate;try contradiction).
Lemma constant m a s b w z :
 locked m a s -> locked m a (arrive m s b w z).
Proof.
 intros [P [M [B [S [N [K L]]]]]]. destruct m;split;[exact P| |exact P|];
 split;[exact M| |exact M|];split;[exact B| |exact B|];split;[exact S| |exact S|];
 split;[|split| |split];lookup_local;assumption.
Qed.
Lemma remember_parent m s b w z : Link.valid m (arrive m s b w z).
Proof.
 intros ->.
 unfold is_valid_value,lookup_kvar. lookup_local.
 unfold bool_decide;destruct (decide _) as [|F];[reflexivity|exfalso;apply F;reflexivity].
Qed.
Lemma arrived m s b w z : has n z (arrive m s b w z).
Proof.
 unfold has. destruct m;lookup_local;reflexivity.
Qed.
Lemma narrow m a s w b z : locked m a s -> arc m s w b z ->
 exists x,stamp m a (arrive m s b w z) x.
Proof.
 intros [P [M _]] [_ [_ (v&F&G)]].
 destruct (Access.load _ _ _ G) as [y [_ [A C]]].
 assert (Q:memaddrs s y) by (destruct m;exact A).
 assert (K:V z=Val (memory s y)) by (destruct m;exact C).
 pose proof (word_mapped _ _ P Q) as [D U].
 exists (w2n y-lo). split;[unfold width;lia|]. split;[apply remember_parent|].
 replace (lo+(w2n y-lo)) with (w2n y) by lia. rewrite id_n,<- M,<- K. apply arrived.
Qed.
Lemma successor m a s t : locked m a s -> hit m s t -> locked m a t /\ exists x,stamp m a t x.
Proof.
 intros P A. destruct (live _ _ (proj1 A)) as [w [W _]].
 destruct (LinkInverse.shape _ _ _ _ W A) as [b [z [F ->]]].
 split;[apply constant;exact P|apply narrow;assumption].
Qed.
