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
From Candidate.Round Require Import Mapped Charge WordData Affine Meter FiniteWalk Projected.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition cap := strlit "cap".
Definition len := strlit "n".
Definition test := Cmp Lower (ref cap) (Op Add [Panop Mul [lit 2;ref len];lit 2]).
Definition twice := Assign Local cap (Panop Mul [ref cap;lit 2]).
Definition point s (w:word 64) := set_var cap (V (word_mul w (W 2))) (dec_clock s).
Lemma reaches s w : has cap w s -> evaluate (twice,dec_clock s)=(None,point s w).
Proof.
 intros A. unfold twice. rewrite evaluate_unfold;cbn [evaluate_body].
 assert (B:eval (dec_clock s) (Panop Mul [ref cap;lit 2])=Some (ValWord (word_mul w (n2w 2)))).
 { apply mul_eval. exists w;split;[exact A|reflexivity]. }
 rewrite B. unfold is_valid_value,lookup_kvar. cbn [dec_clock set_clock locals].
 unfold has in A. rewrite A. destruct (bool_decide _) eqn:T;[reflexivity|].
 unfold bool_decide in T;destruct (decide _) as [|F] in T;[discriminate|exfalso;apply F;reflexivity].
Qed.
Definition joined (a:VM) s :=
 FLOOKUP (locals s) len=FLOOKUP (locals a) len.
Definition stamp (a:VM) s i := i<65 /\ has cap (W (number cap a*2^i)) s.
Definition fixed a s := joined a s /\ (s=a \/ exists i,stamp a s i).
Lemma progress a s t : fixed a s -> turn test twice s t -> fixed a t /\ exists i,stamp a t i.
Proof.
 intros [L R] [G [r [E H]]].
 destruct (ReachGuard.test false _ _ _ G) as [w [v [A _]]]. change (has cap w s) in A.
 rewrite (reaches _ _ A) in E. injection E as _ U;subst t.
 assert (Y:exists i,stamp a s i).
 { destruct R as [->|R];[|assumption]. exists 0;split;[reflexivity|].
   rewrite N.pow_0_r,N.mul_1_r,(numeric _ _ _ A),id_n;exact A. }
 destruct Y as [i [I B]]. unfold has in A,B. rewrite B in A;injection A as A;subst w.
 assert (X:exists j,stamp a (point s (W (number cap a*2^i))) j).
 { unfold stamp,point,W. rewrite word_mul_n2w.
   replace (number cap a * 2^i * 2) with (number cap a*2^(N.succ i)) by (rewrite N.pow_succ_r';nia).
   destruct (N.eq_dec i 64) as [->|J].
   - exists 64;split;[reflexivity|].
     replace (n2w (number cap a * 2^64):word 64) with (n2w (number cap a * 2^N.succ 64):word 64).
     + apply WordData.local.
     + apply word_eq_w2n. rewrite !w2n_n2w. change (dimword 64) with (2^64).
       rewrite N.pow_succ_r'. rewrite N.mul_assoc,!N.Div0.mod_mul. reflexivity.
   - exists (N.succ i). split;[lia|apply WordData.local]. }
 split;[split;[|right;assumption]|assumption]. unfold joined.
 cbn [point set_var set_locals dec_clock set_clock locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[discriminate|exact L].
Qed.
Lemma goes a s t u x : fixed a s -> fixed a t -> stamp a s x -> stamp a t x ->
 turn test twice s u -> done test twice t ->
 exists v y,turn test twice t v /\ stamp a u y /\ stamp a v y.
Proof.
 intros P Q [_ S] [_ T] [H (r&E&X)] Y.
 destruct H as (b&G&K&C).
 assert (B:eval t test=Some (ValWord b)).
 { destruct P as [L _],Q as [M _]. unfold joined in *;unfold has in S,T.
   cbn [test eval ref lit OPT_MMAP] in G |- *. rewrite S,L in G. rewrite T,M;exact G. }
 assert (Z:(clock t=?0)=false).
 { unfold done in Y. rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y.
   unfold ValWord in B;rewrite B,K in Y. destruct (clock t=?0);[exfalso;apply Y|];reflexivity. }
 rewrite (reaches _ _ S) in E. injection E as _ U;subst u.
 pose proof (reaches _ _ T) as D.
 assert (V:turn test twice t (point t (W (number cap a*2^x)))).
 { split;[exists b;auto|exists None;split;[exact D|exact I]]. }
 destruct (proj2 (progress _ _ _ Q V)) as [y [L F]].
 eexists _,y;split;[exact V|].
 split;split;assumption.
Qed.
Theorem cost : Meter.finite (While test twice) 67.
Proof.
 apply (limited test twice 0 65 fixed stamp).
 - apply promote,leaf;exact I.
 - intros;split;[reflexivity|left;reflexivity].
 - exact progress.
 - intros a s x [H _];exact H.
 - exact goes.
Qed.
