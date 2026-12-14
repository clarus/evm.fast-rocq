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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData Cyclic Volume WalkCost HeaderReturn RlpHeader ReadFrame ValidateList BlockCode Measured ItemTotal CountWalk.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition countTicks := 36+68*width.
Lemma unset s :
 (forall base,~has ptr base s) ->
 clock s<=1+clock (snd (evaluate (While more step,s))).
Proof.
 intros P. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s more) as [[[w]| | ]|];try (cbn [snd];lia).
 destruct (negb _);[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock empty_locals set_locals];lia|].
 rewrite fix_clock_evaluate. rewrite evaluate_unfold.
 cbn [step evaluate_body OPT_MMAP eval ref locals dec_clock set_clock].
 unfold has in P.
 destruct (FLOOKUP (locals s) ptr) as [[[base]| | ]|] eqn:E.
 { exfalso;exact (P base eq_refl). }
 all: destruct (FLOOKUP (locals s) off) as [v|];change (clock s<=1+(clock s-1));lia.
Qed.
Lemma counter s : proper s -> has off (W 0) s ->
 clock s<=countTicks+clock (snd (evaluate (While more step,s))).
Proof.
 intros C I. destruct (FLOOKUP (locals s) len) as [[[n]| | ]|] eqn:N.
 { destruct (FLOOKUP (locals s) ptr) as [[[base]| | ]|] eqn:P.
   { eapply N.le_trans.
     - apply (initial base (w2n n));[apply word_span|].
       split;[exact C|]. split;[exact P|]. rewrite id_n. split;[exact N|]. split;[exact I|lia].
     - apply N.add_le_mono_r. unfold list_ticks,countTicks. pose proof (Volume.limit base (w2n n));lia. }
   all: eapply N.le_trans;[apply unset;intros w D;unfold has in D;rewrite P in D;discriminate D|];
     apply N.add_le_mono_r;unfold countTicks;lia. }
 all: rewrite evaluate_unfold;cbn [evaluate_body eval ref more];unfold has in I;rewrite I,N;
   cbn [V ValWord snd];lia.
Qed.
Lemma count_bound : bound (routine guestFn_rlp_list_count) countTicks.
Proof.
 cbn [routine guestFn_rlp_list_count body]. apply Mapped.bind.
 intros s C. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (Seq _ _,?st)] =>
   pose proof (counter st C (local _ _ _)) as K end.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 unfold more,step,off,len,ptr,count,total,ItemTotal.name,ref,lit in K.
 destruct (evaluate (While _ _,_)) as [[v|] t] eqn:E.
 - exact K.
 - rewrite evaluate_unfold. cbn [evaluate_body].
   destruct (eval _ _);[destruct (_ <=? _)|];exact K.
Qed.
Theorem priced_count : callee (strlit "rlp_list_count") countTicks.
Proof. exact (as_callee _ _ _ code_rlp_list_count count_bound). Qed.
Example decimal : countTicks=2115137139140.
Proof. reflexivity. Qed.
