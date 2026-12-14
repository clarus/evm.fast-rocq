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
From Candidate.Round Require Import Mapped Charge Progress Affine Access.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (x y z:exp 64).
Lemma nested s x y z w :
 eval s (Op Add [x;y;z])=Some (ValWord w) <->
 eval s (Op Add [x;Op Add [y;z]])=Some (ValWord w).
Proof.
 cbn [eval OPT_MMAP]. destruct (eval s x) as [[[u1]| | ]|],
 (eval s y) as [[[u2]| | ]|],(eval s z) as [[[u3]| | ]|];try reflexivity.
 change (Some (ValWord (word_add u1 (word_add u2 (word_add u3 (n2w 0)))))=Some (ValWord w) <->
   Some (ValWord (word_add u1 (word_add (word_add u2 (word_add u3 (n2w 0))) (n2w 0))))=Some (ValWord w)).
 rewrite !(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma shifts3 p x y z d f g : shifts p x d -> shifts p y f -> shifts p z g ->
 shifts p (Op Add [x;y;z]) (d+(f+g)).
Proof.
 intros A B C s w H r t E R.
 apply nested in H. apply nested. exact (sum_shifts _ _ _ _ _ A (sum_shifts _ _ _ _ _ B C) _ _ H _ _ E R).
Qed.
Definition offset a i k h := Op Add [ref a;Panop Mul [ref i;lit k];panLang.Const h].
Lemma fixed_offset p a i k h : motion unitUp a p=Some false -> motion unitUp i p=Some true ->
 shifts p (offset a i k h) k.
Proof.
 intros A I. pose proof (shifts3 _ _ _ _ _ _ _ (fixed_var _ _ A)
 (mul_shifts _ _ _ k (shift_var _ _ 1 I)) (fixed_lit _ h)) as K.
 rewrite N.add_0_l,N.add_0_r,N.mul_1_l in K;exact K.
Qed.
Lemma stride e p a i k h b : 0<k<=hi -> touch p (offset a i k h) ->
 motion unitUp a p=Some false -> motion unitUp i p=Some true -> bound p b ->
 bound (While e p) (slots k*(1+b)).
Proof.
 intros L A X I. apply (affine _ _ _ _ _ L A (fixed_offset _ _ _ _ _ X I)).
Qed.
