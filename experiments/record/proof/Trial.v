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
From Candidate.Round Require Import Mapped WordData Under Progressive HeaderRange Contract Invoke Iteration Digit Quotient Correction.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition qr := strlit "qr".
Definition trial (e y:exp 64) xs := If e
 (Seq (Assign Local qhat (lit max32)) (Assign Local rhat y))
 (DecCall qr (Comb [One;One]) Quotient.name xs
 (Seq (Assign Local qhat (RField 0 (ref qr))) (Assign Local rhat (RField 1 (ref qr))))).
Lemma carry s x e b (Q:Next) (R:Result) :
 (forall v,Q (set_var x v s)) -> cert s (Assign Local x e) b Q R.
Proof.
 intros A r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|injection E as U V;subst;split;[lia|exact I]].
 destruct (is_valid_value _ _ _ _);injection E as U V;subst;split;
 [exact (N.le_add_l _ _)|apply A|lia|exact I].
Qed.
Lemma choose s e y xs : proper s -> cert s (trial e y xs) 33 (small qhat max32) any.
Proof.
 intros P;unfold trial. apply split_if.
 - intros. eapply write_local;[apply lit_ok|]. apply carry;intros.
   apply fresh;[discriminate|apply known;unfold max32;lia].
 - intros. eapply Invoke.call with (a:=32) (b:=0);[apply aim;assumption|].
   intros v t (w&z&->&B).
   eapply (write_local _ _ _ (V w)).
   + cbn [eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);[reflexivity|contradiction].
   + apply carry;intros v.
     exists w;split;[|assumption].
     apply after_scope;[discriminate|apply fresh_scope;[discriminate|apply WordData.local]].
Qed.
Lemma pair e y xs a x z l q b :
 under (small lim l) q b ->
 under (small lim l)
 (Seq (trial e y xs) (Dec again One (lit 1)
 (Seq (While reduce (adjust a x z)) q))) (33+(radix+b)).
Proof.
 intros A.
 eapply (sequence _ (fun s=>small qhat max32 s /\ small lim l s)).
 - intros s P _;exact (pay _ _ _ _ _ (choose _ _ _ _ P)).
 - intros s t P N E. split;[exact (proj2 (choose s e y xs P _ _ E))|].
   eapply keep;[|exact N|exact E|exact I]. reflexivity.
 - eapply (define_under _ (fun s=>small qhat max32 s /\ small lim l s)).
   + intros s v [H N] _. split;apply fresh;[discriminate|assumption|discriminate|assumption].
   + eapply (sequence _ (small lim l));[| |exact A].
     * intros s P [H N]. exact (Correction.limited max32 a x z s P H).
     * intros s t _ [_ N] E. eapply keep;[|exact N|exact E|exact I]. reflexivity.
Qed.
