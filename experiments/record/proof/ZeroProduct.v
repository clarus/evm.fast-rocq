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
From Candidate.Round Require Import Mapped WordData Under Contract Invoke Iteration DivideCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition z : v 64 := V (W 0).
Definition pair := panSem.RStruct [z;z].
Definition quad (w:word 64) := panSem.RStruct [V w;z;z;z].
Definition zero := quad (W 0).
Definition twice := panSem.RStruct [z;z;z;z;z;z;z;z].
Definition exact_value (v0:v 64) : Result := fun v _=>v=v0.
Definition components := Comb [One;One;One;One].
Lemma carry s x a b c p h (Q:Next) (R:Result) :
 eval s a=Some z -> eval s b=Some z -> eval s c=Some z ->
 cert (set_var x pair s) p h Q R ->
 cert s (Seq (Primitive x AddCarry [a;b;c]) p) h Q R.
Proof.
 intros A B C D r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body OPT_MMAP] in E.
 rewrite A,B,C in E.
 change ((let '(r0,u):=if is_valid_value s Local x pair then (None,set_var x pair s) else (Some panSem.Error,s) in match r0 with None=>evaluate (p,u)|_=> (r0,u) end)=(r,t)) in E.
 destruct (is_valid_value _ _ _ _);[exact (D _ _ E)|injection E as U V;subst;split;[lia|exact I]].
Qed.
Ltac localize :=
 cbn [eval OPT_MMAP set_var locals set_locals];
 repeat (rewrite FLOOKUP_UPDATE;destruct (decide _);try discriminate;try contradiction).
Lemma mul64 s (w:word 64) : has da (W 0) s -> has db w s ->
 cert s (routine guestFn_mul64x64) 0 (fun _=>True) (exact_value pair).
Proof.
 intros A B. unfold has,da in A;unfold has,db in B. cbn [routine guestFn_mul64x64 body].
 do 2 (eapply let_in with (a:=z);[localize;rewrite A;reflexivity|]).
 apply Contract.dec;intros x H. destruct (operator _ _ _ _ H) as [b0 ->].
 eapply let_in with (a:=V (word_lsr w 32));[localize;rewrite B;reflexivity|].
 do 2 (eapply let_in with (a:=z);[localize;reflexivity|]).
 eapply let_in with (a:=pair);[reflexivity|].
 eapply carry;[localize;reflexivity|localize;reflexivity|reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply carry;[localize;reflexivity|localize;reflexivity|reflexivity|].
 eapply let_in with (a:=z);[localize;reflexivity|].
 eapply Contract.done with (a:=pair);[localize;reflexivity|reflexivity].
Qed.
