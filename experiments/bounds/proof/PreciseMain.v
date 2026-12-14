From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
From Candidate Require Import DecodeList MainBranches Reduced RollOption.
From Candidate Require Import PreciseDecode OutputSize.
Local Opaque installed refined.
Theorem decoder {F} : @Cost F installed (routine guestFn_decode_host_input) 15166603941.
Proof. exact (narrow_sound _ refined_ok _ _ parse_cost). Qed.
Section Bill.
Context {F : Type}.
Implicit Types (p q : prog 64).
Lemma lift p b : @Cost F installed p b -> @bill F target p b.
Proof. intros A s C. specialize (A _ C). lia. Qed.
Lemma combine p q a b : @bill F target p a -> @bill F target q b -> @bill F target (Seq p q) (a+b).
Proof.
 intros A B s C. rewrite evaluate_unfold;cbn [observe evaluate_body].
 rewrite fix_clock_evaluate. specialize (A s C).
 destruct (evaluate (p,s)) as [[r|] u] eqn:T;cbn [snd] in A.
 - cbn [snd];lia.
 - specialize (B u (same_code _ _ _ _ _ T C));lia.
Qed.
Lemma local_scope x sh e p b : @bill F target p b -> @bill F target (Dec x sh e p) b.
Proof.
 intros A s C. cbn [observe]. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [v|];[|cbn [snd];lia].
 destruct (bool_decide _);[|cbn [snd];lia].
 specialize (A (set_var x v s) C). unfold set_var in A |- *.
 destruct (evaluate (p,_)); exact A.
Qed.
Lemma alloc_scope x sh xs p b :
 refined (strlit "alloc")=Some 2 ->
 @bill F target p b -> @bill F target (DecCall x sh (strlit "alloc") xs p) (3+b).
Proof.
 intros E H. apply (tail_rule target refined);[exact refined_ok| |exact H].
 rewrite E. reflexivity.
Qed.
Lemma init f n : refined f=Some n -> @bill F target (Call (Some (None,None)) f []) (1+n).
Proof.
 intro A. apply lift. apply (call_bound installed refined);[exact refined_ok|exact A|exact I].
Qed.
Definition outside := 15166606137.
Lemma peel (x y:option N) xs ys : x::xs=y::ys -> x=y /\ xs=ys.
Proof. intro H;injection H as A B;auto. Qed.
Theorem price_main : @bill F target entry outside.
Proof.
 pose proof known as A. cbn [directNames List.map] in A.
 change directPrices with [Some 0;Some 6;Some 9;Some 9;Some 848;Some 3;Some 0;Some 6;Some 8;Some 12;Some 9;Some 12;Some 526;Some 527;Some 2;Some 15166603941] in A.
 do 14 (apply peel in A;let K:=fresh "P" in destruct A as [K A]).
 apply peel in A as [PA A]. apply peel in A as [PD A].
 cbn [entry routine guestFn_main body].
 change outside with ((1+0)+((1+6)+((1+9)+((1+9)+((1+848)+((1+3)+((1+0)+((1+6)+((1+8)+((1+12)+((1+9)+((1+12)+((1+526)+((1+527)+((3+(3+(33+((1+15166603941+82)+(3+(0+(0+82)))))))))))))))))))))).
 do 14 (apply combine;[apply init;assumption|]).
 do 2 (apply alloc_scope;[exact PA|]).
 apply combine;[apply lift;apply (zero_call _ 32);reflexivity|].
 apply local_scope,local_scope,combine.
 - apply lift. apply (handler refined);[exact refined_ok|exact PD|apply report_result].
 - apply alloc_scope;[exact PA|]. apply combine.
   + apply (direct target blank);[exact b_sound|reflexivity].
   + apply (tail_rule target blank);[exact b_sound|reflexivity|].
     apply lift,report_result.
Qed.
End Bill.
