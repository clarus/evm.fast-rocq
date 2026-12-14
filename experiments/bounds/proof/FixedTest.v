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
From Candidate Require Import OffsetCall.
Definition ZeroBased (price:prog 64 -> option N) (x:varname) (e:exp 64) (p:prog 64) :=
 match e,p with
 | panLang.Const w,Seq (While (Cmp Less (Var Local y) (panLang.Const bound)) q) r =>
   if decide (w=n2w 0) then if decide (x=y) then
    if w2n bound+1 <? 2^63 then
    if can_step x q (n2w 1)
    then match price q,price r with
         | Some a,Some b => Some ((((w2n bound)+1-1)/1)*(1+a)+b) | _,_ => None end
    else None else None else None else None
 | _,_ => None end.
Theorem priced_zero {F} price x sh e p b :
 (forall p n, price p=Some n -> @Cost F installed p n) ->
 ZeroBased price x e p=Some b -> @Cost F installed (Dec x sh e p) b.
Proof.
 intros P A. destruct e;try discriminate A.
 destruct p;try discriminate A. destruct p1;try discriminate A.
 destruct e;try discriminate A. destruct c;try discriminate A.
 destruct e1;try discriminate A. destruct v;try discriminate A.
 destruct e2;try discriminate A.
 cbn [ZeroBased] in A. destruct (decide _) in A;[subst w|discriminate A].
 destruct (decide _) in A;[subst|discriminate A].
 destruct (_ <? _) eqn:T in A;[|discriminate A]. apply N.ltb_lt in T.
 unfold can_step in A. destruct (motion _ _ _) as [[|]|] eqn:M in A;try discriminate A.
 destruct (price _) as [a|] eqn:L in A;[|discriminate A].
 destruct (price _) as [d|] eqn:R in A;[|discriminate A]. injection A as A;subst b.
 apply initialize. apply (after _ _ _ _ _ (((w2n w0+1-1)/1)*(1+a)) d);[|apply P;assumption].
 pose proof (line _ _ 1 _ _ _ ltac:(reflexivity) T M (P _ _ L)) as B.
 unfold low_test in B. rewrite n2w_w2n in B. exact B.
Qed.
