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
From Candidate.Round Require Import Mapped Affine Access.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate.Round Require Import Bindings.
Implicit Types (x y:exp 64).
Lemma op_head op e x tail : needs e x -> needs (Op op (e::tail)) x.
Proof.
 intros A s H v E. cbn [eval OPT_MMAP] in E.
 destruct (eval s e) eqn:G;[exact (A _ H _ G)|discriminate E].
Qed.
Lemma shift_head sh e x y : needs e x -> needs (panLang.Shift sh e y) x.
Proof.
 intros A s H v E. cbn [eval] in E.
 destruct (eval s e) eqn:G;[exact (A _ H _ G)|discriminate E].
Qed.
Lemma zero_add x : needs (LoadByte (Op Add [x;panLang.Const (n2w 0)])) x.
Proof.
 intros s H v E. destruct (byte_read _ _ H _ E) as (w&A&B).
 apply sum_eval in A as (a&b&X&Y&->). injection Y as Y;subst.
 rewrite (proj1 WORD_ADD_0) in B. exists a;auto.
Qed.
Lemma first_decl z sh e p x : needs e x ->
 forall s v u, proper s -> evaluate (Dec z sh e p,s)=(Some (panSem.Return v),u) -> reads s x.
Proof.
 intros T s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) eqn:Q;[exact (T s H _ Q)|discriminate E].
Qed.
Definition pairName := strlit "sha256_pair".
Definition inputA := strlit "input_a".
Theorem mandatory_read s v u : proper s ->
 evaluate (routine guestFn_sha256_pair,s)=(Some (panSem.Return v),u) ->
 reads s (Var Local inputA).
Proof.
 apply first_decl. apply op_head,shift_head,zero_add.
Qed.
Lemma if_returns f xs s r t : proper s ->
 evaluate (Call (Some (None,None)) f xs,s)=(r,t) -> stays r ->
 exists args p loc ret v u,
   OPT_MMAP (eval s) xs=Some args /\
   lookup_code installed f args=Some (p,(loc,ret)) /\
   evaluate (p,set_locals loc (dec_clock s))=(Some (panSem.Return v),u) /\
   r=None /\ t=set_locals (locals s) u.
Proof.
 intros C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite (proj1 C) in E. destruct (OPT_MMAP _ _) as [args|] eqn:A;[|injection E as U V;subst;contradiction].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|injection E as U V;subst;contradiction].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:G;
  try (injection E as U V;subst;contradiction).
 destruct (negb _);[injection E as U V;subst;contradiction|].
 injection E as U V;subst. exists args,q,loc,ret,v,u. repeat split;assumption.
Qed.
Theorem pair_first x y z : touch (Call (Some (None,None)) pairName [x;y;z]) x.
Proof.
 intros s C r t E R.
 destruct (if_returns _ _ _ _ _ C E R) as (args&q&loc&ret&v&u&A&L&G&_).
 cbn [OPT_MMAP] in A.
 destruct (eval s x) as [a|] eqn:B, (eval s y) as [b|],(eval s z) as [c|];try discriminate A.
 injection A as V;subst args.
 unfold lookup_code,pairName in L. rewrite code_sha256_pair in L.
 change (binding guestFn_sha256_pair) with
 (Some ([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],
         (routine guestFn_sha256_pair,One))) in L.
 cbn beta iota in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U T;subst q loc ret.
 match type of G with evaluate (_,?st)=_ =>
   destruct (mandatory_read st v u C G) as (w&W&M) end.
 change (Some a=Some (ValWord w)) in W. injection W as W;subst a.
 exists w;auto.
Qed.
