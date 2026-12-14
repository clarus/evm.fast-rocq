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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import asm panLang.
Implicit Types (i j k n:N).

Definition ticket p n : list instance := [(p,n)].
Lemma single e p n : cap (ticket (While e p) n) (While e p)=Some n.
Proof. unfold ticket;cbn [cap]. destruct (programs _ _);[reflexivity|contradiction]. Qed.
Lemma earned xs e p c n s : plan e p=Some c->
 unused xs p=true->cap xs (While e p)=Some n->
 Credits.credit c p s<=n->scan xs (While e p) s.
Proof.
 intros M Z Y A L;split;[|intros;apply quiet,Z].
 intros k K. rewrite Y in K. injection K as <-. intros fuel.
 eapply N.le_trans;[|exact A]. apply decreasing;[|exact L].
 intros u H G. destruct (certified _ _ _ M u G) as [P T].
 split;[exact P|]. intros r t E O. apply (T _ _ E).
 destruct r as [[]|];try discriminate O;exact Logic.I.
Qed.
Definition ix := strlit "i".
Lemma down xs p n s w :
 motion MinusOne ix p=Some true->
 unused xs p=true->cap xs (While (Cmp Lower (lit 0) (ref ix)) p)=Some n->
 has ix w s->w2n w<=n->
 scan xs (While (Cmp Lower (lit 0) (ref ix)) p) s.
Proof.
 intros M Z Y A B. apply (earned xs _ p (Fall false ix (lit 0)) n s);[|exact Z|exact Y|].
 - cbn [plan Credits.choose Credits.steps ref lit]. now rewrite M.
 - cbn [Credits.credit]. rewrite (value_has _ _ _ _ A). cbn [ReachGuard.index]. lia.
Qed.
Lemma choose_left xs p q s : scan xs p s->unused xs q=true->scan xs (Seq p q) s.
Proof. intros M Z. split;[exact M|intros;apply quiet,Z]. Qed.
Lemma paid root e p n : complete (ticket (While e p) n) root=true->
 LexicalScan.checked (ticket (While e p) n) root->Population.times (While e p) n.
Proof. intros H X. exact (attained _ _ _ _ (LexicalPlan.run _ _ H X) (single _ _ _)). Qed.
