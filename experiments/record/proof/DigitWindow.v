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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Progressive HeaderRange DigitBounds.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition blocks := Op Add [Op Sub [ref mm;ref lim];lit 1].
Definition height l k (x:exp 64) :=
 forall s v, sizes l s -> eval s x=Some v -> exists w,v=V w /\ w2n w<=k.
Lemma short l : height l l (ref mm).
Proof.
 intros s v (m&n&A&B&L&_) G. exists m;split;[|assumption].
 change (eval s (ref mm)=Some (V m)) in A;congruence.
Qed.
Lemma long l : height l (l+1) blocks.
Proof.
 intros s v (m&n&A&B&_&_&L) G. exists (segment m n);split;[|assumption].
 assert (H:gives s blocks (segment m n)).
 { apply WordData.add;[apply WordData.sub;assumption|apply lit_ok]. }
 unfold gives in H;congruence.
Qed.
Lemma set_range l k x s t : height l k x -> sizes l s ->
 evaluate (Assign Local jj x,s)=(None,t) -> span l k t /\ sizes l t.
Proof.
 intros K H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s x) as [v|] eqn:G;[|discriminate E].
 destruct (is_valid_value _ _ _ _);[|discriminate E]. injection E as E;subst t.
 destruct (K _ _ H G) as [w [-> W]]. split;[|apply fresh_sizes;[discriminate|discriminate|assumption]].
 destruct H as (m&n&A&B&U&Y&_).
 split;[exists w;split;[apply WordData.local|assumption]|].
 exists n;split;[apply fresh_scope;[discriminate|assumption]|assumption].
Qed.
Definition section_loop p := While (Cmp Lower (lit 0) (ref jj)) p.
Lemma main_loop l k x p q a b :
 height l k x -> motion MinusOne jj p=Some true -> motion unitUp lim p=Some false ->
 motion unitUp mm p=Some false ->
 under (small lim l) p a -> under (sizes l) q b ->
 under (sizes l) (Seq (Assign Local jj x) (Seq (section_loop p) q)) (k*(1+a)+b).
Proof.
 intros H M N L A B.
 change (under (sizes l) (Seq (Assign Local jj x) (Seq (section_loop p) q)) (0+(k*(1+a)+b))).
 eapply (then_under _ (fun s=>span l k s /\ sizes l s)).
 - apply leaf;exact I.
 - intros s t _;apply set_range,H.
 - eapply sequence;[| |exact B].
   + intros s C [F _]. exact (falling _ _ _ _ M N A s C F).
   + intros s t _ [_ F] E. eapply remains;[| |exact F|exact E];
     unfold section_loop;cbn [motion];[rewrite L|rewrite N];reflexivity.
Qed.
Lemma last_loop i x l p a : (x=mm \/ x=lim) -> motion unitUp i p=Some true ->
 motion unitUp x p=Some false -> bound p a ->
 under (sizes l) (While (Cmp Lower (ref i) (ref x)) p) (l*(1+a)).
Proof.
 intros D M N B s C (m&n&A&H&L&K&_). apply (rising _ _ _ _ _ M N B s C).
 destruct D as [-> | ->];[exists m|exists n];auto.
Qed.
Lemma plain_loop e p l b : bound (While e p) b -> under (sizes l) (While e p) b.
Proof. exact (forget _ _ _). Qed.
Lemma widen P p a b : under P p a -> a<=b -> under P p b.
Proof. intros H L s C F;specialize (H s C F);lia. Qed.
