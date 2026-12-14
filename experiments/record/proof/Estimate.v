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
From Candidate.Round Require Import Mapped Charge Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import BufferCost DynCost.
Definition plain m f (args:list (exp 64)) := plain_call m f args.
Fixpoint estimate (m:Table) (p:prog 64) : option N :=
 match p with
 | Dec _ _ _ a => estimate m a
 | Seq a b => joinCost N.add (estimate m a) (estimate m b)
 | If _ a b => joinCost N.max (estimate m a) (estimate m b)
 | While e q => loop_rate e q (estimate m q)
 | Call (Some (_,Some (_,(_,q)))) f _ => joinCost N.add (enter (m f)) (estimate m q)
 | Call (Some (None,None)) f xs => plain m f xs
 | Call _ f _ => enter (m f)
 | DecCall _ _ f _ a => joinCost N.add (enter (m f)) (estimate m a)
 | Tick => Some 1
 | _ => Some 0 end.
Lemma priced (m:Table) k f xs b : menu m -> enter (m f)=Some b ->
 (match k with Some (_,Some _) => False | _ => True end) -> bound (Call k f xs) b.
Proof.
 intros M A S. destruct (m f) as [n|] eqn:E;[|discriminate A].
 injection A as A;subst. apply direct;[exact (M _ _ E)|exact S].
Qed.
Lemma priced_plain m f xs b : menu m -> plain m f xs=Some b ->
 bound (Call (Some (None,None)) f xs) b.
Proof.
 intros M. unfold plain,plain_call. destruct (buffers f xs) as [a|] eqn:B;
 [intros E;injection E as E;subst;apply from_cost;exact (buffer_sound _ _ _ B)|].
 intro E. apply (priced m);[exact M|exact E|exact I].
Qed.
Theorem estimate_sound m : menu m -> forall p b, estimate m p=Some b -> bound p b.
Proof.
 intro M. fix IH 1. intros p b E. destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |
 k f xs|x sh f xs q| | | | | | |];cbn [estimate] in E.
 all: try solve [injection E as E;subst;apply leaf;exact I].
 - apply Mapped.bind;apply IH,E.
 - destruct (estimate m p) as [a|] eqn:A,(estimate m q) as [c|] eqn:B;
   inversion E; subst. apply Mapped.chain;apply IH;assumption.
 - destruct (estimate m p) as [a|] eqn:A,(estimate m q) as [c|] eqn:B;
   inversion E; subst. apply Mapped.fork;apply IH;assumption.
 - unfold loop_rate in E. destruct (plan e q) as [c|] eqn:G;[|discriminate E].
   destruct (estimate m q) as [a|] eqn:A;[|discriminate E]. injection E as E;subst.
   eapply ordinary_loop;[exact G|apply IH,A].
 - destruct k as [[dest [[id [y q]]|]]|].
   + destruct dest as [[vk z]|];destruct (m f) as [a|] eqn:G;try discriminate E;
     destruct (estimate m q) as [c|] eqn:K;try discriminate E;
     injection E as E;subst; eapply caught;[exact (M _ _ G)|apply IH,K|exact (M _ _ G)|apply IH,K].
   + destruct dest as [[vk z]|];[eapply (priced m);[exact M|exact E|exact I]|exact (priced_plain _ _ _ _ M E)].
   + eapply (priced m);[exact M|exact E|exact I].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (estimate m q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply after;[exact (M _ _ G)|apply IH,A].
 - injection E as E;subst. exact tick.
Qed.
