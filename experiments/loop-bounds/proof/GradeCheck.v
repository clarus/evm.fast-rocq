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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.

Definition lookup := funname->list (exp 64)->option Level.
Definition valid J (D:lookup) := forall name xs a,D name xs=Some a->invoked J name xs a.
Definition impossible l := match l with Closed=>true|_=>false end.
Definition advance (D:lookup) l name xs :=
 match D name xs with Some e=>onward_level l e | _=>None end.
Definition deliver D tgt l dst name xs :=
 if target dst then match advance D l name xs with
 | Some mid=>finish dst tgt mid | _=>None end else None.
Section Check.
Variable D:lookup.
Variable tgt:Level.
Fixpoint walk p l :=
 if impossible l then Some Closed else
 match p with
 | Skip|Assign Local _ _|Primitive _ _ _=>Some l
 | Dec _ _ _ q=>walk q l
 | Seq p q=>match walk p l with Some mid=>walk q mid|_=>None end
 | If _ p q=>match walk p l,walk q l with Some v,Some w=>both v w|_,_=>None end
 | While _ q=>match walk q l with Some mid=>if can_weaken mid l then Some l else None|_=>None end
 | Call None name xs=>deliver D tgt l None name xs
 | Call (Some (dst,None)) name xs=>deliver D tgt l (Some dst) name xs
 | DecCall _ _ name xs q=>match advance D l name xs with Some mid=>walk q mid|_=>None end
 | panLang.Return _=>if can_weaken l tgt then Some Closed else None
 | Raise _ _=>Some Closed
 | _=>None end.
Variable J:World->N->Prop.
Hypothesis M:valid J D.
Lemma advance_ok l name xs mid : advance D l name xs=Some mid->
 exists a,invoked J name xs a /\ onward_level l a=Some mid.
Proof.
 unfold advance. destruct (D name xs) as [a|] eqn:C;[|discriminate].
 intro H;exists a;split;[apply M,C|exact H].
Qed.
Lemma deliver_ok l dst name xs final : deliver D tgt l dst name xs=Some final->
 ensures J tgt (syntax dst name xs) l final.
Proof.
 unfold deliver. destruct (target dst) eqn:B;[|discriminate].
 destruct (advance _ _ _ _) as [mid|] eqn:E;[|discriminate].
 destruct (advance_ok _ _ _ _ E) as (a&H&A). intros K.
 exact (GradeInvoke.direct _ _ _ _ _ _ _ _ _ H A B K).
Qed.
Lemma prim l j op xs : ensures J tgt (Primitive j op xs) l l.
Proof.
 intros s k r t P I [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _);[|reject E]. destruct (pan_primop _ _);[|reject E].
 destruct (is_valid_value _ _ _ _);[|reject E]. injection E as U V0;subst;exact I.
Qed.
Theorem correct p l final : walk p l=Some final->ensures J tgt p l final.
Proof.
 revert p l final. fix IH 1. intros p l final H.
 destruct (impossible l) eqn:F.
 { destruct l;try discriminate F. apply dead. }
 destruct p as [|j sh e q|kind j e| | | | |p q|e p q|e q| | |dst name xs|j sh name xs q| | | | | | |];
 cbn [walk] in H;rewrite F in H;try discriminate H.
 - injection H as <-;apply GradeRules.skip.
 - apply GradeRules.dec,IH,H.
 - destruct kind;[|discriminate H]. injection H as <-;apply GradeRules.assign.
 - injection H as <-;apply prim.
 - destruct (walk p l) as [mid|] eqn:A;[|discriminate H].
   exact (GradeRules.seq _ _ _ _ _ _ _ (IH _ _ _ A) (IH _ _ _ H)).
 - destruct (walk p l) as [v|] eqn:A,(walk q l) as [w|] eqn:B;try discriminate H.
   exact (GradeRules.choose _ _ _ _ _ _ _ _ _ (IH _ _ _ A) (IH _ _ _ B) H).
 - destruct (walk q l) as [mid|] eqn:A;[|discriminate H].
   destruct (can_weaken _ _) eqn:B;[|discriminate H].
   injection H as <-;eapply GradeInvoke.loop;[apply IH,A|exact B].
 - destruct dst as [[vk [h0|]]|];try discriminate H.
   + exact (deliver_ok l (Some vk) name xs final H).
   + exact (deliver_ok l None name xs final H).
 - destruct (advance _ _ _ _) as [mid|] eqn:A;[|discriminate H].
   destruct (advance_ok _ _ _ _ A) as (a&B&E).
   exact (GradeInvoke.binding _ _ _ _ _ _ _ _ _ _ _ B E (IH _ _ _ H)).
 - injection H as <-;apply GradeRules.throw.
 - destruct (can_weaken _ _) eqn:B;[|discriminate H]. injection H as <-.
   apply GradeRules.exit,B.
Qed.
End Check.
