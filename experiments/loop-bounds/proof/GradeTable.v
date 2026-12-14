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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck.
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

Definition charge := strlit "charge_gas".
Definition cost w := if w2n w=?0 then Open else Charged.
Definition checks J := forall w,callee J charge [V w] (cost w).
Definition grades := funname->option Level.
Implicit Types (D:grades).
Definition sound J D := forall name l,D name=Some l->specification J name l.
Definition lookup D name xs :=
 match xs with
 | [panLang.Const w] => if decide (name=charge) then Some (cost w) else D name
 | _=>D name end.
Lemma ok J D : checks J->sound J D->valid J (lookup D).
Proof.
 intros M A name xs l E s vs H. unfold lookup in E.
 destruct xs as [|e [|p xs]];try exact (A _ _ E _).
 destruct e;try exact (A _ _ E _). destruct (decide _) as [X|X];[|exact (A _ _ E _)].
 subst name. injection E as <-. injection H as <-. apply M.
 destruct e;exact (A _ _ E _).
Qed.
Definition accept D p l := match walk (lookup D) l p Open with Some Closed=>true|_=>false end.
Definition analyse D p :=
 if accept D p Charged then Some Charged else
 if accept D p Open then Some Open else
 if accept D p Terminal then Some Terminal else None.
Definition unit D name := match FLOOKUP installed name with
 | Some (_, (p,_))=>analyse D p
 | _=>None end.
Definition line D name l : grades := fun id=>if decide (name=id) then Some l else D id.
Definition add D name := match D name with
 | Some _=>D
 | None =>match unit D name with Some l=>line D name l|None=>D end end.
Definition derive D names := fold_left add names D.
Lemma accepted D p l : accept D p l=true ->walk (lookup D) l p Open=Some Closed.
Proof. unfold accept. destruct (walk _ _ _ _) as [[]|];try discriminate;reflexivity. Qed.
Lemma exact_level D p l : analyse D p=Some l->walk (lookup D) l p Open=Some Closed.
Proof.
 unfold analyse. repeat match goal with |- context[if ?b then _ else _] =>destruct b eqn:? end;
 try discriminate;intro E;injection E as <-;apply accepted;assumption.
Qed.
Theorem selected J D name l :
 checks J->sound J D->unit D name=Some l->specification J name l.
Proof.
 intros M H U vs s n r t P I R (p&loc&ret&A&F&_).
 unfold unit in U. unfold lookup_code in A.
 destruct (FLOOKUP installed name) as [[ps [q sh]]|] eqn:C;[|discriminate U].
 destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V0 B X. subst p.
 pose proof (GradeCheck.correct _ _ _ (ok _ _ M H) _ _ _ (exact_level _ _ _ U)) as S.
 exact (GradeRules.transfer _ _ _ S (Meter.entry s loc) n r t P I R F).
Qed.
Lemma line_ok J D name l : sound J D->specification J name l->sound J (line D name l).
Proof.
 intros H K id a Y. unfold line in Y. destruct (decide _) as [E|E];[subst id|apply H,Y].
 injection Y as <-;exact K.
Qed.
Lemma more J D name : checks J->sound J D->sound J (add D name).
Proof.
 intros M H. unfold add. destruct (D name);[exact H|].
 destruct (unit D name) as [l|] eqn:K;[|exact H].
 apply line_ok;[exact H|exact (selected _ _ _ _ M H K)].
Qed.
Theorem inferred J D names : checks J->sound J D->sound J (derive D names).
Proof.
 intros M. revert D. induction names;intros D H;[exact H|apply IHnames,more;assumption].
Qed.
Definition initial : grades := fun _=>None.
Lemma init J : sound J initial.
Proof. intros id l H;discriminate H. Qed.
Definition list_of (xs:list (funname*Level)) :=
 fold_left (fun D pair=>line D (fst pair) (snd pair)) xs initial.
Definition correct J (xs:list (funname*Level)) :=
 List.Forall (fun pair=>specification J (fst pair) (snd pair)) xs.
Lemma table J xs : correct J xs ->sound J (list_of xs).
Proof.
 intros H. unfold list_of. pose proof (init J) as C.
 revert C. generalize initial. induction H;intros D A;[exact A|].
 apply IHForall,line_ok;assumption.
Qed.
