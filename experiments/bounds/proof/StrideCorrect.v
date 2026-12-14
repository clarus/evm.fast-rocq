From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body Loops.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import Motion MotionProof ReachGuard Credits RankCost.
From Candidate Require Import StrideBound.
Definition can_step x p (w:word 64) :=
 match motion (Plus w) x p with Some true => true | _ => false end.
Definition branch p (chunks:bool) x e w :=
 if can_step x p w && fixed p e then Some (chunks,x,e,w) else None.
Definition refill (e:exp 64) p :=
 match e with
 | Cmp NotLower hi (Op Add [Var Local x;panLang.Const w]) => branch p true x hi w
 | Cmp Lower (Var Local x) hi =>
    match List.find (can_step x p) [n2w 2;n2w 4;n2w 8;n2w 16;n2w 32;n2w 64;n2w 136] with
    | Some w => branch p false x hi w | _ => None end
 | _ => None end.
Lemma branch_spec p (chunks:bool) x e w t :
 branch p chunks x e w = Some t ->
 t=(chunks,x,e,w) /\ motion (Plus w) x p = Some true /\ fixed p e=true.
Proof.
 unfold branch. destruct (_ && _)%bool eqn:G;[|discriminate].
 rewrite Bool.andb_true_iff in G. destruct G as [M J].
 unfold can_step in M. destruct (motion _ _ _) as [[|]|] eqn:A;try discriminate.
 intro H;injection H as H;subst;auto.
Qed.
Lemma refill_spec z p chunks x e w :
 refill z p = Some (chunks,x,e,w) ->
 z=guard chunks x e w /\ motion (Plus w) x p=Some true /\ fixed p e=true.
Proof.
 destruct z;try discriminate. destruct c;try discriminate.
 - destruct z1;try discriminate. destruct v;try discriminate.
   cbn [refill]. destruct (List.find _ _) as [d|];[|discriminate].
   intro H. destruct (branch_spec _ _ _ _ _ _ H) as [A B]. injection A;intros;subst;auto.
 - destruct z2;try discriminate. destruct b;try discriminate.
   destruct l as [|a l];[discriminate|]. destruct a; try discriminate. destruct v;try discriminate.
   destruct l as [|d l];[discriminate|]. destruct d;try discriminate. destruct l;try discriminate.
   cbn [refill]. intro H. destruct (branch_spec _ _ _ _ _ _ H) as [A B]. injection A;intros;subst;auto.
Qed.
Section Extension.
Context {F : Type}.
Definition grouped : @Detector F :=
 fun e p s => match plan e p with
 | Some c => Some (credit c p s)
 | None => match refill e p with
    | Some (chunks,x,z,w) => offer chunks x z w p s | _ => None end
 end.
Theorem grouped_sound : correct grouped.
Proof.
 intros e p s n H. unfold grouped. destruct (plan e p) as [c|] eqn:C.
 - intro G. injection G as G;subst. destruct (certified e p c C s H) as [A B].
   split;[exact A|]. intros r u E R. eexists;split;[reflexivity|exact (B _ _ E R)].
 - destruct (refill e p) as [[[[chunks x] z] w]|] eqn:L;[|discriminate].
   destruct (refill_spec _ _ _ _ _ _ L) as [Q [M J]]. subst e.
   exact (success chunks x z w p s n M J H).
Qed.
End Extension.
