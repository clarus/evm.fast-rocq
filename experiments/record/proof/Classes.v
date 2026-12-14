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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Ledger Counts Four.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Implicit Types (D E F G H:Policy) (m:Table).
Definition frameWeight (n:N) := if n=?1367253 then 1 else 0.
Definition txWeight (n:N) := if n=?233505 then 1 else 0.
Definition large (n:N) := if (654<?n) && (n<=?26130) then 1 else 0.
Definition small (n:N) := if (0<?n) && (n<=?654) then 1 else 0.
Definition rated n := n<=mix (frameWeight n) (txWeight n) (large n) (small n).
Definition safe := List.Forall rated.
Section ByClass.
Variable rule:Scheme.
Fixpoint counts (select:N->N) m D p s : N :=
 match p with
 | Seq l r=>counts select m D l s+match evaluate (l,s) with (None,u)=>counts select m D r u | _=>0 end
 | If e l r=>match eval s e with
  | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then counts select m D l s else counts select m D r s
  | _=>0 end
 | Dec x sh e q=>match eval s e with
  | Some v=>if bool_decide (sh=shape_of v) then counts select m D q (set_var x v s) else 0
  | _=>0 end
 | While e q=>total (fun _ t=>select (weight rule m e q)+counts select m D q t) p s
 | Call (Some (_,Some (id,(x,q)))) f xs=>
   match OPT_MMAP (eval s) xs with
   | Some args=> match lookup_code (code s) f args with
     | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls D f a (entry s loc) +
        match evaluate (a,entry s loc) with
        | (Some (panSem.Exception eid v),u)=>
           if bool_decide (eid=id) then
             match FLOOKUP (eshapes s) eid with
             | Some sh=>if andb (bool_decide (shape_of v=sh)) (is_valid_value s Local x v)
                then counts select m D q (later s x v u) else 0
             | _=>0 end
           else 0
        | _=>0 end
     | _=>0 end
   | _=>0 end
 | Call _ f xs=>probe D f xs s
 | DecCall x sh f xs q=>match OPT_MMAP (eval s) xs with
  | Some args=>match lookup_code (code s) f args with
   | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls D f a (entry s loc) +
        match evaluate (a,entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then counts select m D q (later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end
 | _=>0 end.

Theorem dominated m D E F G H : Four.less D E F G H ->
 forall p,safe (Counts.sites rule m p)->forall s,
 visits rule m D p s<=mix (counts frameWeight m E p s) (counts txWeight m F p s)
 (counts large m G p s) (counts small m H p s).
Proof.
 intros M. fix IH 1. intros p V s.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];
 cbn [visits counts];try apply N.le_0_l;cbn [sites] in V.
 - destruct (eval s e);[|apply N.le_0_l]. destruct (bool_decide _);[apply IH,V|apply N.le_0_l].
 - apply List.Forall_app in V as [P Q]. apply Four.pair;[apply IH,P|].
   destruct (evaluate (p,s)) as [[r|] t];[apply N.le_0_l|apply IH,Q].
 - apply List.Forall_app in V as [P Q].
   destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l. destruct (negb _);[apply IH,P|apply IH,Q].
 - inversion V as [|h l X Y];subst.
   apply total_le. intros a u. apply Four.pair;[exact X|apply IH,Y].
 - destruct k as [[vk [[id [y q]]|]]|];try (apply probe_le;exact M).
   destruct (OPT_MMAP _ _);[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|]. apply Four.pair;[apply (proj1 M)|].
   destruct (evaluate (a,_)) as [[[| | | | |eid v| ]|] u];try apply N.le_0_l.
   destruct (bool_decide _);[|apply N.le_0_l]. destruct (FLOOKUP _ _);[|apply N.le_0_l].
   destruct (_ && _)%bool;[apply IH,V|apply N.le_0_l].
 - destruct (OPT_MMAP _ _);[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|]. apply Four.pair;[apply (proj1 M)|].
   destruct (evaluate (a,_)) as [[[| | | |v| | ]|] u];try apply N.le_0_l.
   destruct (_ && _)%bool;[apply IH,V|apply N.le_0_l].
Qed.
End ByClass.
