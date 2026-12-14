From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From InitE.Guest Require Import Ast.
From Candidate Require Import Source Guest CertificateTable Fees.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate Require Import Credits ReachGuard StrideCorrect.
Fixpoint labels (p:prog 64) : list N :=
 match p with
 | Dec _ _ _ a | DecCall _ _ _ _ a => labels a
 | Seq a b | If _ a b => labels a ++ labels b
 | Call (Some (_,Some (_,(_,q)))) _ _ => labels q
 | While e q =>
 (match plan e q with None => match refill e q with Some _ => 5 | None => 0 end
 | Some (Rise _ _ z) => if fixed q z then 1 else 2
 | Some (Fall _ _ z) => if fixed q z then 3 else 4 end)::labels q
 | _ => [] end.
Definition at_name f :=
 match FLOOKUP installed f with Some (_, (p,_)) => labels p | _ => [] end.
Definition classifications := Eval vm_compute in (List.map at_name planNames).
Lemma scan_correct : List.map at_name planNames = classifications.
Proof. vm_cast_no_check (eq_refl classifications). Qed.
Definition count (ls:list (list N)) :=
 fold_left (fun '(sites,caps,tight) a => (sites+1,caps+N.min 1 a,
    tight + (if ((a=?1)||(a=?3))%bool then 1 else 0))) (List.concat ls) (0,0,0).
Set Printing Width 100000.
Eval vm_compute in count classifications.
Eval vm_compute in List.concat classifications.
Example coverage : count classifications=(252,207,174).
Proof. reflexivity. Qed.
Definition guarded (ls:list (list N)) :=
 fold_left (fun k a => k+(if a=?5 then 1 else 0)) (List.concat ls) 0.
Example extra_cases : guarded classifications=15.
Proof. reflexivity. Qed.
