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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.
Import SmallCall.
Implicit Types (T:Rates).


(** The charge is per iteration of the very same AST used for the fixed
    term. A skipped branch pays nothing. A frame exception is counted at
    the call and at its actual handler. *)
Section Pricing.
Variable sites:list instance.
Variable ceiling:N.
Variable fees:Table.
Variable T:Rates.
Definition split_fee h e p b:=decide_fee sites ceiling h e p
 (small (weight observe_all fees e p)+b).
Fixpoint fixed h p :=
 match p with
 | Seq l r=>fixed h l+fixed (update h l) r
 | If _ l r=>N.max (fixed h l) (fixed h r)
 | Dec x _ e q=>fixed (replace h x (known h e)) q
 | While e q=>fst (split_fee h e q (fixed Knowledge.blank q))
 | Call (Some (_,Some (_,(_,q)))) f _=>T f+fixed Knowledge.blank q
 | Call _ f _=>T f
 | DecCall x _ f _ q=>T f+fixed (replace h x None) q
 | _=>0 end.
Definition turn h e q:=snd (split_fee h e q (fixed Knowledge.blank q)).
Variable E:Policy.
Fixpoint residual h p s : N :=
 match p with
 | Seq l r=>residual h l s+match evaluate (l,s) with (None,u)=>residual (update h l) r u | _=>0 end
 | If e l r=>match eval s e with
  | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then residual h l s else residual h r s
  | _=>0 end
 | Dec x sh e q=>match eval s e with
  | Some v=>if bool_decide (sh=shape_of v) then residual (replace h x (known h e)) q (set_var x v s) else 0
  | _=>0 end
 | While e q=>total (fun _ t=>turn h e q+residual Knowledge.blank q t) p s
 | Call (Some (_,Some (id,(x,q)))) f args=>
   match OPT_MMAP (eval s) args with
   | Some vs=> match lookup_code (code s) f vs with
     | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls E f a (Meter.entry s loc) +
        match evaluate (a,Meter.entry s loc) with
        | (Some (panSem.Exception eid v),u)=>
           if bool_decide (eid=id) then
             match FLOOKUP (eshapes s) eid with
             | Some sh=>if andb (bool_decide (shape_of v=sh)) (is_valid_value s Local x v)
                then residual Knowledge.blank q (Meter.later s x v u) else 0
             | _=>0 end
           else 0
        | _=>0 end
     | _=>0 end
   | _=>0 end
 | Call _ f args=>Meter.probe E f args s
 | DecCall x sh f args q=>match OPT_MMAP (eval s) args with
  | Some vs=>match lookup_code (code s) f vs with
   | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls E f a (Meter.entry s loc) +
        match evaluate (a,Meter.entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then residual (replace h x None) q (Meter.later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end
 | _=>0 end.
End Pricing.
