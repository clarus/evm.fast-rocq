(** Bounded observation of the original recursive calls. Fuel bounds the depth
    of this observer. It never sets the simulated clock. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source Fees.
Open Scope N_scope.
Local Open Scope fmap_scope.
Inductive Reason := Enter | Iterate | Explicit.
Definition ContextStack := list funname.
Definition Entry := (ContextStack * Reason)%type.
Definition ticks (xs:list Entry) := N.of_nat (List.length xs).
Lemma append_total xs ys : ticks (xs++ys) = ticks xs + ticks ys.
Proof. unfold ticks;rewrite length_app,Nat2N.inj_add;reflexivity. Qed.
Lemma tickone x xs : ticks (x::xs) = 1 + ticks xs.
Proof. unfold ticks;cbn [length];lia. Qed.
Lemma nilzero : ticks []=0.
Proof. reflexivity. Qed.
Section Observation.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition invoke (owner:ContextStack) (walk : ContextStack -> prog 64 -> state 64 F -> list Entry)
 s f xs (after:shape -> option (result 64) -> state 64 F -> list Entry) :=
 match OPT_MMAP (eval s) xs with
 | Some args =>
   match lookup_code (code s) f args with
   | Some (q,(loc,sh)) =>
     if clock s =? 0 then [] else
     let t := set_locals loc (dec_clock s) in
     let '(r,u) := evaluate (q,t) in ((f::owner,Enter)::walk (f::owner) q t) ++ after sh r u
   | _ => [] end
 | _ => [] end.
Fixpoint walk (fuel:nat) (owner:ContextStack) p s : list Entry :=
 match fuel with
 | O => []
 | S n =>
   let visit := walk n owner in
   match p with
   | Dec x sh e q =>
      match eval s e with
      | Some v => if bool_decide (sh = shape_of v) then visit q (set_locals (locals s |+ (x,v)) s) else []
      | _ => [] end
   | Seq x y => visit x s ++
        match evaluate (x,s) with (None,u) => visit y u | _ => [] end
   | If e x y =>
       match eval s e with
       | Some (Val (Word w)) => if negb (bool_decide (w = n2w 0)) then visit x s else visit y s
       | _ => [] end
   | While e q =>
       match eval s e with
       | Some (Val (Word w)) =>
         if negb (bool_decide (w = n2w 0)) then
          if clock s =? 0 then [] else
          (owner,Iterate)::(visit q (dec_clock s) ++
           match evaluate (q,dec_clock s) with
           | (Some Continue,u) | (None,u) => visit (While e q) u
           | _ => [] end)
         else []
       | _ => [] end
   | Tick => if clock s =? 0 then [] else [(owner,Explicit)]
   | Call k f xs =>
      invoke owner (walk n) s f xs (fun _ r u =>
       match r,k with
       | Some (Exception id v),Some (_,Some (id',(x,q))) =>
         if bool_decide (id = id') then
          match FLOOKUP (eshapes s) id with
          | Some sh => if andb (bool_decide (shape_of v = sh)) (is_valid_value s Local x v)
            then visit q (set_var x v (set_locals (locals s) u)) else []
          | _ => [] end
         else []
       | _,_ => [] end)
   | DecCall x sh f xs q =>
      invoke owner (walk n) s f xs (fun ret r u =>
        match r with Some (Return v) =>
        if andb (bool_decide (shape_of v = sh)) (bool_decide (shape_of v = ret))
        then visit q (set_var x v (set_locals (locals s) u)) else []
        | _ => [] end)
   | _ => []
   end
 end.
Definition bounds (t:Env) f p s := exists cutoff, forall n, (cutoff <= n)%nat ->
 clock s = ticks (walk n f p s) + clock (snd (evaluate (p,s))).
Definition Smaller t p s :=
 forall (y:prog 64 * state 64 F), eval_lt y (p,s) ->
 forall f, code (snd y) = t -> bounds t f (fst y) (snd y).
End Observation.
