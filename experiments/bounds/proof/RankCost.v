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
From Candidate Require Import Loops Credits.
Definition Entry := (funname * prog 64 * option N)%type.
Definition amount (est:option N) := match est with Some n => n | None => 1 end.
Definition fee (t:Rate) (q:prog 64) := 1+base t q.
Fixpoint total (t:Rate) (xs:list Entry) :=
 match xs with [] => 0 | ((_,q),n)::xs => amount n * fee t q + total t xs end.
Lemma append_total t xs ys : total t (xs++ys) = total t xs + total t ys.
Proof. induction xs as [|[[f p] n] xs IH]; cbn [total app];[reflexivity|rewrite IH;lia]. Qed.
Definition emit (again:bool) (est:option N) owner (q:prog 64) : list Entry :=
 match again,est with true,Some _ => [] | _,_ => [(owner,q,est)] end.
Definition reduce (est:option N) := match est with Some _ => true | _ => false end.
Section Observation.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition Detector := exp 64 -> prog 64 -> state 64 F -> option N.
Definition correct (det:Detector) :=
 forall e p s n, enabled e s -> det e p s = Some n ->
  0 < n /\ forall r u, evaluate (p,dec_clock s) = (r,u) -> stays r ->
  exists m, det e p u = Some m /\ m < n.
Definition counts : Detector :=
 fun e q s => match plan e q with Some c => Some (credit c q s) | None => None end.
Theorem counting : correct counts.
Proof.
 intros e p s n H. unfold counts. destruct (plan e p) as [c|] eqn:C;[|discriminate].
 intro G;injection G as G;subst. destruct (certified e p c C s H) as [A B].
 split;[exact A|]. intros r u E R. eexists;split;[reflexivity|exact (B _ _ E R)].
Qed.
Variable det:Detector.
Definition invoke (walk : funname -> prog 64 -> state 64 F -> list Entry)
 s f xs (after:shape -> option (result 64) -> state 64 F -> list Entry) :=
 match OPT_MMAP (eval s) xs with
 | Some args =>
   match lookup_code (code s) f args with
   | Some (q,(loc,sh)) =>
     if clock s =? 0 then [] else
     let t := set_locals loc (dec_clock s) in
     let '(r,u) := evaluate (q,t) in walk f q t ++ after sh r u
   | _ => [] end
 | _ => [] end.
Fixpoint walk (fuel:nat) (again:bool) (owner:funname) p s : list Entry :=
 match fuel with
 | O => []
 | S n =>
   let visit := walk n false owner in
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
          emit again (det e q s) owner q ++ (visit q (dec_clock s) ++
           match evaluate (q,dec_clock s) with
           | (Some Continue,u) | (None,u) => walk n (reduce (det e q s)) owner (While e q) u
           | _ => [] end)
         else []
       | _ => [] end
   | Call k f xs =>
      invoke (walk n false) s f xs (fun _ r u =>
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
      invoke (walk n false) s f xs (fun ret r u =>
        match r with Some (Return v) =>
        if andb (bool_decide (shape_of v = sh)) (bool_decide (shape_of v = ret))
        then visit q (set_var x v (set_locals (locals s) u)) else []
        | _ => [] end)
   | _ => []
   end
 end.
Lemma discount t owner e p s k n : det e p s = Some k ->
 total t (walk n false owner (While e p) s) <=
 k * fee t p + total t (walk n true owner (While e p) s).
Proof.
 intros H. destruct n;[cbn [walk total];lia|]. cbn [walk].
 destruct (eval s e) as [[[w]| | ]|];try (cbn [total];lia).
 destruct (negb _);[|cbn [total];lia].
 destruct (clock s =? 0);[cbn [total];lia|].
 rewrite H. cbn [emit total app amount]. reflexivity.
Qed.
Definition bounds t f p s := exists cutoff, forall n, (cutoff <= n)%nat ->
 clock s <= base t p + total t (walk n false f p s) + clock (snd (evaluate (p,s))).
Definition Smaller t p s :=
 forall (y:prog 64 * state 64 F), eval_lt y (p,s) ->
 forall f, valid (code (snd y)) t -> bounds t f (fst y) (snd y).
End Observation.
