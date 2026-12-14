(** A three-valued check of changes to one word local in a loop body.
    Failure to recognize a path keeps its individual turn charges. *)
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
Inductive Action := Plus : word 64 -> Action | MinusOne.
Definition unitUp := Plus (n2w 1).
Definition update_expr (up:Action) (x:varname) : exp 64 :=
 match up with
 | Plus k => Op Add [Var Local x; panLang.Const k]
 | MinusOne => Op Sub [Var Local x; panLang.Const (n2w 1)] end.
Definition recognize (up:Action) (x:varname) (e:exp 64) : bool :=
 match e with
 | Op op [Var Local y;panLang.Const w] =>
    if decide (x=y) then match op,up with
    | Add,Plus k => bool_decide (w=k)
    | Sub,MinusOne => bool_decide (w=n2w 1)
    | _,_ => false end else false
 | _ => false end.
Lemma recognize_ok up x e : recognize up x e = true -> e = update_expr up x.
Proof.
 destruct e;try discriminate.
 destruct l as [|a l]; [discriminate|]. destruct a; try discriminate. destruct v; try discriminate.
 destruct l as [|d l];[discriminate|]. destruct d;try discriminate. destruct l;try discriminate.
 cbn [recognize]. repeat match goal with |- context[decide ?p] => destruct (decide p);try discriminate;subst end.
 destruct up,b;try discriminate;
   unfold bool_decide;destruct (decide _);try discriminate;subst;reflexivity.
Qed.
Definition combine (l r:option bool) :=
 match l,r with Some false,t | t,Some false => t | _,_ => None end.
Definition agree (l r:option bool) :=
 match l,r with Some false, Some false => Some false | Some true,Some true => Some true | _,_ => None end.
Definition avoid x (y:varname) (r:option bool) := if decide (y=x) then None else r.
Fixpoint motion up x (p:prog 64) : option bool :=
 match p with
 | Dec y _ _ q | DecCall y _ _ _ q => avoid x y (motion up x q)
 | Assign Local y e =>
    if decide (y=x) then if recognize up x e then Some true else None else Some false
 | Primitive y _ _ => avoid x y (Some false)
 | Seq p q => combine (motion up x p) (motion up x q)
 | If _ p q => agree (motion up x p) (motion up x q)
 | While _ p => match motion up x p with Some false => Some false | _ => None end
 | Call (Some (Some (Local,y),None)) _ _ => avoid x y (Some false)
 | Call (Some (_,None)) _ _ | Call None _ _ => Some false
 | ShMemLoad _ Local y _ => avoid x y (Some false)
 | ShMemStore _ _ _ | Store _ _ | StoreByte _ _ | Assign Global _ _ | Skip | Tick
 | panLang.Return _ | Raise _ _ | Annot _ _ => Some false
 | _ => None end.
Definition returns (r:option (result 64)) :=
 match r with None | Some panSem.Break | Some panSem.Continue => True | _ => False end.
Definition change_word (up:Action) (moved:bool) (w:word 64) :=
 if moved then match up with Plus k => word_add w k | MinusOne => word_sub w (n2w 1) end else w.
Section Rule.
Context {F : Type}.
Definition has x w (s:state 64 F) := FLOOKUP (locals s) x = Some (ValWord w).
Definition effect up x p moved :=
 forall w s r u, has x w s -> evaluate (p,s) = (r,u) -> returns r ->
 r = None /\ has x (change_word up moved w) u.
Lemma shift_ok up x : effect up x (Assign Local x (update_expr up x)) true.
Proof.
 intros w s r u H E R. rewrite evaluate_unfold in E. cbn [evaluate_body] in E.
 assert (A : eval s (update_expr up x) = Some (ValWord (change_word up true w))).
 { unfold has in H. destruct up as [k|]; cbn [update_expr eval OPT_MMAP change_word]; rewrite H.
   - change (Some (ValWord (word_add w (word_add k (n2w 0)))) =
       Some (ValWord (word_add w k))). rewrite (proj1 WORD_ADD_0). reflexivity.
   - reflexivity. }
 rewrite A in E. destruct (is_valid_value _ _ _ _);injection E as G I;subst;try contradiction.
 split;[reflexivity|]. unfold has. cbn [set_kvar locals set_var set_locals].
 rewrite FLOOKUP_UPDATE. destruct (decide (x=x)); [reflexivity|contradiction].
Qed.
Lemma no_store up x p : @plain F p -> effect up x p false.
Proof.
 intros P w s r u H E K. destruct (P _ _ _ E) as (_&L&N&B).
 split;[destruct r as [[]|];try contradiction;congruence|]. unfold has;rewrite L;exact H.
Qed.
Lemma through_seq up x p q a b c :
 effect up x p a -> effect up x q b -> combine (Some a) (Some b) = Some c ->
 effect up x (Seq p q) c.
Proof.
 intros A B C w s r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[res|] v] eqn:G.
 - injection E as D I;subst. destruct (A _ _ _ _ H G R) as [L _]. discriminate.
 - destruct (A _ _ _ _ H G I) as [_ K]. specialize (B _ _ _ _ K E R).
   destruct a,b;try discriminate;injection C as C;subst;exact B.
Qed.
Lemma through_loop up x e p : effect up x p false -> effect up x (While e p) false.
Proof.
 intros A w s. remember (clock s) as n eqn:N. revert s N.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s N r u H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try (injection E as D I;subst;contradiction).
 destruct (negb _);[|injection E as D I;subst;auto].
 destruct (clock s =? 0) eqn:Z;[injection E as D I;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [t v] eqn:G.
 pose proof (A w (dec_clock s) _ _ H G) as B.
 assert (T : returns t) by (destruct t as [[]|];try exact I;injection E as D I;subst;contradiction).
 destruct (B T) as [L M]. subst t. pose proof (evaluate_clock _ _ _ _ G).
 cbn [clock dec_clock set_clock] in *. apply N.eqb_neq in Z.
 exact (IH (clock v) ltac:(lia) v eq_refl r u M E R).
Qed.
End Rule.
