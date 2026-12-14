From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
From Candidate Require Import DecodeList MainBranches Reduced RollOption.
From Candidate Require Import FirstFail ListTotal.
From Candidate Require Import HeaderProof FixedCode FixedTest FeeTable.
Fixpoint literalCost (t:Table) (p:prog 64) : option N :=
 match p with
 | Dec _ _ _ a => literalCost t a
 | Seq a b => joinCost N.add (literalCost t a) (literalCost t b)
 | If _ a b => joinCost N.max (literalCost t a) (literalCost t b)
 | While e q => loop_rate e q (literalCost t q)
 | Call (Some (_,Some _)) _ _ => None
 | Call (Some (None,None)) f xs => extended_call t f xs
 | Call _ f _ => enter (t f)
 | DecCall _ _ f xs a => joinCost N.add (enter (with_limits t f xs)) (literalCost t a)
 | Tick => Some 1
 | _ => Some 0 end.
Local Opaque installed.
Section Price.
Context {F : Type}.
Theorem literalCost_sound t : @Sound F installed t ->
 forall p b, literalCost t p=Some b -> @Cost F installed p b.
Proof.
 intro S. induction p as [|x sh e q IH| | | | | |u IHu w IHw|e u IHu w IHw|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E; cbn [literalCost] in E.
 all: try solve [injection E as E;subst;apply zero_cost;exact I].
 - apply dec_bound;auto.
 - destruct (literalCost t u) as [a|],(literalCost t w) as [c|]; inversion E; subst. apply compose;auto.
 - destruct (literalCost t u) as [a|],(literalCost t w) as [c|]; inversion E; subst. apply Source.choose;auto.
 - exact (loop_cost _ _ _ IH _ E).
 - destruct k as [[[[rk rt]|] [[id [v q]]|]]|];try discriminate E.
   all: first [apply (extended_price t);assumption|apply (no_handler t);[exact S|exact E|exact I]].
 - destruct (with_limits t f xs) as [a|] eqn:G; destruct (literalCost t q) as [c|]; inversion E; subst.
   eapply constrained_call; [exact S|exact G|auto].
 - injection E as E;subst;intros s _. rewrite evaluate_unfold;cbn [evaluate_body].
   destruct (clock s =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia.
Qed.
End Price.

Fixpoint narrow (t:Table) (p:prog 64) : option N :=
 match p with
 | Dec x _ e a => match ZeroBased (literalCost t) x e a with
    Some n => Some n | _ => narrow t a end
 | Seq a b => joinCost N.add (narrow t a) (narrow t b)
 | If _ a b => joinCost N.max (narrow t a) (narrow t b)
 | While e q => loop_rate e q (narrow t q)
 | Call (Some (_,Some _)) _ _ => None
 | Call (Some (None,None)) f xs => extended_call t f xs
 | Call _ f _ => enter (t f)
 | DecCall _ _ f xs a => joinCost N.add (enter (with_limits t f xs)) (narrow t a)
 | Tick => Some 1
 | _ => Some 0 end.
Local Opaque installed.
Section Price.
Context {F : Type}.
Theorem narrow_sound t : @Sound F installed t ->
 forall p b, narrow t p=Some b -> @Cost F installed p b.
Proof.
 intro S. induction p as [|x sh e q IH| | | | | |u IHu w IHw|e u IHu w IHw|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E; cbn [narrow] in E.
 all: try solve [injection E as E;subst;apply zero_cost;exact I].
 - destruct (ZeroBased (literalCost t) x e q) as [n|] eqn:C.
   + injection E as E;subst. exact (priced_zero _ _ _ _ _ _ (literalCost_sound t S) C).
   + apply dec_bound;auto.
 - destruct (narrow t u) as [a|],(narrow t w) as [c|]; inversion E; subst. apply compose;auto.
 - destruct (narrow t u) as [a|],(narrow t w) as [c|]; inversion E; subst. apply Source.choose;auto.
 - exact (loop_cost _ _ _ IH _ E).
 - destruct k as [[[[rk rt]|] [[id [v q]]|]]|];try discriminate E.
   all: first [apply (extended_price t);assumption|apply (no_handler t);[exact S|exact E|exact I]].
 - destruct (with_limits t f xs) as [a|] eqn:G; destruct (narrow t q) as [c|]; inversion E; subst.
   eapply constrained_call; [exact S|exact G|auto].
 - injection E as E;subst;intros s _. rewrite evaluate_unfold;cbn [evaluate_body].
   destruct (clock s =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia.
Qed.
End Price.

Definition refine_entry (t:Table) f :=
 match FLOOKUP installed f with
 | Some (_, (p,_)) =>
   match narrow t p with
   | None => t
   | Some b => if match t f with Some x => x<=?b | None => false end then t else put t f b
   end
 | None => t end.
Definition sweep_table (t:Table) := fold_left refine_entry ordering t.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma refine_entry_ok t f : @Sound F installed t -> @Sound F installed (refine_entry t f).
Proof.
 intros S. unfold refine_entry.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (narrow t p) as [b|] eqn:B;[|assumption].
 destruct (match t f with Some x => x<=?b | None => false end);[assumption|].
 intros g n. unfold put. destruct (decide (f=g)) as [Z|];[subst g|apply S].
 intros H args q loc ret L. injection H as H;subst.
 unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as L J K;subst.
 exact (narrow_sound _ S _ _ B).
Qed.
Lemma many fs : forall t, @Sound F installed t ->
 @Sound F installed (fold_left refine_entry fs t).
Proof. induction fs;intros;[assumption|apply IHfs,refine_entry_ok;assumption]. Qed.
Theorem sweep_ok t : @Sound F installed t -> @Sound F installed (sweep_table t).
Proof. exact (many ordering t). Qed.
End Price.


Definition refined := sweep_table (put (put fixedTable
 (strlit "ssz_split_var_list") firstList) (strlit "decode_bytes_list") fewerTicks).
Definition directNames := [
 strlit "mem_init";strlit "sha256_init";strlit "keccak_init";strlit "ssz_init";
 strlit "mpt_init";strlit "u256_ws_init";strlit "secp256k1_init";strlit "bn254_init";
 strlit "bls_precompiles_init";strlit "ripemd160_init";strlit "blake2_init";strlit "header_init";
 strlit "evm_init";strlit "fork_init";strlit "alloc";strlit "decode_host_input"].
Definition directPrices := Eval vm_compute in (List.map refined directNames).
Lemma known : List.map refined directNames=directPrices.
Proof. vm_cast_no_check (eq_refl directPrices). Qed.
Set Printing Width 100000.
Eval vm_compute in directPrices.
Definition detail := Eval vm_compute in (List.map refined planNames).
Lemma costs_checked : List.map refined planNames=detail.
Proof. vm_cast_no_check (eq_refl detail). Qed.
Eval vm_compute in detail.
Definition parseAmount := Eval vm_compute in (narrow refined (routine guestFn_decode_host_input)).
Eval vm_compute in parseAmount.
Lemma parse_cost : narrow refined (routine guestFn_decode_host_input)=parseAmount.
Proof. vm_cast_no_check (eq_refl parseAmount). Qed.
Theorem refined_ok {F} : @Sound F installed refined.
Proof.
 apply sweep_ok. refine (put_sound _ _ _ _ _ bytes_code tighter).
 exact (put_sound _ _ _ _ fixed_sound list_code list_price).
Qed.
