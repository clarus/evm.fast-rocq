(** Source semantics to a zero-residual clock witness, preserving outcome
    and observable events. No assumption on input length. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable.
Open Scope hol_string_scope.
Open Scope N_scope.

Definition final_out (r : option (result 64)) (o : outcome) :=
 match r with Some (FinalFFI e) => o = FFI_outcome e
 | Some (panSem.Return _) => o = Success | _ => False end.
Definition Minimal {F} (s : state 64 F) f k out events :=
 exists r t, evaluate (Call None f [],set_clock k s) = (r,t) /\
 clock t = 0 /\ final_out r out /\ io_events (ffi t) = events.
Lemma picked {A} `{Inhabited A} (P : A -> Prop) x : some P = Some x -> P x.
Proof.
 unfold some. destruct (classical_dec _) as [Ex|_]; [|discriminate].
 intros E; injection E as <-. apply select_spec, Ex.
Qed.
Theorem minimal_run {F} (s : state 64 F) f out events :
 semantics s f = Terminate out events -> exists k, Minimal s f k out events.
Proof.
 unfold semantics; cbv zeta.
 destruct (classical_dec _); [discriminate|].
 destruct (some _) as [res|] eqn:E; [|discriminate].
 intro G; subst res; apply picked in E.
 destruct E as (j&t&r&o&H&G&K). injection K as K1 K2. subst o.
 assert (D : r <> Some TimeOut) by (intro A; subst r; exact G).
 destruct (evaluate_min_clock _ _ _ _ (conj H D)) as [k R].
 rewrite set_clock_set_clock in R. exists k,r,(set_clock 0 t).
 split; [exact R|]. split; [reflexivity|]. split; [exact G|symmetry;exact K2].
Qed.

Definition ready i (s : state 64 HostMemory) :=
 exists structs, decs_stcnames [] guestAst = Some structs /\
 evaluate_decls (set_structs structs (sourceInitialState i)) guestAst = Some s.
Lemma ready_code i s : ready i s -> code s = installed.
Proof.
 intros (ctx&_&E). exact (install_correct _ _ _ E).
Qed.
Definition entryName := strlit "main".
Theorem source_witness i out events :
 sourceBehaviour i = Terminate out events ->
 exists s k, ready i s /\ code s = installed /\ Minimal s entryName k out events.
Proof.
 unfold sourceBehaviour,semantics_decls.
 destruct (decs_stcnames [] guestAst) as [ctx|] eqn:E; [|discriminate].
 destruct (evaluate_decls _ _) as [s|] eqn:G; [|discriminate].
 intros A; destruct (minimal_run _ _ _ _ A) as [k K].
 assert (B : ready i s) by (exists ctx; auto).
 exists s,k; split; [exact B|]. split; [exact (ready_code _ _ B)|exact K].
Qed.

Definition EntryBudget b :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events -> k <= b.
Lemma from_clock_cost b : @Cost HostMemory installed (Call None entryName []) b -> EntryBudget b.
Proof.
 intros H i _ s R k o e _ (r&t&A&B&_).
 specialize (H (set_clock k s) (ready_code i s R)). rewrite A in H.
 cbn [snd clock set_clock] in H. lia.
Qed.
Print Assumptions source_witness.
