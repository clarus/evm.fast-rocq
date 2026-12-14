(** Selected stages charge disjoint parts of the actual execution. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src.list Require Import extra.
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
From Candidate Require Import Tight ChargedTrace TraceProof TraceRun.
(** The stack is newest first. An outer phase wins when a procedure
    belongs to several phases through its ancestors. *)
Inductive Phase := Startup | Decode | HashTree | CheckBlock | FinalizeBlock
                 | SystemTx | ReadTx | ApplyTx | Report.
Scheme Equality for Phase.
Definition classify (f:funname) : Phase :=
 if bool_decide (f=strlit "decode_host_input") then Decode else
 if bool_decide (f=strlit "htr_new_payload_request") then HashTree else
 if bool_decide (f=strlit "verify_stateless_new_payload") then CheckBlock else
 if bool_decide (f=strlit "execute_block") then FinalizeBlock else
 if bool_decide (f=strlit "process_unchecked_system_transaction") ||
    bool_decide (f=strlit "process_general_purpose_requests") then SystemTx else
 if bool_decide (f=strlit "decode_transaction") then ReadTx else
 if bool_decide (f=strlit "process_transaction") then ApplyTx else
 if bool_decide (f=strlit "serialize_result") || bool_decide (f=strlit "output_write")
 then Report else Startup.
Definition refine old child :=
 match old,child with
 | Startup,_ => child
 | CheckBlock,FinalizeBlock => FinalizeBlock
 | FinalizeBlock,SystemTx => SystemTx
 | FinalizeBlock,ReadTx => ReadTx
 | FinalizeBlock,ApplyTx => ApplyTx
 | _,_ => old end.
Fixpoint phase (c:ContextStack) : Phase :=
 match c with [] => Startup | f::r => refine (phase r) (classify f) end.
Definition cell (e:Entry) := phase (fst e).
Example user_frame :
 phase [strlit "bls_fp_mul"; strlit "run_frames"; strlit "process_transaction";
        strlit "execute_block"; strlit "run_attempt"; strlit "verify_stateless_new_payload"; strlit "main"] = ApplyTx.
Proof. vm_compute;reflexivity. Qed.
Example system_frame :
 phase [strlit "bls_fp_mul"; strlit "run_frames"; strlit "process_general_purpose_requests";
        strlit "execute_block"; strlit "run_attempt"; strlit "verify_stateless_new_payload"; strlit "main"] = SystemTx.
Proof. vm_compute;reflexivity. Qed.
Definition count_by {A:Type} (key:Entry->A) (test:A->bool) (events:list Entry) :=
 ticks (List.filter (fun x=>test (key x)) events).
Definition cost (p:Phase) (xs:list Entry) :=
 count_by cell (fun c=>Phase_beq p c) xs.
Definition combined (b:Phase->N) :=
 b Startup+b Decode+b HashTree+b CheckBlock+b FinalizeBlock+b SystemTx+b ReadTx+b ApplyTx+b Report.
Definition snapshot xs p := cost p xs.
Lemma advance p a xs :
 cost p (a::xs) = (if Phase_beq p (cell a) then 1 else 0)+cost p xs.
Proof.
 unfold cost,count_by. cbn [List.filter]. destruct (Phase_beq _ _);[apply tickone|lia].
Qed.
Theorem conservation xs : combined (snapshot xs) = ticks xs.
Proof.
 induction xs as [|a xs IH];[reflexivity|].
 unfold combined,snapshot in *. rewrite !advance,tickone. destruct (cell a);cbn [Phase_beq];lia.
Qed.
Theorem discrimination xs :
 count_by snd (fun r=>match r with Enter=>true|_=>false end) xs+
 count_by snd (fun r=>match r with Iterate=>true|_=>false end) xs+
 count_by snd (fun r=>match r with Explicit=>true|_=>false end) xs=ticks xs.
Proof.
 induction xs as [|[st []] xs IH];[reflexivity|..];
 unfold count_by in *;cbn [List.filter snd];rewrite !tickone;lia.
Qed.
