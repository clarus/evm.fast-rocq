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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope ClassRates ClassFollow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

From Candidate.Round Require Import Affine Access.
Definition block := at_fn guestFn_execute_block 0.
Definition address : exp 64 :=
 Op asm.Add [Var Local (strlit "ptxs"); Panop panLang.Mul [Var Local (strlit "i");panLang.Const (n2w 16)]].

Theorem stride e p x d : 0<d<=hi -> touch p x -> shifts p x d ->
 times (While e p) (slots d).
Proof.
 intros [P U] T S. apply (ranked _ _ (fun s=>1+room (observed (dec_clock s) x) d)).
 split;[intros;apply room_cap,P|].
 intros s C G;split;[lia|]. intros r t E R.
 destruct (Affine.step _ _ _ _ U T S s C G _ _ E R) as [J D0].
 rewrite D0. apply N.add_lt_mono_l,room_drop;assumption.
Qed.
Theorem span : times block (slots 16).
Proof.
 cbn [block at_fn loops routine guestFn_execute_block panLang.body List.nth List.app].
 eapply (stride _ _ address 16).
 - unfold hi;lia.
 - apply dec_call_read,word_read.
 - apply (sum_shifts _ _ _ 0 (1*16));[apply fixed_var|apply (mul_shifts _ _ 1 16), (shift_var _ _ 1)];
   vm_compute;reflexivity.
Qed.
Definition frame_cap := 2^46.
Definition tariffs := [(block,slots 16);(Allowances.frames,frame_cap)].
Definition predicted := Eval vm_compute in (ClassFollow.result observe_all tariffs frameWeight).
Eval vm_compute in (slots 16,predicted).
