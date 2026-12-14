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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory InsertWork InsertDescent InsertChoice InsertStore InsertTurn Quiet Rate InverseScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Lemma skip s t : Echo.erase s=Echo.erase t ->InsertState.tag s=InsertState.tag t.
Proof. intro H;exact (f_equal InsertState.tag H). Qed.
Lemma loop_price (b:N) : Meter.finite InsertLocal.step b ->
 Scoped.scoped start (While (Octets.nz go) InsertLocal.step) ((2+InsertState.total)*(1+b)).
Proof.
 intros M s r t P V E R. destruct (FiniteWalk.account _ _ _ M _ _ _ P E R) as (n&A&B).
 pose proof (Orbit.count (Octets.nz go) InsertLocal.step start dead InsertState.ready track
   InsertState.tag InsertState.total ident InsertState.join sink advance lock bounded skip distinguish s n P V A) as D.
 eapply N.le_trans;[exact B|apply N.add_le_mono_r,N.mul_le_mono_r;lia].
Qed.
Definition zeroed s:=has out (W 0) s.
Lemma begin s v : zeroed s->eval s (lit 0)=Some v->start (set_var slot v s).
Proof.
 intros H E. change (Some (V (W 0))=Some v) in E;injection E as U;subst v.
 split;[|exists (W 0);apply fresh_scope;[discriminate|exact H]].
 intros a b A _ X _. exfalso;apply X;exact (InsertStore.equal _ _ _ _ A (WordData.local _ _ _)).
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn__mpt_insert_node) b}.
Proof.
 eexists. cbn [routine guestFn__mpt_insert_node body].
 eapply (Scoped.no_test (fun _=>True));[intros;exact Logic.I|].
 eapply (Scoped.dec _ zeroed);[intros s v _ E;injection E as E;subst v;apply WordData.local|].
 eapply (Scoped.dec _ start);[exact begin|].
 eapply (Scoped.dec _ start);[intros s v A _;apply create;try discriminate;exact A|].
 eapply (Scoped.seq _ (fun _=>True));[eapply loop_price;Rate.derive inverses_ok|intros;exact Logic.I|].
 apply Scoped.weaken. Rate.derive inverses_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "_mpt_insert_node") fee.
Proof.
 eapply Meter.assign;[exact code__mpt_insert_node|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
