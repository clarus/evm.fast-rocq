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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom HeapFlow HeapTest.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Lemma add f fs : safe f -> valid fs -> valid (f::fs).
Proof.
 intros A B g H. cbn [marked List.existsb] in H.
 apply Bool.orb_true_iff in H as [E|E];[apply bool_decide_spec in E;subst;exact A|exact (B _ E)].
Qed.
Definition start := [HeapRoom.name;trapName].
Lemma initial : valid start.
Proof.
 apply add;[exact HeapFlow.allocator|apply add;[exact HeapFlow.panic|]].
 intros f H;discriminate H.
Qed.
Definition clean fs f := match FLOOKUP installed f with
 | Some (_, (p,_))=>inspect fs p
 | _=>false end.
Lemma sound fs f : valid fs -> clean fs f=true -> safe f.
Proof.
 intros V H args p loc ret E s v t C F. unfold clean in H;unfold lookup_code in E.
 destruct (FLOOKUP _ _) as [[ps [q sh]]|];[|discriminate E].
 destruct (_ && _)%bool;[|discriminate E]. injection E as Q T R;subst.
 exact (HeapTest.sound _ V _ H _ _ _ C F I).
Qed.
Fixpoint verify fs extra :=
 match extra with
 | [] =>true | f::l => (clean fs f && verify (f::fs) l)%bool end.
Fixpoint extend fs (extra:list funname) :=
 match extra with []=>fs | f::l=>extend (f::fs) l end.
Lemma checked fs extra : valid fs -> verify fs extra=true -> valid (extend fs extra).
Proof.
 revert fs;induction extra as [|f l IH];intros fs A H;[exact A|].
 cbn [verify] in H. apply Bool.andb_true_iff in H as [U V].
 apply IH;[apply add;[exact (sound _ _ A U)|exact A]|exact V].
Qed.
Definition candidates := [strlit "scratch_mark";
 strlit "scratch_release";
 strlit "memcpy";
 strlit "memzero";
 strlit "memeq";
 strlit "bswap64";
 strlit "rlp_fail";
 strlit "tx_is_blob";
 strlit "scratch_alloc";
 strlit "u256_from_be";
 strlit "rlp_read_length";
 strlit "rlp_item_header";
 strlit "rlp_item_total_unchecked";
 strlit "_rlp_validate_items_body";
 strlit "rlp_validate_items";
 strlit "rlp_item_total";
 strlit "rlp_list_count";
 strlit "rlp_item";
 strlit "rlp_list_to_slices";
 strlit "rlp_decode_fully";
 strlit "tx_scalar_item";
 strlit "tx_bytes_item";
 strlit "tx_fixed_bytes";
 strlit "tx_to_item";
 strlit "tx_list_item";
 strlit "tx_scalar_u256";
 strlit "tx_scalar_word";
 strlit "decode_access_list";
 strlit "decode_blob_hashes";
 strlit "decode_authorizations"].
Definition base := extend start candidates.
Theorem base_ok : valid base.
Proof.
 apply checked;[exact initial|].
 vm_cast_no_check (eq_refl true).
Qed.
Ltac derive ok :=
 lazymatch goal with
 | |- flow ?p => let t:=type of ok in lazymatch t with valid ?fs =>
 exact (HeapTest.sound _ ok p (eq_refl true <: inspect fs p=true)) end
 end.
Ltac call ok :=
 lazymatch goal with
 | |- safe ?f => let t:=type of ok in lazymatch t with valid ?fs =>
 exact (ok f (eq_refl true <: marked fs f=true)) end
 end.
