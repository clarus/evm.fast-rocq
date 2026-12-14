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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances CrossShift.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields NoReturn BitCount.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
From Galette.cakeml.semantics Require Import ast.
Import asm panLang FrameCode FrameFields.
Implicit Types (k i j n:N).

Definition bits := strlit "u256_bit_length".
Definition bytes := strlit "u256_byte_length".
Definition arg := strlit "a".
Definition limb k := RField k (ref arg).
Definition arm idx slot k := If (nz (limb idx))
 (DecCall slot One BitCount.bits [limb idx]
  (panLang.Return (Op Add [lit k;ref slot]))) Skip.
Definition size := Seq (arm 3 (strlit "n3") 192)
 (Seq (arm 2 (strlit "n2") 128)
 (Seq (arm 1 (strlit "n1") 64) (Call None BitCount.bits [limb 0]))).
Definition byte_code := DecCall BitCount.count One bits [ref arg]
 (panLang.Return (panLang.Shift Lsr (Op Add [ref BitCount.count;lit 7]) (lit 3))).
Lemma bit_entry : FLOOKUP installed bits=binding guestFn_u256_bit_length.
Proof. vm_cast_no_check (eq_refl (binding guestFn_u256_bit_length)). Qed.
Lemma byte_entry : FLOOKUP installed bytes=binding guestFn_u256_byte_length.
Proof. vm_cast_no_check (eq_refl (binding guestFn_u256_byte_length)). Qed.
Definition small_return k p := forall s v t,proper s->run p s (Some (panSem.Return v)) t->small v k.
Lemma branch idx slot k q : k<=192 -> small_return 256 q->small_return 256 (Seq (arm idx slot k) q).
Proof.
 intros U Q s v t P E. destruct (Unpack.separate _ _ _ _ _ E) as [[_ H]|(u&H&G)].
 - destruct (FrameFields.fork _ _ _ _ _ _ H) as (w&_&B).
   destruct (negb _);[|destruct (LoopCases.skip _ _ _ B) as [V0 _];discriminate V0].
   destruct (binding_run _ _ _ _ _ _ _ _ P B)
    as (u&z&(vs&_&K)&[(y&h&->&_&T&_)|(Y&X&_)]).
   + destruct (BitCount.spec _ _ _ _ K) as (x&->&L).
     assert (J:has slot x (Meter.later s slot (V x) u)) by apply WordData.local.
     destruct (LoopCases.ret _ _ _ _ _ (WordData.add _ _ _ _ _ (lit_ok _ k) (var _ _ _ J)) T) as [D _].
     injection D as D. subst v. exists (word_add (W k) x);split;[reflexivity|].
     unfold word_add;rewrite w2n_n2w,natural by lia. change (dimword 64) with (2^64).
     rewrite N.mod_small by lia;lia.
   + subst z;contradiction.
 - exact (Q _ _ _ (outcome_ok _ _ _ _ P H) G).
Qed.
Lemma bit_body : small_return 256 size.
Proof.
 unfold size. do 3 (apply branch;[lia|]).
 intros s v t P H.
 destruct (direct None BitCount.bits [limb 0] _ _ _ P H)
   as (u&z&(vs&_&K)&[(y&->&[D _])|(Y&X&_)]).
 - injection D as D. subst y. destruct (BitCount.spec _ _ _ _ K) as (w&->&B).
   exists w;split;[reflexivity|lia].
 - subst z;contradiction.
Qed.
Theorem bit_size s args v t : proper s->from s bits args (Some (panSem.Return v)) t ->small v 256.
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite bit_entry in A.
 cbn [binding guestFn_u256_bit_length] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>exact (bit_body u _ _ P F) end.
Qed.

Lemma byte_body : small_return 32 byte_code.
Proof.
 intros s v t P E. destruct (binding_run _ _ _ _ _ _ _ _ P E)
    as (u&z&(vs&_&K)&[(y&h&->&_&T&_)|(Y&X&_)]).
 - destruct (bit_size _ _ _ _ P K) as (x&->&L).
   set (s0:=Meter.later s BitCount.count (V x) u) in *.
   assert (J:has BitCount.count x s0) by apply WordData.local.
   pose proof (WordData.add _ _ _ _ _ (var _ _ _ J) (lit_ok s0 7)) as A.
   assert (B:gives s0 (panLang.Shift Lsr (Op Add [ref BitCount.count;lit 7]) (lit 3))
       (word_lsr (plus x 7) 3)).
   { unfold gives in *. cbn [eval lit]. cbn [eval lit] in A. rewrite A. reflexivity. }
   destruct (LoopCases.ret _ _ _ _ _ B T) as [D _].
   injection D as D. subst v. exists (word_lsr (plus x 7) 3);split;[reflexivity|].
   rewrite BitCount.numeric,Cyclic.small_add by lia. lia.
 - subst z;contradiction.
Qed.
Theorem byte_size s args v t : proper s->from s bytes args (Some (panSem.Return v)) t ->small v 32.
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite byte_entry in A.
 cbn [binding guestFn_u256_byte_length] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>exact (byte_body u _ _ P F) end.
Qed.
