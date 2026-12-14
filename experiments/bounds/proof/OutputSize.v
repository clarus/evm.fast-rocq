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
Lemma serial_code : FLOOKUP installed (strlit "serialize_result")=binding guestFn_serialize_result.
Proof. exact (eq_refl (binding guestFn_serialize_result) <: FLOOKUP installed (strlit "serialize_result")=binding guestFn_serialize_result). Qed.
Lemma serial_price : predict readyTable (routine guestFn_serialize_result)=Some 36.
Proof. vm_cast_no_check (eq_refl (Some 36)). Qed.
Definition outLength := Op Add [Var Local lim;panLang.Const (n2w 1)] : exp 64.
Definition serialValue (z:v 64) := z=ValWord (n2w 43).
Local Opaque installed readyTable.
Section Length.
Context {F : Type}.
Theorem serializer : @post F (fun _=>True) (routine guestFn_serialize_result) serialValue.
Proof.
 cbn [routine guestFn_serialize_result body].
 do 5 (apply step;[no_result|auto|]).
 intros s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E.
 destruct (_ <=? _) in E;[|discriminate E]. injection E as E U;subst;reflexivity.
Qed.
Lemma actual_write (s:state 64 F) e : code s=installed -> has lim (n2w 43) s ->
 clock s<=45+clock (snd (evaluate (Call (Some (None,None)) (strlit "output_write") [e;outLength],s))).
Proof.
 intros C H. unfold has in H.
 assert (D:eval s outLength=Some (ValWord (n2w 44))).
 { cbn [outLength eval OPT_MMAP]. rewrite H. reflexivity. }
 rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|] eqn:Q;[|cbn [snd];lia].
 rewrite C. destruct (lookup_code installed _ args) as [[q [lc ret]]|] eqn:K;[|cbn [snd];lia].
 cbn [OPT_MMAP] in Q. rewrite D in Q. destruct (eval s e);[|discriminate Q].
 injection Q as Q;subst args.
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 unfold lookup_code in K. rewrite output_installed in K. cbn [binding guestFn_output_write] in K.
 destruct (_ && _)%bool in K;[|discriminate K]. injection K as A J R;subst q lc ret.
 rewrite fix_clock_evaluate.
 match goal with |- context[evaluate (?p,?v)] =>
   assert (X : number lim v<=44) by reflexivity;
   pose proof (@write_linear F 44 v C X) as G;
   change p with (routine guestFn_output_write);destruct (evaluate (routine guestFn_output_write,v)) as [[res|] u]
 end; [destruct res|];cbn [snd clock dec_clock set_clock set_locals empty_locals] in *;try lia.
 destruct (negb _);cbn [snd clock set_locals];lia.
Qed.
Theorem report_result args a b e f x y z t v :
 @Cost F installed
   (DecCall lim One (strlit "serialize_result") args
    (Seq (StoreByte a b)
      (Seq (Call (Some (None,None)) (strlit "output_write") [e;outLength])
       (Seq (panLang.ExtCall f x y z t) (panLang.Return v))))) 82.
Proof.
 change 82 with (1+36+45).
 eapply through_result;[exact serial_code|exact (predict_sound _ ready_sound _ _ serial_price)|exact serializer|].
 intros s w C W V. unfold serialValue in W;subst w.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (StoreByte a b,s)) as [[r|] m] eqn:E;
  destruct (byte_store a b _ _ _ E) as (L&M&_).
 - cbn [snd];lia.
 - assert (K:code m=installed) by exact (same_code _ _ _ _ _ E C).
   assert (J:has lim (n2w 43) m) by (unfold has;rewrite M;assumption).
   pose proof (actual_write m e K J) as P.
   rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
   destruct (evaluate (Call _ _ _,m)) as [[r|] u] eqn:G;cbn [snd] in P.
   + cbn [snd];lia.
   + pose proof (@charge_sound F installed blank b_sound
       (Seq (panLang.ExtCall f x y z t) (panLang.Return v)) 0 eq_refl u
       (same_code _ _ _ _ _ G K));lia.
Qed.
End Length.
