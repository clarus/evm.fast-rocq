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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop QuadYield.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad) (i j k:varname).
Definition shift i := panLang.RStruct [part 0 (ref i);part 1 (ref i);part 2 (ref i);rest 3 (ref i)].
Definition inside i j := Seq (Assign Local i (shift i)) (written j (strlit "mod_half") [ref j;ref modulusName]).
Definition guard i := even (ref i).
Definition peek i s := match FLOOKUP (locals s) i with
 |Some (panSem.RStruct [Val (Word a);Val (Word b);Val (Word c);Val (Word d)])=>Some (value (mk a b c d))
 | _=>None end.
Definition at_key s i x := contains s i (repr x).
Lemma found s i x : at_key s i x ->peek i s=Some (value x).
Proof. unfold at_key,contains,peek. intros H;rewrite H;destruct x;reflexivity. Qed.
Lemma has_key s i n : peek i s=Some n ->exists x,at_key s i x /\ n=value x.
Proof.
 unfold peek. destruct (FLOOKUP _ _) as [[|xs|]|] eqn:E;try discriminate E;try discriminate.
 destruct xs as [|[[a]| | ] [|[[b]| | ] [|[[c]| | ] [|[[d]| | ] [|z xs]]]]];try discriminate.
 intros H;injection H as H;subst. exists (mk a b c d);split;[exact E|reflexivity].
Qed.
Lemma numeric x : value (half x)=value x/2.
Proof.
 unfold value;cbn [half l0 l1 l2 l3]. rewrite !combined,down. unfold Limb.base;lia.
Qed.
Lemma parity x : value x mod 2=w2n (l0 x) mod 2.
Proof. unfold value,Limb.base;lia. Qed.
Lemma test s i x : at_key s i x -> Contract.test s (guard i) (value x mod 2=?0).
Proof.
 intros A. rewrite parity. apply condition. unfold at_key,contains in A.
 unfold gives;cbn [eval ref];rewrite A;reflexivity.
Qed.
Lemma shifted s i x : at_key s i x -> eval s (shift i)=Some (repr (half x)).
Proof.
 unfold at_key,contains. intros A. cbn [shift part rest eval ref OPT_MMAP];rewrite A;reflexivity.
Qed.
Lemma typed i s v : eval s (shift i)=Some v ->shape_of v=components.
Proof.
 change ((match OPT_MMAP (eval s) [part 0 (ref i);part 1 (ref i);part 2 (ref i);rest 3 (ref i)] with
 |Some vs=>Some (panSem.RStruct vs)|_=>None end)=Some v ->shape_of v=components).
 cbn [OPT_MMAP].
 destruct (eval s (part 0 _)) as [a|] eqn:A;[|discriminate].
 destruct (eval s (part 1 _)) as [b|] eqn:B;[|discriminate].
 destruct (eval s (part 2 _)) as [c|] eqn:C;[|discriminate].
 destruct (eval s (rest 3 _)) as [d|] eqn:D;[|discriminate].
 intros E;injection E as E;subst v. unfold part in A,B,C.
 destruct (operator _ _ _ _ A) as [a0 ->],(operator _ _ _ _ B) as [b0 ->],(operator _ _ _ _ C) as [c0 ->].
 change (eval s (panLang.Shift ast.Lsr (RField 3 (ref i)) (lit 1))=Some d) in D.
 remember (RField 3 (ref i)) as e in D. cbn [eval lit] in D.
 destruct (eval s e) as [[[w]| | ]|];try discriminate D.
 injection D as D;subst;reflexivity.
Qed.
Lemma initial i s t : evaluate (Assign Local i (shift i),s)=(None,t) ->
 exists x,at_key s i x /\ t=set_var i (repr (half x)) s.
Proof.
 intros E;pose proof E as F. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (shift i)) as [v|] eqn:G;[|discriminate E].
 unfold is_valid_value,lookup_kvar in E. cbn beta iota in E.
 destruct (FLOOKUP (locals s) i) as [u|] eqn:U;[|discriminate E].
 destruct (bool_decide _) eqn:T;[|discriminate E]. apply bool_decide_spec in T.
 rewrite (typed _ _ _ G) in T.
 destruct (four_shape u (eq_sym T)) as (a&b&c&d&->).
 set (x:=mk a b c d). exists x. split;[exact U|].
 exact (written_value _ _ _ _ _ (shifted _ _ x U) F).
Qed.
