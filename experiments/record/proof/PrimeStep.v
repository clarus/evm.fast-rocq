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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad).
Definition prime := mk (W 18446744073709551615) (W 4294967295) (W 0) (W 18446744069414584321).
Definition constant : exp 64 := panLang.RStruct [lit 18446744073709551615;lit 4294967295;lit 0;lit 18446744069414584321].
Definition rName := strlit "r".
Definition cName := strlit "c".
Definition sa := strlit "sa".
Definition ltp := strlit "ltp".
Definition fields := panLang.RStruct [RField 0 (ref sa);RField 1 (ref sa);RField 2 (ref sa);RField 3 (ref sa)].
Definition grow := DecCall sa (Comb [One;One;One;One;One]) (strlit "u256_add_carry") [ref rName;constant]
 (Seq (Assign Local rName fields) (Assign Local cName (Op Add [ref cName;RField 4 (ref sa)]))).
Definition shrink := DecCall ltp One (strlit "u256_lt") [ref rName;constant]
 (Seq (written rName (strlit "u256_sub") [ref rName;constant])
 (Assign Local cName (Op Sub [ref cName;ref ltp]))).
Lemma literal s y : read s constant (repr y) -> y=prime.
Proof. intros H. exact (QuadCall.unique s constant y prime H eq_refl). Qed.
Definition stored s x := contains s rName (repr x).
Definition up x := Limb.result x prime (W 0).
Definition carry x := flag x prime (W 0).
Lemma addition s t w : proper s -> has cName w s -> evaluate (grow,s)=(None,t) ->
 exists x,stored s x /\ stored t (up x) /\ has cName (word_add w (carry x)) t.
Proof.
 intros P C E. unfold grow in E.
 destruct (Carried.action _ _ _ _ _ _ _ E) as (v&u&k&->&F&D&G).
 destruct (F _ _ (carried s (ref rName) constant P)) as (x&y&R&Y&->).
 apply literal in Y;subst y. exists x;split;[exact R|].
 set (m:=Carried.update s sa (QuadCall.add x prime) u) in *.
 destruct (AtZero.join _ _ _ _ G) as [h [J K]].
 assert (A:eval m fields=Some (repr (up x))) by reflexivity.
 pose proof (written_value _ _ _ _ _ A J) as V;subst h.
 set (n:=set_var rName (repr (up x)) m) in *.
 assert (B:has cName w n).
 { do 2 (apply fresh_scope;[discriminate|]);exact C. }
 assert (T:gives n (RField 4 (ref sa)) (carry x)) by reflexivity.
 pose proof (DigitFlow.assigned _ _ _ _ _ (WordData.add _ _ _ _ _ (WordData.var _ _ _ B) T) K) as U;subst k.
 split;[unfold stored,contains|unfold has];
 [rewrite (restored rName sa _ _ ltac:(discriminate))|rewrite (restored cName sa _ _ ltac:(discriminate))];reflexivity.
Qed.
Lemma subtraction s t w : proper s -> has cName w s -> evaluate (shrink,s)=(None,t) ->
 exists x,stored s x /\ stored t (difference x prime) /\ has cName (word_sub w (less x prime)) t.
Proof.
 intros P C E. unfold shrink in E.
 destruct (Carried.action _ _ _ _ _ _ _ E) as (v&u&k&->&F&D&G).
 destruct (F _ _ (smaller s (ref rName) constant P)) as (x&y&R&Y&->).
 apply literal in Y;subst y. exists x;split;[exact R|].
 set (m:=Carried.update s ltp (QuadCall.compare x prime) u) in *.
 destruct (AtZero.join _ _ _ _ G) as [h [J K]].
 destruct (Carried.direct _ _ _ _ _ J) as (a&b&->&A).
 destruct (A _ _ (QuadCall.minus m (ref rName) constant (D P))) as (z&y&Z&Y&->).
 apply literal in Y;subst y.
 assert (L:z=x).
 { apply (QuadCall.unique m (ref rName));[exact Z|].
   unfold read;cbn [eval ref]. unfold m,Carried.update.
   rewrite (Carried.other rName ltp _ _ ltac:(discriminate));exact R. }
 subst z. set (n:=Carried.update m rName (QuadCall.sub x prime) b) in *.
 assert (B:has cName w n).
 { unfold n,Carried.update. apply fresh_scope;[discriminate|].
   change (has cName w m). apply fresh_scope;[discriminate|exact C]. }
 assert (T:has ltp (less x prime) n) by reflexivity.
 pose proof (DigitFlow.assigned _ _ _ _ _ (WordData.sub _ _ _ _ _ (WordData.var _ _ _ B) (WordData.var _ _ _ T)) K) as U;subst k.
 split;[unfold stored,contains|unfold has];
 [rewrite (restored rName ltp _ _ ltac:(discriminate))|rewrite (restored cName ltp _ _ ltac:(discriminate))];reflexivity.
Qed.
