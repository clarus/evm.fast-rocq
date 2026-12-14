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
From Candidate.Round Require Import Mapped WordData Under Contract Invoke Iteration Cyclic Affine Access NormalBits ShiftMask NormalCount RecordIO DigitStore DigitLength LastDigit DigitBounds DigitCall DigitFlow DigitMemory DigitState.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
From Galette.cakeml.semantics Require Import ast.
Import asm panLang.
Implicit Types (a w z:word 64).
Definition vn := strlit "vn".
Definition un := strlit "un".
Definition vtop := strlit "vtop".
Definition dest n := 144+(n-1)*8.
Definition at_end x := cell (ref x) (Op Sub [ref lim;lit 1]).
Definition at_i x := cell (ref x) (ref ix).
Definition shiftd x := panLang.Shift Lsl (panLang.Load One x) (ref ShiftMask.count).
Definition low y := Op And [y;lit 4294967295].
Definition mix x y := low (Op Or [shiftd x;y]).
Definition high w := 2^31<=w2n w<2^32.
Lemma top_at s a n : 1<=n<=8 -> has vp (plus a 560) s -> has lim (W n) s ->
 gives s (at_end vp) (plus a (top n)).
Proof.
 intros L H K. apply address;[exact H|]. apply sub_n;[exact K|apply lit_ok|lia|lia].
Qed.
Definition determined s e w := forall v,eval s e=Some v -> v=V w.
Lemma head_at s a n d : 1<=n<=8 -> has vp (plus a 560) s -> has lim (W n) s ->
 saved a (top n) (W d) s -> determined s (panLang.Load One (at_end vp)) (W d).
Proof.
 intros L H K Y v E;exact (inspected _ _ _ _ _ (top_at _ _ _ L H K) Y E).
Qed.
Lemma known_shift s x n j :
 determined s x (W n) -> has ShiftMask.count (W j) s -> j<64 ->
 determined s (panLang.Shift Lsl x (ref ShiftMask.count)) (W (n*2^j)).
Proof.
 intros D A B v E. destruct (eval s x) as [y|] eqn:H.
 - specialize (D _ H);subst y. pose proof (shift_e s x (ref ShiftMask.count) _ _ H A B) as K.
   unfold gives in K;rewrite shift_pow in K by assumption. rewrite K in E;congruence.
 - cbn [eval] in E;rewrite H in E;discriminate E.
Qed.
Lemma upper s x y w v : determined s x w -> high w ->
 eval s (low (Op Or [x;y]))=Some v -> exists z,v=V z /\ high z.
Proof.
 intros D H E. destruct (eval s x) as [a|] eqn:A;[specialize (D _ A);subst a|].
 - destruct (eval s y) as [[[z]| | ]|] eqn:B;
     try (cbn [low eval OPT_MMAP lit] in E;rewrite A,B in E;discriminate E).
   assert (K:gives s (Op Or [x;y]) (word_or w z)).
   { unfold gives;cbn [eval OPT_MMAP];rewrite A,B.
     change (Some (V (word_or w (word_or z (W 0))))=Some (V (word_or w z))).
     unfold W;rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));reflexivity. }
   pose proof (and_e _ _ _ _ _ K (lit_ok s 4294967295)) as O. unfold gives in O.
   unfold low in E;rewrite O in E;injection E as E;subst v. eexists;split;[reflexivity|apply NormalBits.combine;exact H].
 - cbn [low eval OPT_MMAP lit] in E;rewrite A in E;discriminate E.
Qed.
Lemma mixture s a n d j y v : has vp (plus a 560) s -> has ix (W (n-1)) s ->
 has ShiftMask.count (W j) s -> tight d j 1 -> saved a (top n) (W d) s ->
 eval s (mix (at_i vp) y)=Some v -> exists z,v=V z /\ high z.
Proof.
 intros X I S [L T] D E. eapply upper;[| |exact E].
 - eapply known_shift with (j:=j) (n:=d);[|exact S|lia].
   intros u H;exact (inspected _ _ _ _ _ (address s a (n-1) 560 (ref vp) (ref ix) X I) D H).
 - unfold high;rewrite natural by (change (2^31<=d*2^j<2^32) in T;lia);exact T.
Qed.
