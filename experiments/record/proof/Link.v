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
From Candidate.Round Require Import Mapped WordData Access Octets FiniteWalk.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
From Galette.cakeml.semantics Require Import ast.
Import asm panLang.
Implicit Types (m:bool) (w z b:word 64).
Definition n := strlit "n".
Definition bit := strlit "b".
Definition parent := strlit "p".
Definition nodes := strlit "nodes".
Definition key := strlit "key".
Definition lastKey m := if m then strlit "d" else strlit "keybits".
Definition probe m := if m then NotLower else asm.Equal.
Definition slot d := Op Add [ref nodes;Panop Mul [ref n;lit 32];lit d].
Definition get d := panLang.Load One (slot d).
Definition check m := Cmp (probe m) (ref bit) (ref (lastKey m)).
Definition direction :=
 Cmp asm.Equal (Op And [panLang.Shift Lsr
 (LoadByte (Op Add [ref key;panLang.Shift Lsr (ref bit) (lit 3)]))
 (Op Sub [lit 7;Op And [ref bit;lit 7]]);lit 1]) (lit 0).
Definition choose := If direction (Assign Local n (get 8)) (Assign Local n (get 16)).
Definition select m := if m then Seq (Assign Local parent (ref n)) choose else choose.
Definition trace m := Dec bit One (get 24)
 (Seq (If (check m) Break panLang.Skip) (select m)).
Definition start s b := set_var bit (V b) (dec_clock s).
Definition middle m s b w := if m then set_var parent (V w) (start s b) else start s b.
Definition edge s z := set_var n (V z) s.
Definition close s t := set_locals (res_var (locals t) (bit,FLOOKUP (locals s) bit)) t.
Definition off w := if negb (bool_decide (w=n2w 0)) then 8 else 16.
Definition arc m s w b z :=
 gives (dec_clock s) (get 24) b /\
 (exists v:word 64,gives (start s b) (check m) v /\ negb (bool_decide (v=n2w 0))=false) /\
 (exists v:word 64,gives (middle m s b w) direction v /\
    gives (middle m s b w) (get (off v)) z).
Definition valid m s := m=true -> is_valid_value s Local parent (V (W 0))=true.
Definition guard := nz n.
Lemma head s w : has n w s -> forall z,is_valid_value s Local n (V z)=true.
Proof.
 intros A z;unfold has in A;unfold is_valid_value,lookup_kvar;rewrite A;unfold bool_decide; destruct (decide _) as [|F];[reflexivity|exfalso;apply F;reflexivity].
Qed.
Lemma store s w b : has n w s -> has n w (start s b).
Proof.
 intros A. unfold has. cbn [start set_var set_locals dec_clock set_clock locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);[discriminate|exact A].
Qed.
Lemma step s w b m : has n w s -> has n w (middle m s b w).
Proof.
 intros A. destruct m;[|apply store;exact A].
 change (has n w (set_var parent (V w) (start s b))).
 unfold has. cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[discriminate|exact (store s w b A)].
Qed.
Lemma kept m s w b : valid m s -> m=true -> is_valid_value (start s b) Local parent (V w)=true.
Proof.
 intros A T;specialize (A T). unfold is_valid_value,lookup_kvar in A.
 unfold is_valid_value,lookup_kvar;cbn [start set_var set_locals dec_clock set_clock locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);[discriminate|exact A].
Qed.
Lemma direction_ok s v z w :
 has n w s -> gives s direction v -> gives s (get (off v)) z ->
 evaluate (choose,s)=(None,edge s z).
Proof.
 intros A E F. unfold gives,V,ValWord in E. unfold gives in F. unfold choose,off in *.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite E.
 destruct (negb _);rewrite evaluate_unfold;cbn [evaluate_body];rewrite F,(head _ _ A z);reflexivity.
Qed.
Lemma execute m s w b z :
 has n w s -> valid m s -> arc m s w b z ->
 evaluate (trace m,dec_clock s)=(None,close s (edge (middle m s b w) z)).
Proof.
 intros A T [G [[l [L B]] [v [D C]]]].
 assert (Y:evaluate (select m,start s b)=(None,edge (middle m s b w) z)).
 { pose proof (direction_ok _ _ _ _ (step _ _ _ m A) D C) as U.
   destruct m;[|exact U]. unfold select. rewrite evaluate_unfold;cbn [evaluate_body].
   rewrite fix_clock_evaluate,evaluate_unfold;cbn [evaluate_body].
   pose proof (WordData.var _ _ _ (store _ _ b A)) as Q. unfold gives in Q;rewrite Q,(kept _ _ w b T eq_refl);exact U. }
 unfold trace. rewrite evaluate_unfold;cbn [evaluate_body].
 unfold gives,V,ValWord in G,L. rewrite G. assert (O:bool_decide (One=One)=true) by (unfold bool_decide; destruct (decide (One=One));congruence). cbn [shape_of]. rewrite O.
 change ((let '(r,t):=evaluate (Seq (If (check m) Break panLang.Skip) (select m),start s b) in
   (r,close s t))=(None,close s (edge (middle m s b w) z))).
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate,evaluate_unfold.
 cbn [evaluate_body];rewrite L,B,evaluate_unfold;cbn [evaluate_body];rewrite Y;reflexivity.
Qed.
