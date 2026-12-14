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
From Candidate Require Import DecodeList.
From Candidate Require Import Once.
From Candidate Require Import FirstFail.
From Candidate Require Import ListTotal.
From Candidate Require Import SmallHeader.
From Candidate Require Import HeaderCost.
Local Opaque installed.
Definition bytes_fees n := 1+split_fees n+(n+1).
Section Limit.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma tail_exact s a w : code s=installed -> record_bound s a w -> w2n w<=maxList ->
 clock s<=w2n w+1+clock (snd (evaluate (Dec ix One (panLang.Const (n2w 0))
   (Seq (While fieldGuard byteBody) (panLang.Return (Var Local rName))),s))).
Proof.
 intros H A W. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (Seq _ _,?u)] => set (z:=u) end.
 assert (Init : context a w z) by (split;[exact H|split;[exact A|reflexivity]]).
 pose proof (Loops.loop_budget _ _ _ _ (byte_once a w W) _ Init) as L. change (number ix z) with 0 in L.
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 destruct (evaluate (While _ _,z)) as [[r|] t] eqn:E.
 - cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
 - pose proof (zero_cost installed (panLang.Return (Var Local rName)) I t (same_code _ _ _ _ _ E H)) as D.
   destruct (evaluate (panLang.Return _,_)).
   cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
Qed.
Lemma lookup_lim (a b:v 64) w p lc ret :
 lookup_code installed (strlit "ssz_split_var_list") [a;b;ValWord w]=Some (p,(lc,ret)) ->
 p=routine guestFn_ssz_split_var_list /\ FLOOKUP lc limitName=Some (ValWord w).
Proof.
 unfold lookup_code. rewrite list_code. cbn [binding guestFn_ssz_split_var_list].
 destruct (_ && _)%bool;[|discriminate]. intros E;injection E as P L R;subst;split;reflexivity.
Qed.
Lemma priced_call n a b x sh p :
 n<=maxList ->
 (forall s v, code s=installed -> resultCap n v -> FLOOKUP (locals s) x=Some v ->
  clock s<=n+1+clock (snd (evaluate (p,s)))) ->
 @holds F limitName n (DecCall x sh (strlit "ssz_split_var_list") [a;b;Var Local limitName] p) (bytes_fees n).
Proof.
 intros L D s w C H W. unfold bytes_fees. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|cbn [snd];lia].
 cbn [OPT_MMAP] in G. destruct (eval s a) as [v1|],(eval s b) as [v2|];try discriminate G.
 cbn [eval] in G. unfold has in H;rewrite H in G. injection G as V;subst args.
 rewrite C. destruct (lookup_code installed _ _) as [[q [lc ret]]|] eqn:K;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 destruct (lookup_lim _ _ _ _ _ _ K) as [-> R]. rewrite fix_clock_evaluate.
 assert (B:n<2^63) by (unfold maxList in L;lia).
 pose proof (limited_split n B (set_locals lc (dec_clock s)) w C R W) as A.
 destruct (evaluate (routine _,_)) as [[[| | | |v| | ]|] u] eqn:T;
 cbn [snd clock set_locals dec_clock set_clock] in A;
 try (cbn [clock snd empty_locals set_locals];lia).
 destruct (_ && _)%bool;[|cbn [snd];lia].
 assert (J : code u=installed) by exact (same_code _ _ _ _ _ T C).
 pose proof (header_return n (set_locals lc (dec_clock s)) _ _ (conj C (ex_intro _ w (conj R W))) T) as U.
 match goal with |- context[evaluate (p,?z)] =>
    assert (V:FLOOKUP (locals z) x=Some v) by
      (cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide (x=x));[reflexivity|contradiction]);
    specialize (D z v J U V);destruct (evaluate (p,z))
 end. cbn [snd clock set_var set_locals] in *;lia.
Qed.
Theorem limited_bytes n : n<=maxList ->
 @holds F limitName n (routine guestFn_decode_bytes_list) (bytes_fees n).
Proof.
 intro L. cbn [routine guestFn_decode_bytes_list body].
 apply priced_call;[assumption|]. intros s v C (a&w&->&B) H.
 pose proof (tail_exact s a w C H ltac:(lia)) as K.
 eapply N.le_trans;[exact K|]. apply N.add_le_mono_r. lia.
Qed.
End Limit.
