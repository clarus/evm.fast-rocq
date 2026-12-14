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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access RlpRead HeaderReturn Catch MoreCode CheckCode Static SliceScan Branches OnlyList.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck ReadLength.
Import panLang.
Definition cheap s p := forall a t,evaluate (p,s)=(Some (panSem.Return a),t) ->
 tagged a \/ clock s<=11+clock t.
Lemma test s e p q b : Contract.test s e b ->
 (b=true -> cert s p 11 never any) -> (b=false -> cheap s q) ->
 cheap s (Seq (If e p Skip) q).
Proof.
 intros A B K v t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A;rewrite A in E;destruct b.
 - change ((let '(r,u):= evaluate (p,s) in match r with None=>evaluate (q,u)|_=>(r,u) end)=(Some (panSem.Return v),t)) in E.
   destruct (evaluate (p,s)) as [[r|] u] eqn:G.
   + injection E as R T;subst. right;exact (proj1 (B eq_refl _ _ G)).
   + exfalso;exact (proj2 (B eq_refl _ _ G)).
 - change ((let '(r,u):= evaluate (Skip,s) in match r with None=>evaluate (q,u)|_=>(r,u) end)=(Some (panSem.Return v),t)) in E.
   rewrite evaluate_unfold in E;cbn [evaluate_body] in E;exact (K eq_refl _ _ E).
Qed.
Lemma tails s n : proper s -> n<256 -> gives s (ref firstByte) (W n) ->
 cheap s (match routine guestFn_rlp_item with Seq _ (Dec _ _ _ a)=>a|_=>Skip end).
Proof.
 intros C L N. cbn [routine guestFn_rlp_item body].
 eapply test;[eapply WordData.lower;[exact N|apply lit_ok|lia|lia]|intros;apply arbitrary_ret|].
 intros G;apply N.ltb_ge in G.
 eapply test;[eapply WordData.atleast;[apply lit_ok|exact N|lia|lia]| |].
 - intros J. apply Contract.dec;intros.
   apply Guards.ignore;[intros;apply no_rlp;[exact C|lia]|].
   eapply Contract.widen;[eapply (Contract.seq _ _ _ 1 0 (fun _=>True))|lia].
   + apply Contract.split_if;intros;[apply Contract.split_if;intros;[apply no_rlp;[exact C|lia]|]|];apply Contract.skip;exact I.
   + intros;apply arbitrary_ret.
 - intros H;apply N.leb_gt in H.
   eapply test;[eapply WordData.atleast;[apply lit_ok|exact N|lia|lia]| |].
   + intros J;apply N.leb_le in J. eapply (Contract.let_in _ _ _ _ (V (W (n-183)))).
     * apply sub_n;[exact N|reflexivity|lia|lia].
     * apply Guards.ignore;[intros;apply no_rlp;[exact C|lia]|].
       eapply (Invoke.call _ _ _ 9 1).
       -- apply HeaderReturn.strengthen;[exact C|apply (RlpRead.call_price (n-183));[exact C|lia|apply var,WordData.local]].
       -- intros v t [P K]. apply Guards.ignore;[intros;apply no_rlp;[exact P|lia]|].
          apply Guards.ignore;[intros;apply no_rlp;[exact P|lia]|apply arbitrary_ret].
   + intros _ v t E;left;exact (end_list _ _ _ E).
Qed.
Lemma full s : proper s -> cheap s (routine guestFn_rlp_item).
Proof.
 intros C v t E. cbn [routine guestFn_rlp_item body] in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s _) as [[[z]| | ]|];try discriminate E.
 destruct (negb _).
 - destruct (evaluate (Call _ _ _,_)) as [r u] eqn:G.
   pose proof (proj2 (no_rlp s _ 1 never (fun _ _=>False) C ltac:(lia) _ _ G)) as F.
   destruct r as [[]|];try discriminate E;contradiction.
 - rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s (LoadByte _)) as [u|] eqn:D;[|discriminate E].
   destruct (ReadLength.byte_result _ _ _ D) as (w&->&L).
   destruct (bool_decide _);[|discriminate E].
   destruct (evaluate (_,_)) as [r y] eqn:G. injection E as R T;subst r t.
   refine (tails (set_var firstByte (ValWord w) s) (w2n w) C L _ _ _ G).
   rewrite id_n;apply var,WordData.local.
Qed.
Definition item := strlit "rlp_item".
Definition fee := 4292484194154.
Definition fact s (a:v 64) t := tagged a \/ clock s<=12+clock t.
Theorem charged s args p loc ret a t : proper s ->
 lookup_code (code s) item args=Some (p,(loc,ret)) ->
 evaluate (p,set_locals loc (dec_clock s))=(Some (panSem.Return a),t) -> fact s a t.
Proof.
 intros C F G. rewrite (proj1 C) in F.
 unfold lookup_code,item in F;rewrite code_rlp_item in F.
 cbn [binding guestFn_rlp_item] in F;destruct (_ && _)%bool in F;[|discriminate F].
 injection F as X Z V0;subst.
 match type of G with evaluate (_,?s0)=_=>destruct (full s0 C _ _ G) as [H|H] end;
 [left;exact H|right;cbn [clock set_locals dec_clock set_clock] in H;lia].
Qed.
