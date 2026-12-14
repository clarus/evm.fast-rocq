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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Progressive ZeroProduct ZeroCalls Carried AtZero TaylorLoop DivideCode MoreCode Static FastDivision.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition extended (a:v 64) t := exists w,a=quad w.
Lemma load s x : proper s -> target s (strlit "u256_from_word") [x] 0 extended.
Proof.
 intros P args p loc ret E L.
 cbn [OPT_MMAP] in E. destruct (eval s x) as [v|] eqn:W0;[|discriminate E].
 injection E as E;subst args. destruct v as [[w]| | ].
 - pose proof (from_word s x w P W0 [V w] p loc ret ltac:(cbn [OPT_MMAP];rewrite W0;reflexivity) L) as A.
   eapply refine_result;[exact A|auto|intros a t H;exists w;exact H].
 - unfold lookup_code in L. rewrite (proj1 P),code_u256_from_word in L.
   cbn [binding guestFn_u256_from_word] in L.
   destruct (_ && _)%bool eqn:B in L;[|discriminate L].
   apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;inversion M;discriminate.
 - unfold lookup_code in L. rewrite (proj1 P),code_u256_from_word in L.
   cbn [binding guestFn_u256_from_word] in L.
   destruct (_ && _)%bool eqn:B in L;[|discriminate L].
   apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;inversion M;discriminate.
Qed.
Definition staged s := loaded s /\ exists w,has ix w s.
Lemma enter s t v : True -> (exists t,extended v t) ->
 loaded (set_var den v (set_locals (locals s) t)).
Proof.
 intros _ (u&w&->);exists w;reflexivity.
Qed.
Lemma protect s t x v : x<>den -> loaded s -> loaded (set_var x v (set_locals (locals s) t)).
Proof. intros H A;apply load_fresh;[assumption|exact A]. Qed.
Lemma ready_counter s a : loaded s -> eval s (lit 1)=Some a -> staged (set_var ix a s).
Proof.
 intros H E;injection E as E;subst a. split;[apply load_fresh;[discriminate|assumption]|].
 exists (W 1);apply WordData.local.
Qed.
Lemma transfer s x v : x<>den -> x<>ix -> staged s -> staged (set_var x v s).
Proof.
 intros H K [D (w&I)]. split;[apply load_fresh;assumption|].
 exists w;apply fresh_scope;assumption.
Qed.
Lemma phase p b q a : keeps den p -> motion unitUp ix p=Some true -> closed p ->
 bound p b -> bound q a ->
 under staged (Seq (While TaylorLoop.test p) q) (2^64*(1+b)+a).
Proof.
 intros K M F B A. eapply (sequence _ (fun _=>True));[|intros;exact I|apply forget;exact A].
 intros s C H. exact (TaylorLoop.cost _ _ K M F B s C (conj C H)).
Qed.
Definition name := strlit "taylor_exponential".
Definition run : {b:N | callee name b}.
Proof.
 eexists. eapply as_callee;[exact code_taylor_exponential|].
 cbn [routine guestFn_taylor_exponential body]. apply Under.start.
 eapply (AtCall.entered _ loaded _ _ _ _ _ 0 _ extended);
 [intros;apply load;assumption|exact enter|].
 do 2 (eapply scope_under with (a:=0);[apply math_ok;vm_compute;reflexivity|intros;apply protect;[discriminate|assumption]|]).
 eapply (then_under _ loaded);[Static.derive math_ok| |].
 - intros s t _ [w D] E. exists w;unfold contains;rewrite (local_keep den acc _ _ ltac:(discriminate) _ _ E);exact D.
 - eapply (define_under _ loaded);[intros;apply load_fresh;[discriminate|assumption]|].
   eapply (define_under _ staged);[exact ready_counter|].
   eapply (define_under _ staged);[intros;apply transfer;[discriminate|discriminate|assumption]|].
   eapply scope_under with (a:=0);[apply math_ok;vm_compute;reflexivity| |].
   + intros s t v H;apply transfer;[discriminate|discriminate|exact H].
   + eapply phase;[conserve|reflexivity| |Static.derive math_ok|Static.derive math_ok].
     apply AtZero.prefix;[conserve|reflexivity|].
     apply receive;[discriminate|discriminate|discriminate|].
     apply AtZero.prefix;[conserve|reflexivity|].
     apply AtZero.bind;[discriminate|discriminate|discriminate|].
     apply AtZero.stop;conserve.
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : callee name fee.
Proof.
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B. exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
