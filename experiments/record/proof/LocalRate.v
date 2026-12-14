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
From Candidate.Round Require Import Mapped Charge Progress Affine Meter MeterCall Quiet Scoped Rate FiniteWalk Walks Ledger Syntax DeletePrice InsertScan Allowances.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Lemma handle f b vk id x xs q c : child blank f b -> Meter.finite q c ->
 Meter.finite (Call (Some (vk,Some (id,(x,q)))) f xs) (1+b+c).
Proof.
 intros A H s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. unfold none.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|injection E as U V;subst;lia].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. fold (entry s loc) in E.
 destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (K:z<>Some panSem.TimeOut) by (intro J;subst z;injection E as Y V;subst;contradiction).
 pose proof (lookup _ _ _ _ _ _ _ _ _ _ A C L G K) as T.
 change (clock s<=1+b+0+clock u) in T.
 pose proof (proper_end _ _ _ _ G C) as P.
 destruct z as [[| | | |v|e v| ]|];try (injection E as U V;subst;cbn [clock empty_locals set_locals];lia).
 - destruct vk as [[kind y]|];destruct (negb _);try destruct (is_valid_value _ _ _ _);
   injection E as U V;subst;try rewrite kvar_clock;cbn [clock empty_locals set_locals];lia.
 - destruct (bool_decide _);[|injection E as U V;subst;cbn [clock empty_locals set_locals];lia].
   destruct (FLOOKUP _ _);[|injection E as U V;subst;lia].
   destruct (_ && _)%bool;[|injection E as U V;subst;lia].
   fold (later s x v u) in E.
   specialize (H (later s x v u) _ _ P E R). change (clock u<=c+0+clock t) in H;lia.
Qed.

Section Pricing.
Variable sites:list instance.
Implicit Types (m:Table).
Fixpoint fee m p : option N :=
 match p with
 | Seq l r=>joinCost N.add (fee m l) (fee m r)
 | If _ l r=>joinCost N.max (fee m l) (fee m r)
 | Dec _ _ _ a=>fee m a
 | DecCall _ _ f _ a =>joinCost N.add (enter (m f)) (fee m a)
 | Call (Some (_,Some (_,(_,q)))) f _=>joinCost N.add (enter (m f)) (fee m q)
 | Call _ f _=>enter (m f)
 | While e q=>match fee m q with
    | Some b=> match allowance sites e q b with Some n=>Some (n*(1+b)) |None=>None end
    |None=>None end
 | Tick=>Some 1
 | _=>Some 0 end.
Theorem priced : sufficient sites -> Rate.admissible fee.
Proof.
 intros S m M. fix IH 1. intros p b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [fee] in E.
 all: try solve [injection E as E;subst;apply Meter.promote,leaf;exact I].
 - apply Quiet.dec;apply IH,E.
 - destruct (fee m p) as [a|] eqn:A,(fee m q) as [c|] eqn:B;
   inversion E; subst. apply Quiet.seq;apply IH;assumption.
 - destruct (fee m p) as [a|] eqn:A,(fee m q) as [c|] eqn:B;
   inversion E; subst. apply Quiet.branch;apply IH;assumption.
 - destruct (fee m q) as [a|] eqn:V;[|discriminate E].
   destruct (allowance sites e q a) as [n|] eqn:K;[|discriminate E]. injection E as E;subst b.
   eapply Allowances.priced;[exact S|exact K|apply IH,V].
 - destruct k as [[dest [[id [y q]]|]]|];destruct (m f) as [a|] eqn:G;try discriminate E.
   + destruct dest as [[vk z]|];destruct (fee m q) as [c|] eqn:K;try discriminate E;
     injection E as E;subst; eapply handle;[exact (M _ _ G)|apply IH,K|exact (M _ _ G)|apply IH,K].
   + destruct dest as [[vk z]|];injection E as E;subst;apply Quiet.exact_cost;eapply MeterCall.direct;[exact (M _ _ G)|exact I|exact (M _ _ G)|exact I].
   + injection E as E;subst;apply Quiet.exact_cost;eapply MeterCall.direct;[exact (M _ _ G)|exact I].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (fee m q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply Quiet.after;[exact (M _ _ G)|apply IH,A].
 - injection E as E;subst. exact (promote _ _ _ tick).
Qed.
End Pricing.
