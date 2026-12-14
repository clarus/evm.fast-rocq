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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.

Definition owner xs root (d:decl 64) :=
 match d with
 | Function f=>if unused xs (body f) then true else if programs (body f) root then true else false
 | _=>true end.
Definition complete xs root :=
 (unused xs Reduced.entry && forallb (owner xs root) guestAst)%bool.
Definition checked_env xs (env:Env) := forall name params p ret,
 FLOOKUP env name = Some (params,(p,ret))->checked xs p.
Lemma added xs root ds : checked xs root ->forallb (owner xs root) ds=true->
 forall env,checked_env xs env->checked_env xs (install ds env).
Proof.
 intros M. induction ds as [|d ds IH];[auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm args p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X];[subst|eapply H;eassumption].
 injection E as <- <- <-. cbn [owner] in G.
 destruct (unused _ _) eqn:B;[intros s _;apply quiet,B|].
 destruct (programs _ _) as [Y|];[rewrite Y;exact M|discriminate].
Qed.
Local Transparent installed.
Theorem run xs root : complete xs root=true->checked xs root ->initial xs.
Proof.
 intros Z M. unfold complete in Z. apply Bool.andb_true_iff in Z as [H D].
 split;[intros s _;apply quiet,H|].
 assert (A:checked_env xs installed).
 { apply (added _ _ _ M D). intros name ps p ret E;rewrite FLOOKUP_EMPTY in E;discriminate. }
 intros f vs p loc ret E. unfold lookup_code in E. destruct (FLOOKUP _ _) as [[ps [q sh]]|] eqn:L;[|discriminate].
 destruct (_ && _)%bool;[|discriminate]. injection E as U V0 T. subst q. exact (A _ _ _ _ L).
Qed.
Local Opaque installed.
