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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases.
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
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).

(* A call-site condition on the entry world of one named procedure. *)
Fixpoint require (name:funname) K p s {struct p} :Prop :=
 match p with
 | Seq l r=>require name K l s /\ forall t,run l s None t->require name K r t
 | Dec key sh e q=>forall v,eval s e=Some v->sh=shape_of v->require name K q (set_var key v s)
 | If _ y n=>require name K y s /\ require name K n s
 | DecCall key sh id es q=>
   (id=name->K (image s)) /\
   forall vs v u,OPT_MMAP (eval s) es=Some vs->from s id vs (Some (panSem.Return v)) u ->
   require name K q (Meter.later s key v u)
 | Call k id es=>
   (id=name->K (image s)) /\
   match k with
   | Some (_,Some (eid,(key,q)))=>
    forall vs v u,OPT_MMAP (eval s) es=Some vs->from s id vs (Some (Exception eid v)) u->
      require name K q (Meter.later s key v u)
   | _=>True end
 | While e q=>forall u,require name K q u
 | _=>True end.
Fixpoint absent name p :=
 match p with
 | Seq l r|If _ l r=>absent name l && absent name r
 | Dec _ _ _ q|While _ q=>absent name q
 | DecCall _ _ id _ q|Call (Some (_,Some (_,(_,q)))) id _=>negb (bool_decide (id=name)) && absent name q
 | Call _ id _=>negb (bool_decide (id=name))
 | _=>true end.
Lemma ne name (id:funname) :negb (bool_decide (id=name))=true->id<>name.
Proof. intros H E. assert (B:bool_decide (id=name)=true) by (apply bool_decide_spec;exact E). rewrite B in H;discriminate. Qed.
Lemma quiet name K p :absent name p=true->forall s,require name K p s.
Proof.
 revert p;fix IH 1.
 intros p A s;destruct p as [|x0 sh e q| | | | | |l q|e l q|e q| | |c id es|x0 sh id es q| | | | | | |];
 cbn [absent] in A;try apply Bool.andb_true_iff in A as [L B];try exact Logic.I.
 - intros v H G;apply (IH q),A.
 - split;[apply (IH l),L|intros;apply (IH q),B].
 - split;[apply (IH l),L|apply (IH q),B].
 - intros u;apply (IH q),A.
 - destruct c as [[dst [[eid [y q]]|]]|];cbn [absent] in A.
   + apply Bool.andb_true_iff in A as [L B]. split;[intro D;contradiction (ne _ _ L D)|].
     intros vs v u H F;apply (IH q),B.
   + split;[intro D;contradiction (ne _ _ A D)|exact Logic.I].
   + split;[intro D;contradiction (ne _ _ A D)|exact Logic.I].
 - split;[intro D;contradiction (ne _ _ L D)|intros vs v u H F;apply (IH q),B].
Qed.
Definition checked name K p :=forall s,live p s->require name K p s.
Definition owner name root (d:decl 64) :=
 match d with
 | Function fd=>if absent name (panLang.body fd) then true else if programs (panLang.body fd) root then true else false
 | _=>true end.
Definition complete name root :=(absent name Reduced.entry && forallb (owner name root) guestAst)%bool.
Definition environment name K (env:Env) :=forall id params p ret,
 FLOOKUP env id=Some (params,(p,ret))->checked name K p.
Lemma added name K root ds :checked name K root->forallb (owner name root) ds=true->
 forall env,environment name K env->environment name K (install ds env).
Proof.
 intros M. induction ds as [|d ds IH];[auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm args p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X];[subst|eapply H;eassumption].
 injection E as <- <- <-. cbn [owner] in G.
 destruct (absent _ _) eqn:B;[intros s _;apply quiet,B|].
 destruct (programs _ _) as [Y|];[rewrite Y;exact M|discriminate].
Qed.
Definition starts name K :=checked name K Reduced.entry /\
 forall id (vs:list (v 64)) p loc ret,lookup_code installed id vs=Some (p,(loc,ret))->checked name K p.
Local Transparent installed.
Theorem run name K root :complete name root=true->checked name K root->starts name K.
Proof.
 intros Z M. unfold complete in Z. apply Bool.andb_true_iff in Z as [H D].
 split;[intros s _;apply quiet,H|].
 assert (A:environment name K installed).
 { apply (added _ _ _ _ M D). intros id ps p ret E;rewrite FLOOKUP_EMPTY in E;discriminate. }
 intros id vs p loc ret E. unfold lookup_code in E. destruct (FLOOKUP _ _) as [[ps [q sh]]|] eqn:L;[|discriminate].
 destruct (_ && _)%bool;[|discriminate]. injection E as U V0 T. subst q. exact (A _ _ _ _ L).
Qed.
Local Opaque installed.
