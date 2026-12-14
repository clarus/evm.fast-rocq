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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import Stationary.
Implicit Types (key otherkey:varname) (ks:list varname).
Import TableGuard.

Definition small ks e := match e with
 | Var Local key=>if in_dec Syntax.names key ks then true else false
 | Const _|panLang.Load One _=>true
 | _=>false end.
Lemma single ks e s v0 : small ks e=true->one ks s->eval s e=Some v0 ->shape_of v0=One.
Proof.
 intros M A V. destruct e;cbn [small] in M;try discriminate M;
 repeat match type of M with context[match ?z with _=>_ end]=>destruct z end;try discriminate M.
 - cbn [eval] in V;injection V as <-;reflexivity.
 - eapply A;[eassumption|exact V].
 - destruct (Access.scalar_load _ _ _ V) as (x&->);reflexivity.
Qed.
Definition intact ks p := forall s a r t,live p s ->record ks s a->run p s r t->
 memory t (plus a 24)=memory s (plus a 24) /\ (r=None->record ks t a).
Lemma write ks e src : TableGuard.separate->guarded e=true->small ks src=true->intact ks (Store e src).
Proof.
 intros P A B s a r t L H [E R].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try solve [reject E].
 destruct (eval s src) as [v|] eqn:V;[|reject E].
 pose proof (single _ _ _ _ B (proj2 H) V) as K. destruct v as [d| |];try discriminate K.
 cbn [flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _);[|reject E]. injection E as -> <-.
 split;[|intros;exact H]. cbn [set_memory memory]. unfold UPDATE.
 pose proof (no_alias _ _ _ _ _ P A L (proj1 H) W).
 destruct (decide _);congruence.
Qed.
Lemma compose ks p q : intact ks p->intact ks q->intact ks (Seq p q).
Proof.
 intros P Q s a r t L I E. pose proof (Successor.next _ _ _ _ L (Seen.lhs _ _ _)) as R.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W X]|(u&X&Y)].
 - exact (P _ _ _ _ R I X).
 - destruct (P _ _ _ _ R I X) as [D M].
   destruct (Q _ _ _ _ (Successor.next _ _ _ _ L (Seen.rhs _ _ _ _ (proj1 X))) (M eq_refl) Y) as [U V].
   split;[congruence|assumption].
Qed.
Lemma branch ks e p q : intact ks p ->intact ks q->intact ks (If e p q).
Proof.
 intros P Q s a r t L I E.
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as B.
 destruct (negb _);[exact (P _ _ _ _ B I H)|exact (Q _ _ _ _ B I H)].
Qed.
Lemma dec ks key e p : key<>table->intact (key::ks) p->intact ks (Dec key One e p).
Proof.
 intros D P s a r t L I E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V&Y&H&->).
 destruct (P _ _ _ _ (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ V (eq_sym Y))) (bind _ _ _ _ _ D I Y) H)
   as [U R]. split;[exact U|intros Z;apply close;[exact I|auto]].
Qed.

Lemma local ks key e : key<>table->small ks e=true->intact ks (Assign Local key e).
Proof.
 intros D M s a r t L H E. destruct (Unpack.setting _ _ _ _ _ E) as (v&V&->&->).
 split;[reflexivity|intros]. exact (weakened _ _ _ _ (bind _ _ _ _ _ D H (single _ _ _ _ M (proj2 H) V))).
Qed.
Fixpoint check ks p := match p with
 | Skip|panLang.Return _=>true
 | Assign Local key e=>if decide (key=table) then false else small ks e
 | Store e src=>(guarded e && small ks src)%bool
 | Dec key One _ p=>if decide (key=table) then false else check (key::ks) p
 | Seq l q|If _ l q=>(check ks l && check ks q)%bool
 | _=>false end.
Theorem safe : TableGuard.separate ->forall p ks,check ks p=true->intact ks p.
Proof.
 intros P. fix IH 1. intros p ks A.
 destruct p as [|key sh e q|k key| | | | | | | | | | | | | | | | | |];
 cbn [check] in A;try destruct k;try destruct sh;try discriminate A;
 try (destruct (decide _) as [X|Y];[discriminate A|]);try apply Bool.andb_true_iff in A as [L R].
 - intros s a r t H I E. destruct (LoopCases.skip _ _ _ E) as [-> ->]. auto.
 - apply dec;[assumption|apply IH,A].
 - apply local;assumption.
 - apply write;assumption.
 - apply compose;apply IH;assumption.
 - apply branch;apply IH;assumption.
 - intros s a r t H I E. destruct (Unpack.leave _ _ _ _ E) as (v&_&->&->). split;[reflexivity|discriminate].
Qed.
Definition bottom := match routine guestFn_htab_del with
 | Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _
   (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ q))))))))) =>q
 | _=>Skip end.
Definition shuffle := match bottom with Seq p _=>p|_=>Skip end.
Definition finish := match bottom with Seq _ (Seq _ p)=>p|_=>Skip end.
Lemma protected : TableGuard.separate->intact [leaf] finish.
Proof. intros H. apply safe;[exact H|vm_compute;reflexivity]. Qed.
Lemma has_finish : finish<>Skip.
Proof. discriminate. Qed.
