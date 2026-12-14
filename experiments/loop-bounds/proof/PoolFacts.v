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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).

Definition registry (m:Env) := forall f args p ret,FLOOKUP m f=Some (args,(p,ret))->allowed_body f p=true.
Lemma added ds m :forallb checked ds=true->registry m->registry (install ds m).
Proof.
 revert m;induction ds as [|d ds IH];intros m V0 K;[exact K|].
 cbn [forallb] in V0;apply Bool.andb_true_iff in V0 as [B H].
 destruct d;cbn [install];apply IH;try assumption.
 intros nm args p ret E. rewrite FLOOKUP_UPDATE in E. destruct (decide _) as [X|];[subst|eapply K;eassumption].
 injection E as <- <- <-;exact B.
Qed.
Local Transparent installed.
Lemma verified : registry installed.
Proof. apply added;[exact PoolRule.all|intros nm args p ret E;rewrite FLOOKUP_EMPTY in E;discriminate]. Qed.
Local Opaque installed.
Lemma entry f vs p loc ret :lookup_code installed f vs=Some (p,(loc,ret))->allowed_body f p=true.
Proof.
 unfold lookup_code. destruct (FLOOKUP installed f) as [[ps [q sh]]|] eqn:J;[|discriminate].
 destruct (_ && _)%bool;[|discriminate]. intro H;injection H as <- _ _;exact (verified _ _ _ _ J).
Qed.
Lemma no ks key :unmarked ks key=true->~In key ks.
Proof. unfold unmarked;destruct (in_dec _ _ _);[discriminate|auto]. Qed.
Lemma permitted wide ks f xs :allowed ks f xs=true ->
 f<>entryName /\ f<>reset /\ (forall s vs,captured wide ks s->OPT_MMAP (eval s) xs=Some vs->legal wide f vs).
Proof.
 unfold allowed. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Bool.orb_false_iff.
 intros [[M B] R]. split;[intro J;subst;apply Bool.not_true_iff_false in M;apply M,bool_decide_spec;reflexivity|split].
 - intro J;subst;apply Bool.not_true_iff_false in B;apply B,bool_decide_spec;reflexivity.
 - intros s vs H T G;subst f. destruct (bool_decide (free=free)) eqn:A;
   [|apply Bool.not_true_iff_false in A;exfalso;apply A,bool_decide_spec;reflexivity].
   destruct xs as [|e [|e1 xs]];try discriminate R;destruct e;try discriminate R.
   all:match type of R with context[match ?k with _=>_ end]=>destruct k;try discriminate R end.
   unfold unmarked in R. destruct (in_dec _ _ _) as [I|];[|discriminate R].
   destruct (H _ I) as (w&W&D). cbn [OPT_MMAP eval] in T;rewrite W in T;injection T as <-;exists w;auto.
Qed.
Lemma keep s t wide :inv wide s->globals t=globals s->inv wide t.
Proof.
 intros M A. unfold inv,heap_ok,high,HeapExact.heap,ScratchArena.here,FrameFields.ptr,Spine.cursor in *.
 cbn [reg image] in *;rewrite A;exact M.
Qed.
Lemma local wide ks key s v :unmarked ks key=true->captured wide ks s->captured wide ks (set_var key v s).
Proof.
 intros N H y I. destruct (H y I) as (w&B&D). exists w;split;[|exact D]. apply FrameFields.other;[|exact B].
 intro G;subst y;contradiction (no _ _ N I).
Qed.
Lemma returned wide ks key s t :unmarked ks key=true ->captured wide ks t->captured wide ks (restore key s t).
Proof.
 intros N H y I. destruct (H y I) as (w&B&D). exists w;split;[|exact D]. apply FrameFields.save;[|exact B].
 intro G;subst y;contradiction (no _ _ N I).
Qed.
Lemma set ks wide key kind s v :env wide ks s->open_key ks kind key=true->env wide ks (set_kvar kind key v s).
Proof.
 intros [M H] N. destruct kind.
 - split;[exact M|apply local;assumption].
 - cbn [set_kvar]. split;[|exact H]. apply no in N.
   assert (L:forall x,In x [heap;frame;arena]->FLOOKUP (globals (set_global key v s)) x=FLOOKUP (globals s) x).
   { intros x I;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [Y|];[subst;contradiction|reflexivity]. }
   destruct M as [[w [A G]] P]. split.
   + exists w;split;[|exact G]. unfold HeapExact.heap,ScratchArena.here. rewrite (L HeapRoom.hp) by (left;reflexivity);assumption.
   + intro Y;destruct (P Y) as (a&b&B&C&Q).
     exists a,b;unfold Spine.cursor,FrameFields.ptr;cbn [image reg].
     rewrite (L frame) by (right;left;reflexivity). rewrite (L Spine.arena) by (right;right;left;reflexivity). auto.
Qed.


Lemma later ks wide key f s v t :
 env wide ks s->unmarked ks key=true->effect wide f (Some (panSem.Return v)) t->
 env wide (adds ks key f) (Meter.later s key v t).
Proof.
 intros [_ H] A [M R]. split;[exact M|].
 assert (T:captured wide ks (Meter.later s key v t)) by
  (apply (local wide ks key (set_locals (locals s) t) v A);exact H).
 unfold adds. destruct (bool_decide (f=save)) eqn:B;[|assumption].
 apply bool_decide_spec in B. destruct (R B v eq_refl) as (w&->&K).
 intros otherkey [->|I];[exists w;split;[apply WordData.local|assumption]|apply T,I].
Qed.
Lemma after ks wide key s v t :
 env wide ks s->unmarked ks key=true->inv wide t->
 env wide ks (Meter.later s key v t).
Proof.
 intros [_ H] A M. split;[exact M|].
 apply (local wide ks key (set_locals (locals s) t) v A);exact H.
Qed.
Lemma drop wide ks s t key r :unmarked ks key=true ->post wide ks r t->post wide ks r (restore key s t).
Proof. intros A [M H];split;[exact M|intros K;apply returned;[exact A|apply H,K]]. Qed.
Lemma dec_drop wide ks s t key f r :unmarked ks key=true ->post wide (adds ks key f) r t->post wide ks r (restore key s t).
Proof.
 intros A [M H];apply drop;[exact A|split;[exact M|]].
 intros X y K. apply (H X). unfold adds;destruct (bool_decide _);simpl;auto.
Qed.
Lemma normal wide ks s :post wide ks None s->env wide ks s.
Proof. intros [M H];split;[exact M|apply H;exact Logic.I]. Qed.
Lemma done wide ks s r :env wide ks s->post wide ks r s.
Proof. intros [M H];split;[exact M|auto]. Qed.
Definition calls wide k :=
 forall f vs p l ret0 s r t, clock s<k->live p s->
 lookup_code installed f vs=Some (p,(l,ret0))->locals s=l->
 f<>entryName->f<>reset->legal wide f vs->inv wide s->run p s r t->effect wide f r t.
Definition holds wide k ks p := forall s r t,clock s<=k->live p s ->env wide ks s->run p s r t->post wide ks r t.
Lemma pay wide k ks f xs p l ret0 s vs r u : calls wide k ->
 clock s<=k->proper s->env wide ks s->allowed ks f xs=true ->OPT_MMAP (eval s) xs=Some vs->
 lookup_code (code s) f vs=Some (p,(l,ret0))->(clock s=?0)=false->
 live p (Meter.entry s l)->evaluate (p,Meter.entry s l)=(r,u)->effect wide f r u.
Proof.
 intros A L C [M H] G V0 B Z U E.
 destruct (permitted wide _ _ _ G) as [Y [K T]]. rewrite (proj1 C) in B.
 eapply (A f vs p l ret0 (Meter.entry s l) r u);try eassumption;try reflexivity.
 - cbn [Meter.entry set_locals dec_clock set_clock clock]. apply N.eqb_neq in Z;lia.
 - exact (T _ _ H V0).
 - exact (ends _ _ _ _ U E).
Qed.
