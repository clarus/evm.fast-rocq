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
From Candidate Require Import Source Guest CertificateTable Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.InitE Require Import Parameters.
Definition VM := state 64 HostMemory.
Definition lo := 2701131776.
Definition hi := 33806089704.
Definition mapped (w:word 64) := lo<=w2n w<hi.
Definition proper (s:state 64 HostMemory) := code s=installed /\ memaddrs s=ordinaryDomain.
Local Opaque installed ordinaryDomain.
Implicit Types (s t:state 64 HostMemory) (p q:prog 64).
Lemma declares ds s t : evaluate_decls s ds = Some t -> memaddrs t=memaddrs s.
Proof.
 revert s;induction ds as [|d ds IH];intros s E.
 - inversion E;reflexivity.
 - destruct d;cbn [evaluate_decls] in E;
   repeat match type of E with context[match ?z with _ => _ end] => destruct z; try discriminate end;
   exact (IH _ E).
Qed.
Lemma proper_ready i s : ready i s -> proper s.
Proof.
 intro H;split;[exact (ready_code _ _ H)|].
 destruct H as (ctx&_&E). exact (declares _ _ _ E).
Qed.
Lemma proper_end p s r t : evaluate (p,s)=(r,t) -> proper s -> proper t.
Proof.
 intros E [C M]. split;[exact (same_code _ _ _ _ _ E C)|].
 exact (eq_trans (proj1 (evaluate_invariants _ _ _ _ E)) M).
Qed.
Local Transparent ordinaryDomain.
Lemma region a : ordinaryDomain a -> lo <= w2n a /\ w2n a+8<=hi.
Proof.
 unfold ordinaryDomain. intros H. apply pan_globalsProof.in_addresses in H as (i&E&B).
 change (i<3888119741) in B.
 change (a = (n2w 2701131776+n2w i*n2w 8:word 64)%w) in E.
 rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w. change (dimword 64) with (2^64).
 rewrite N.mod_small by lia. unfold lo,hi. lia.
Qed.
Local Opaque ordinaryDomain.
Lemma word_mapped s w : proper s -> memaddrs s w -> mapped w.
Proof. intros [_ H] A. rewrite H in A. apply region in A;unfold mapped;lia. Qed.
Lemma byte_mapped s w : proper s -> memaddrs s (byte_align w) -> mapped w.
Proof.
 intros [_ H] A. rewrite H in A. apply region in A. unfold byte_align in A.
 rewrite w2n_align in A. change (lo <= w2n w / 8 * 8 /\ w2n w / 8 * 8 + 8<=hi) in A.
 unfold mapped. lia.
Qed.
Definition bound p b :=
 forall s, proper s -> clock s <= b + clock (snd (evaluate (p,s))).
Definition callee f b :=
 forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) -> bound p b.
Definition menu (t:Table) := forall f b, t f=Some b -> callee f b.
Lemma from_cost p b : @Cost HostMemory installed p b -> bound p b.
Proof. intros B s [H _]; apply B,H. Qed.
Lemma from_sound (t:Table) : @Sound HostMemory installed t -> menu t.
Proof. intros H f b A args p loc ret L. apply from_cost. exact (H f b A _ _ _ _ L). Qed.
Lemma relax p a b : bound p a -> a<=b -> bound p b.
Proof. intros H A s P. specialize (H s P);lia. Qed.
Lemma chain p q a b : bound p a -> bound q b -> bound (Seq p q) (a+b).
Proof.
 intros H K s C. rewrite evaluate_unfold;cbn [evaluate_body].
 rewrite fix_clock_evaluate. specialize (H _ C).
 destruct (evaluate (p,s)) as [[r|] t] eqn:E;cbn [snd] in *;[lia|].
 specialize (K t (proper_end _ _ _ _ E C));lia.
Qed.
Lemma bind x sh e p b : bound p b -> bound (Dec x sh e p) b.
Proof.
 intros A s C. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [v|];[|cbn [snd];lia].
 destruct (bool_decide _);[|cbn [snd];lia].
 specialize (A (set_var x v s) C). unfold set_var in A |- *.
 destruct (evaluate (p,_)); exact A.
Qed.
Lemma fork e p q a b : bound p a -> bound q b -> bound (If e p q) (N.max a b).
Proof.
 intros H K s C. specialize (H _ C);specialize (K _ C).
 rewrite evaluate_unfold;cbn [evaluate_body]. destruct (eval s e) as [[[w]| | ]|];
 try (cbn [snd];lia). destruct (negb _);lia.
Qed.
