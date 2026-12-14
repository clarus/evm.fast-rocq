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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom HeapFlow HeapTest HeapList CheckCode Progress Buffers HeapAddress ZeroReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Definition credit s := N.min 629145 (HeapRoom.room s).
Definition spends p := forall s r t,proper s->evaluate (p,s)=(r,t)->viable r->HeapRoom.room t<credit s.
Definition paying f := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) ->
 forall s v t,proper s -> evaluate (p,s)=(Some (panSem.Return v),t) -> HeapRoom.room t<credit s.
Lemma bind f fn : FLOOKUP installed f=binding fn -> spends (routine fn) -> paying f.
Proof.
 destruct fn;try (intros E _ args p loc ret L;unfold lookup_code in L;rewrite E in L;discriminate L).
 intros E H args p loc ret L. unfold lookup_code in L. rewrite E in L.
 unfold binding in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U T V;subst;intros s v t C F;exact (H _ _ _ C F I).
Qed.
Lemma compose p q : spends p -> flow q -> spends (Seq p q).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E;destruct (evaluate (p,s)) as [[v|] u] eqn:F.
 - injection E as H U;subst;exact (A _ _ _ C F R).
 - exact (N.le_lt_trans _ _ _ (B _ _ _ (proper_end _ _ _ _ F C) E R) (A _ _ _ C F I)).
Qed.
Lemma local x sh e p : spends p -> spends (Dec x sh e p).
Proof.
 intros A s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|reject E]. destruct (bool_decide _);[|reject E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as L T;subst. exact (A (set_var x v s) _ _ C F R).
Qed.
Lemma guard e p q : stops p -> spends q -> spends (Seq (If e p Skip) q).
Proof.
 intros A B s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (reject E). destruct (negb _).
 - destruct (evaluate (p,s)) as [[z|] u] eqn:F;[injection E as U V;subst;exfalso;exact (A _ _ _ F R)|exfalso;exact (A _ _ _ F I)].
 - rewrite evaluate_unfold in E;cbn [evaluate_body] in E;exact (B _ _ _ C E R).
Qed.
Lemma receive x sh f xs p :
 (forall s args q loc ret v u,proper s -> OPT_MMAP (eval s) xs=Some args ->
 lookup_code (code s) f args=Some (q,(loc,ret)) ->
 evaluate (q,set_locals loc (dec_clock s))=(Some (panSem.Return v),u) ->HeapRoom.room u<credit s) ->
 flow p -> spends (DecCall x sh f xs p).
Proof.
 intros A B s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|reject E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try (reject E).
 destruct (_ && _)%bool;[|reject E]. destruct (evaluate (p,_)) as [y i] eqn:G.
 injection E as H T;subst r t.
 exact (N.le_lt_trans _ _ _ (B (set_var x a (set_locals (locals s) u)) _ _ (proper_end _ _ _ _ F C) G R)
 (A _ _ _ _ _ _ _ C K L F)).
Qed.
Lemma allocate x sh p : flow (Seq (Call (Some (None,None)) Buffers.zeroName [ref x;lit 400]) p) ->
 spends (DecCall x sh HeapRoom.name [lit 400] (Seq (Call (Some (None,None)) Buffers.zeroName [ref x; lit 400]) p)).
Proof.
 intros B s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|reject E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try (reject E).
 destruct (_ && _)%bool;[|reject E]. destruct (evaluate (Seq _ _,_)) as [y i] eqn:G.
 injection E as H T;subst r t.
 destruct (HeapAddress.pays _ _ _ _ _ _ _ C K L F) as [w [U [_ [D J]]]];subst a.
 set (m:=set_var x (V w) (set_locals (locals s) u)) in *.
 assert (P:proper m) by exact (proper_end _ _ _ _ F C).
 apply (N.le_lt_trans _ _ _ (B m _ _ P G R)).
 rewrite evaluate_unfold in G;cbn [evaluate_body] in G;rewrite fix_clock_evaluate in G.
 destruct (evaluate (Call _ _ _,m)) as [z t] eqn:Y.
 assert (Z:stays z).
 { destruct z as [[]|];try exact I;try (reject G).
   all: rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y.
   all: destruct (OPT_MMAP _ _) in Y;[|discriminate Y];destruct (lookup_code _ _ _) as [[q1 [l1 r1]]|] in Y;[|discriminate Y].
   all: destruct (clock m=?0) in Y;[discriminate Y|];rewrite fix_clock_evaluate in Y;
        destruct (evaluate (q1,_)) as [[[| | | |a| | ]|] u1] in Y;try discriminate Y;destruct (negb _) in Y;discriminate Y. }
 destruct (zero400 (ref x) _ P _ _ Y Z) as [b [X Wb]].
 change (has x b m) in X. assert (L0:has x w m) by apply WordData.local.
 unfold has in X,L0. rewrite L0 in X. injection X as X;subst b. specialize (J Wb).
 change (HeapRoom.room u<credit s). unfold credit;lia.
Qed.
Lemma wrapped f xs x id y p : paying f -> stops p ->
 spends (Call (Some (Some (Local,x),Some (id,(y,p)))) f xs).
Proof.
 intros A P s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a|eid v| ]|] u] eqn:F;try (reject E).
 - specialize (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
   destruct (negb _);[reject E|]. destruct (is_valid_value _ _ _ _);[injection E as U V;subst;exact A|reject E].
 - destruct (bool_decide _);[|reject E]. destruct (FLOOKUP _ _);[|reject E].
   destruct (_ && _)%bool;[|reject E]. exfalso;exact (P _ _ _ E R).
Qed.
Theorem decoder : paying (strlit "decode_transaction_rlp").
Proof.
 eapply bind;[exact code_decode_transaction_rlp|]. cbn [routine guestFn_decode_transaction_rlp body].
 apply guard;[apply HeapFlow.raise|]. apply local.
 apply allocate;HeapList.derive base_ok.
Qed.
Definition decode := strlit "decode_transaction".
Theorem transaction : paying decode.
Proof.
 eapply bind;[exact code_decode_transaction|]. cbn [routine guestFn_decode_transaction body].
 do 2 apply local. apply compose;[apply wrapped;[exact decoder|apply HeapFlow.raise]|HeapList.derive base_ok].
Qed.
Lemma called x sh xs p : flow p -> spends (DecCall x sh decode xs p).
Proof.
 intros B. apply receive;[|exact B].
 intros s args q loc ret v u C _ L F. rewrite (proj1 C) in L.
 exact (transaction _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
Qed.
