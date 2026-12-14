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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (x y z:varname) (a b:word 64).
Definition change x y a b s :=
 (has x (word_add a (W 1)) s /\ has y b s) \/
 (has x a s /\ has y (word_add b (W 1)) s).
Definition advances x y p :=
 forall s t,evaluate (p,s)=(None,t)-> forall a b,has x a s->has y b s->change x y a b t.
Lemma first x y p : motion unitUp x p=Some true -> motion unitUp y p=Some false -> advances x y p.
Proof.
 intros M N s t E a b X Y. left.
 split;[exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ X E I))|exact (shrinks _ _ N _ _ _ Y E)].
Qed.
Lemma second x y p : motion unitUp x p=Some false -> motion unitUp y p=Some true -> advances x y p.
Proof.
 intros M N s t E a b X Y. right.
 split;[exact (shrinks _ _ M _ _ _ X E)|exact (proj2 (MotionProof.sound _ _ _ _ N _ _ _ _ Y E I))].
Qed.
Lemma post x y p q : advances x y p -> motion unitUp x q=Some false ->
 motion unitUp y q=Some false -> advances x y (Seq p q).
Proof.
 intros A X Y s t E a b U V. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 destruct (A _ _ F a b U V) as [[J K]|[J K]];[left|right];
 split;[exact (shrinks _ _ X _ _ _ J G)|exact (shrinks _ _ Y _ _ _ K G)|
        exact (shrinks _ _ X _ _ _ J G)|exact (shrinks _ _ Y _ _ _ K G)].
Qed.
Lemma alternatives x y e p q : advances x y p -> advances x y q ->
 advances x y (If e p q).
Proof.
 intros A B s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ E)|exact (B _ _ E)].
Qed.
Lemma lifting x y z p s u (a:panSem.v 64) v :
 z<>x -> z<>y -> advances x y p -> evaluate (p,Carried.update s z a u)=(None,v) ->
 forall i j,has x i s -> has y j s -> change x y i j (restore z s v).
Proof.
 intros X Y A E i j I J. specialize (A _ _ E i j (fresh_scope x z i (set_locals (locals s) u) a X I)
  (fresh_scope y z j (set_locals (locals s) u) a Y J)).
 unfold change,has in *. rewrite (restored x z s v (not_eq_sym X)),(restored y z s v (not_eq_sym Y)). exact A.
Qed.
Lemma local x y z sh e p : z<>x -> z<>y -> advances x y p -> advances x y (Dec z sh e p).
Proof.
 intros X Y A s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F;injection E as R T;subst r t.
 exact (lifting x y z p s s v u X Y A F).
Qed.
Lemma called x y z sh f xs p : z<>x -> z<>y -> advances x y p -> advances x y (DecCall z sh f xs p).
Proof.
 intros X Y A s t E. destruct (Carried.action _ _ _ _ _ _ _ E) as (a&u&v&->&_&_&G).
 exact (lifting x y z p s u a v X Y A G).
Qed.
Ltac derive :=
 first [apply first;reflexivity|apply second;reflexivity|
        apply local;[discriminate|discriminate|derive]|
        apply called;[discriminate|discriminate|derive]|
        apply post;[derive|reflexivity|reflexivity]|
        apply alternatives;[derive|derive]].
