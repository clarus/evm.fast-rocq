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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).

Definition ordinary p := forall s r t,run p s r t->r<>Some panSem.Continue.
Fixpoint check p : bool :=
 match p with
 | Skip|Assign _ _ _|Store _ _|StoreByte _ _|panLang.Break|panLang.Return _|Raise _ _=>true
 | Seq l r|If _ l r => check l && check r
 | Dec _ _ _ a | DecCall _ _ _ _ a=>check a
 | Call (Some (_,Some (_,(_,q)))) _ _=>check q
 | Call _ _ _=>true
 | _=>false end.
Lemma no p : check p=true->ordinary p.
Proof.
 revert p. fix IH 1. intros p A s r t [E H] X. subst r.
 destruct p as [|x sh e q|k y e| | | | |l q|e l q|e q| | |k f xs|x sh f xs q| | | | | | |];
 cbn [check] in A;try discriminate A;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 all: try solve [discriminate E].
 - destruct (eval s e);[|discriminate E]. destruct (bool_decide _);[|discriminate E].
   destruct (evaluate (q,_)) as [z u] eqn:J. injection E as R T;subst z.
   exact (IH _ A _ _ _ (conj J H) eq_refl).
 - destruct (eval s e);[|discriminate E]. destruct (is_valid_value _ _ _ _);discriminate E.
 - repeat match type of E with context[match ?z with _=>_ end]=>destruct z;try discriminate E end.
 - repeat match type of E with context[match ?z with _=>_ end]=>destruct z;try discriminate E end.
 - apply Bool.andb_true_iff in A as [L R]. rewrite fix_clock_evaluate in E.
   destruct (evaluate (l,s)) as [[v|] u] eqn:G.
   + injection E as U V;subst v. exact (IH _ L _ _ _ (conj G H) eq_refl).
   + exact (IH _ R _ _ _ (conj E H) eq_refl).
 - apply Bool.andb_true_iff in A as [L R].
   destruct (eval s e) as [[[w]| | ]|];try discriminate E.
   destruct (negb _);[exact (IH _ L _ _ _ (conj E H) eq_refl)|exact (IH _ R _ _ _ (conj E H) eq_refl)].
 - destruct (OPT_MMAP _ _);[|discriminate E].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|discriminate E].
   destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
   destruct (evaluate (p,_)) as [[[| | | |v|id v| ]|] u];try discriminate E.
   + destruct (negb _);[discriminate E|]. destruct k as [[[[kind n]|] h0]|];try discriminate E.
     destruct (is_valid_value _ _ _ _);discriminate E.
   + destruct k as [[vk [[eid [y q]]|]]|];try discriminate E.
     destruct (bool_decide _);[|discriminate E]. destruct (FLOOKUP _ _);[|discriminate E].
     destruct (_ && _)%bool;[exact (IH _ A _ _ _ (conj E H) eq_refl)|discriminate E].
 - destruct (OPT_MMAP _ _);[|discriminate E].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|];[|discriminate E].
   destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
   destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u];try discriminate E.
   destruct (_ && _)%bool;[|discriminate E].
   destruct (evaluate (q,_)) as [z h] eqn:J. injection E as U V;subst z.
   exact (IH _ A _ _ _ (conj J H) eq_refl).
 - repeat match type of E with context[match ?z with _=>_ end]=>destruct z;try discriminate E end.
 - repeat match type of E with context[match ?z with _=>_ end]=>destruct z;try discriminate E end.
Qed.
Lemma forwarded p s r t : check p=true->run p s r t->onward r=true->r=None.
Proof.
 intros A B K. destruct r as [[]|];try discriminate K;[exfalso;exact (no p A _ _ _ B eq_refl)|reflexivity].
Qed.
Lemma frames : ordinary FrameCode.step.
Proof. apply no;reflexivity. Qed.
