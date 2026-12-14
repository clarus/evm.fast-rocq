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
From Candidate.Round Require Import Mapped Charge Progress Affine Meter MeterCall Quiet Scoped Rate FiniteWalk Walks Ledger Syntax DeletePrice InsertScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Definition instance := (prog 64*N)%type.
Definition enough p n := match p with
 | While e q => forall s k,proper s->moves e q s k->1+N.of_nat k<=n
 | _ => False end.
Definition sufficient (xs:list instance):=List.Forall (fun i=>enough (fst i) (snd i)) xs.
Fixpoint cap (xs:list instance) p := match xs with
 | []=>None
 | (q,n)::l=> if programs q p then Some n else cap l p end.
Lemma sound xs p n : sufficient xs -> cap xs p=Some n->enough p n.
Proof.
 intros A. induction A as [|[q b] l B M IH];[discriminate|].
 cbn [cap]. destruct (programs q p) as [->|];[intro H;injection H as H;subst n;exact B|apply IH].
Qed.
Definition allowance xs e p b := match turns refined e p b with
 | Some n=> Some n
 | None => cap xs (While e p) end.
Theorem priced xs e p b n : sufficient xs ->allowance xs e p b=Some n->
 Meter.finite p b -> Meter.finite (While e p) (n*(1+b)).
Proof.
 intros A H B. unfold allowance in H. destruct (turns _ _ _ _) as [m|] eqn:U.
 - injection H as H;subst m. destruct (evidence _ _ _ _ _ U) as [R Q]. exact (repeated e p R _ _ Q B).
 - pose proof (sound _ _ _ A H) as V. cbn [enough] in V.
   intros s r t P E K. destruct (account _ _ _ B _ _ _ P E K) as (k&M&T).
   specialize (V _ _ P M). unfold none. rewrite N.add_0_r.
   eapply N.le_trans;[exact T|apply N.add_le_mono_r,N.mul_le_mono_r,V].
Qed.
Fixpoint loops p := match p with
 | Seq l r|If _ l r => List.app (loops l) (loops r)
 | Dec _ _ _ a | DecCall _ _ _ _ a
 | Call (Some (_,Some (_,(_,a)))) _ _ =>loops a
 | While e q=>p::loops q
 | _=>[] end.
Definition at_fn f i := List.nth i (loops (routine f)) Skip.
Definition truncate := at_fn guestFn_htab_truncate 0.
Definition pop := at_fn guestFn__mpt_delete_node_body 1.
Definition encode := at_fn guestFn__node_rlp_fill 0.
Definition witness := at_fn guestFn__decode_witness_node_body 0.
Definition frames := at_fn guestFn_run_frames 0.
Definition euclidean := at_fn guestFn_fq12_inv 0.
Definition division := at_fn guestFn_fq12_inv 1.
Definition targets a b c d e f g : list instance :=
 [(truncate,a);(pop,b);(encode,c);(witness,d);(frames,e);(euclidean,f);(division,g)].
Lemma covered a b c d e f g :
 enough truncate a->enough pop b->enough encode c->enough witness d->
 enough frames e->enough euclidean f->enough division g->
 sufficient (targets a b c d e f g).
Proof.
 intros A B C D E F G. unfold sufficient,targets;repeat constructor;assumption.
Qed.
