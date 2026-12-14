From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import MachineInitialization SubmissionModel SourceSemantics.
From InitE.Guest Require Import HostMemory.
From InitE.Target Require Import ReducedTypes Configuration.
From Candidate Require Import Synthesis FiniteShape.
Open Scope N_scope.
From InitE.InitE Require Import Parameters.
From Candidate Require Import FiniteHost FunSize Volume StepLink HostTrace Orbit.
Definition span (base len:N) :=
 map (fun i=>n2w (base+N.of_nat i):word 64) (seq 0 (N.to_nat len)).
Lemma span_count a n : count (span a n)=n.
Proof. unfold span;rewrite mapped. unfold count;rewrite length_seq,N2Nat.id;reflexivity. Qed.
Lemma span_in a n x : a<=w2n x -> w2n x<a+n -> In x (span a n).
Proof.
 intros A B. apply in_map_iff. exists (N.to_nat (w2n x-a)).
 split;[rewrite N2Nat.id,N.add_sub_assoc by assumption;rewrite N.add_comm,N.add_sub;apply n2w_w2n|apply in_seq;lia].
Qed.
Definition writeKeys :=
 span initialPc codeSizeLimit ++ span ramStart (outputStart-ramStart)
 ++ span outputEnd (ramEnd-outputEnd).
Definition hostKeys := span inputStart inputSize ++ span outputStart outputSize.
Lemma key_count : count writeKeys=31272665088.
Proof. unfold writeKeys;rewrite !cat,!span_count;reflexivity. Qed.
Lemma host_count : count hostKeys=134283264.
Proof. unfold hostKeys;rewrite !cat,!span_count;reflexivity. Qed.
Lemma has_key sub a : programDomain sub a -> In a writeKeys.
Proof.
 intros [[[X|X] H] _]. 
 - apply in_or_app;left;apply span_in;tauto.
 - apply in_or_app;right;apply in_or_app.
   assert (T:~(outputStart<=w2n a /\ w2n a<outputEnd)) by (intro Y; apply H;right;exact Y).
   destruct (N.lt_ge_cases (w2n a) outputStart);[left|right];apply span_in;lia.
Qed.
Lemma has_host a : submissionSharedDomain a -> In a hostKeys.
Proof.
 intros [[X Y]|[X Y]];apply in_or_app;[left|right];apply span_in;assumption.
Qed.
Lemma initially i : framed (guestHostMemory i).
Proof.
 intros a H. unfold guestHostMemory. cbv zeta.
 destruct ((inputStart <=? w2n a) && (w2n a <? inputEnd)) eqn:E.
 - exfalso;apply H;left. rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt in E;exact E.
 - destruct ((outputStart <=? w2n a) && (w2n a <? outputEnd)) eqn:F;[|reflexivity].
   exfalso;apply H;right. rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt in F;exact F.
Qed.
Definition variants {T:Type} (d:T) (l:list (word 64)) (vs:list T) (base:word 64 -> T) :=
 map (fun f a=>if classical_dec (In a l) then f a else base a) (tables address_eq d vs l).
Lemma varying {T:Type} (d:T) l vs base f :
 covers vs -> (forall a,~In a l -> f a=base a) -> In f (variants d l vs base).
Proof.
 intros H F. destruct (tables_cover address_eq d vs l f H) as (g&L&G).
 apply in_map_iff. exists g;split;[|assumption].
 apply functional_extensionality;intro a. destruct (classical_dec (In a l));[apply G|symmetry;apply F];assumption.
Qed.
Lemma variant_count {T:Type} (d:T) l vs base :
 count (variants d l vs base)=count vs ^ count l.
Proof. unfold variants;rewrite mapped,table_card; reflexivity. Qed.
