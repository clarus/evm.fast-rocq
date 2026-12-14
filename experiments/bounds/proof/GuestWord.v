From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require stackLang.
Import stackLang(store_name(..)).
From Galette.cakeml.compiler.backend Require Import backend_common wordLang.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts clock code.
From Galette.cakeml.pancake Require loopLang panLang.
From Galette.cakeml.pancake Require Import loop_to_word.
From Galette.cakeml.pancake.semantics Require loopSem loopProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Open Scope N_scope.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
Open Scope N_scope.
From InitE.Compilation Require Import FrontendCrep FrontendLoops FrontendWords.
From Galette.cakeml.pancake.semantics Require crepSem.
From Candidate Require Import BankConcrete LoopWord.


From Candidate Require Import BankWord WordInitial Prepared Tight ToCrep.
From InitE.InitE Require Import SourceSemantics Parameters.
From InitE.Guest Require Import GasLimit HostMemory.
From Galette.cakeml.pancake.semantics Require panSem.
Section Transfer.
Context {c : Type}.
Implicit Types w : wordSem.state 64 c HostMemory.
Definition valid_initial i w :=
 mdomain w = ordinaryDomain UNION free /\ sh_mdomain w = sharedDomain /\
 (forall a, ordinaryDomain a -> memory w a = crep_to_loopProof.wlab_wloc (sourceMemory a)) /\
 (forall a, mdomain w a -> exists v, memory w a = Word v) /\
 be w = false /\ ffi w = sourceFfi i /\
 FLOOKUP (store w) CurrHeap = Some (Word (n2w sourceBase)) /\
 FLOOKUP (store w) HeapLength = Some (Word (n2w ((stackStart-sourceBase)/2))) /\
 lookup 0 (locals w) = Some (Loc 1 0) /\ code w = fromAList FrontendWords.words.
Definition unlabel (x : word_loc 64) :=
 match x with Word v => panSem.Word v | _ => panSem.Word (n2w 0) end.
Definition lift_memory w a := unlabel (memory w a).
Definition middle w j : loopSem.state 64 HostMemory :=
 loopSem.mk_state LN FEMPTY (memory w) (mdomain w) (sh_mdomain w) j
  (fromAList loops) (be w) (ffi w) (n2w sourceBase) (n2w stackStart).
Theorem guest_word i w s k o e :
 sourceBehaviour i = Terminate o e -> ready i s -> Minimal s entryName k o e ->
 valid_initial i w ->
 exists j, j <= 37*(k+1) /\ word_run w j o e.
Proof.
 intros T R H (D&Sh&M&NL&B&F&G&L&A&C).
 assert (S : forall a, ordinaryDomain a -> sourceMemory a = lift_memory w a).
 { intros a Ha. unfold lift_memory. rewrite M by exact Ha. destruct (sourceMemory a);reflexivity. }
 destruct (flex_start _ _ _ _ _ _ S T R H) as (r&u&E&X&Y).
 set (x:= crepSem.set_clock (SUC k) (image i (lift_memory w))).
 set (l:=middle w (SUC k)).
 assert (P : crep_ready x l).
 { split.
   - unfold crep_to_loopProof.state_rel, x, l, image, middle.
     cbn [crepSem.clock crepSem.set_clock crepSem.memaddrs crepSem.sh_memaddrs crepSem.be
        crepSem.ffi crepSem.base_addr crepSem.top_addr loopSem.mdomain loopSem.sh_mdomain
        loopSem.clock loopSem.be loopSem.ffi loopSem.base_addr loopSem.top_addr].
     repeat split;congruence.
   - split.
     + change (crep_to_loopProof.mem_rel (lift_memory w) (memory w) (ordinaryDomain UNION free)).
       intros a Ha. unfold lift_memory. destruct (NL a ltac:(rewrite D;exact Ha)) as [v V].
       rewrite V. reflexivity.
     + split;[intros a v V;discriminate|repeat split;reflexivity]. }
 assert (W : word_ready l (set_clock (SUC k) w)).
 { split.
   - exists (n2w ((stackStart-sourceBase)/2)).
     do 6 (split;[reflexivity|]).
     rewrite !ALOOKUP_fmap_to_alist. split;[exact G|]. split;[exact L|].
     split;[reflexivity|intros a v V;discriminate].
   - split;[reflexivity|]. split;[exact A|exact C]. }
 assert (O : crep_final r o).
 { destruct r as [r|];[destruct r|];try contradiction; unfold crep_final; eauto. }
 destruct (through_word x u r l _ o E O P W) as (n&Z&v&t&U&V&Q).
 exists n. split.
 - change (n + 36 * crepSem.clock u <= 37 * SUC k) in Z. lia.
 - exists v,t. split;[exact U|]. rewrite <-Y. auto.
Qed.
End Transfer.
