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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Guards Affine Access HeaderReturn ScratchArena HeapCode HeapRoom HeapFlow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Import panLang.
Definition ended p := match p with
 | Raise _ _ | Seq (Call (Some (None,None)) _ _) (Raise _ _) =>true | _=>false end.
Lemma ending p : ended p=true -> stops p.
Proof.
 destruct p as [| | | | | | |p q| | | | | | | | | | | | |];try discriminate;[|intros;apply raise].
 destruct p as [| | | | | | | | | | | |k f xs| | | | | | | |];try discriminate.
 destruct k as [[[[kind x]|] [h|]]|];try discriminate. destruct q;try discriminate;intros;apply insist,raise.
Qed.
Definition admissible (k:option (option (varkind*varname)*option (decname*(varname*prog 64)))) :=
 match k with
 | Some (Some (Global,_),_)=>false
 | Some (_,Some (_,(_,p)))=>ended p
 | _=>true end.
Lemma direct f xs k : admissible k=true -> safe f -> flow (Call k f xs).
Proof.
 intros M A s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a|id v| ]|] u] eqn:F;try (reject E).
 - specialize (A _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
   destruct (negb _);[reject E|].
   destruct k as [[[[[] x]|] h]|];try discriminate M;
     try destruct (is_valid_value _ _ _ _);injection E as U V;subst;try contradiction;exact A.
 - destruct k as [[vk [[id' [x p]]|]]|];try (reject E).
   destruct (bool_decide _);[|reject E]. destruct (FLOOKUP _ _);[|reject E].
   destruct (_ && _)%bool;[|reject E]. exfalso;refine (ending p _ _ _ _ E R).
   destruct vk as [[[] i]|];exact M || discriminate M.
Qed.
Definition leaf p := match p with
 | Skip| Assign Local _ _| panLang.Return _| Break|Continue|Raise _ _
 | Store _ _| StoreByte _ _|Primitive _ _ _=>true
 | Assign Global x _=> if decide (x=hp) then false else true
 | _=>false end.
Lemma atom p : leaf p=true -> flow p.
Proof.
 destruct p as [| |k x e| | | | | | | | | | | | | | | | | |];try discriminate.
 all: try solve [intros _ s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
  repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
  injection E as U V;subst;reflexivity].
 destruct k;[|cbn [leaf];destruct (decide _) as [X|X];[discriminate|]];
 intros _ s r t C E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 destruct (eval s e);try destruct (is_valid_value _ _ _ _);injection E as H U;subst;try reflexivity.
 unfold room. cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
 destruct (decide _);[congruence|reflexivity].
Qed.
Definition marked (fs:list funname) f := List.existsb (fun g=>bool_decide (g=f)) fs.
Fixpoint inspect (fs:list funname) p :=
 match p with
 | Dec _ _ _ q | While _ q => inspect fs q
 | DecCall _ _ f _ q => (marked fs f && inspect fs q)%bool
 | Call k f _ => (admissible k && marked fs f)%bool
 | If _ p q | Seq p q => (inspect fs p && inspect fs q)%bool
 | _ => leaf p end.
Definition valid (fs:list funname) := forall f,marked fs f=true->safe f.
Theorem sound fs : valid fs -> forall p,inspect fs p=true -> flow p.
Proof.
 intros A. fix IH 1.
 intros p H; destruct p as [| | | | | | | | | | | | | | | | | | | |];
 try solve [apply atom;exact H];cbn [inspect] in H;try apply Bool.andb_true_iff in H as [B D].
 - apply local,IH,H.
 - apply compose;apply IH;assumption.
 - apply choose;apply IH;assumption.
 - apply HeapFlow.repeat,IH,H.
 - apply direct;[assumption|apply A;assumption].
 - apply receive;[apply A|apply IH];assumption.
Qed.
