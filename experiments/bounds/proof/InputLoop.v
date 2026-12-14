From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputGuard.
Example input_installed : FLOOKUP installed (strlit "input_blob") = binding guestFn_input_blob.
Proof. exact (eq_refl (binding guestFn_input_blob) <: FLOOKUP installed (strlit "input_blob") = binding guestFn_input_blob). Qed.
Local Opaque installed enhanced.
Section Price.
Context {F : Type}.
Theorem acquisition : @Cost F installed (routine guestFn_input_blob) 134217729.
Proof.
 destruct (open_prices _ g2prices) as (_&_&_&_&A&_).
 cbn [routine guestFn_input_blob body].
 apply dec_bound. change 134217729 with (0+134217729).
 apply compose;[apply zero_cost;exact I|].
 apply gate;[|lia].
 change 134217729 with (1+2+(((1073741808+7)/8)+0)).
 eapply under_deccall;[discriminate|exact enhanced_sound|exact A|].
 apply under_dec;[discriminate|]. apply under_dec;[discriminate|].
 apply after;[apply copy_bound;lia|apply zero_cost;exact I].
Qed.
End Price.
