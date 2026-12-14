From Galette Require Import Base.
From InitE.Compilation Require Import FrontendWords.
From Candidate Require Import BatchBasis.
Open Scope N_scope.
From Candidate Require Group000 Group026 Group058 Group087 Group088 Group090 Group091 Group118 Group142 Group160 Group170 Group171 Group192 Group214 Group240 Group268 Group299 Group325 Group357 Group389 Group412 Group444 Group476 Group508 Group531 Group544 Group560 Group574 Group586 Group596 Group615 Group632 Group640 Group641 Group662 Group694 Group719 Group737 Group754 Group755 Group775 Group790 Group799 Group805.

Definition optimized := Group000.after ++ Group026.after ++ Group058.after ++ Group087.after ++ Group088.after ++ Group090.after ++ Group091.after ++ Group118.after ++ Group142.after ++ Group160.after ++ Group170.after ++ Group171.after ++ Group192.after ++ Group214.after ++ Group240.after ++ Group268.after ++ Group299.after ++ Group325.after ++ Group357.after ++ Group389.after ++ Group412.after ++ Group444.after ++ Group476.after ++ Group508.after ++ Group531.after ++ Group544.after ++ Group560.after ++ Group574.after ++ Group586.after ++ Group596.after ++ Group615.after ++ Group632.after ++ Group640.after ++ Group641.after ++ Group662.after ++ Group694.after ++ Group719.after ++ Group737.after ++ Group754.after ++ Group755.after ++ Group775.after ++ Group790.after ++ Group799.after ++ Group805.after.
Lemma inputs_eq : FrontendWords.words = Group000.before ++ Group026.before ++ Group058.before ++ Group087.before ++ Group088.before ++ Group090.before ++ Group091.before ++ Group118.before ++ Group142.before ++ Group160.before ++ Group170.before ++ Group171.before ++ Group192.before ++ Group214.before ++ Group240.before ++ Group268.before ++ Group299.before ++ Group325.before ++ Group357.before ++ Group389.before ++ Group412.before ++ Group444.before ++ Group476.before ++ Group508.before ++ Group531.before ++ Group544.before ++ Group560.before ++ Group574.before ++ Group586.before ++ Group596.before ++ Group615.before ++ Group632.before ++ Group640.before ++ Group641.before ++ Group662.before ++ Group694.before ++ Group719.before ++ Group737.before ++ Group754.before ++ Group755.before ++ Group775.before ++ Group790.before ++ Group799.before ++ Group805.before.
Proof. vm_cast_no_check (eq_refl FrontendWords.words). Qed.
Theorem word_pipeline_eq : word_to_word.compile
 (backend.word_to_word_conf CompilerConfig.checkpointBackendConfig) CompilerConfig.ac FrontendWords.words = ([],optimized).
Proof.
 rewrite by_batches,inputs_eq. unfold optimized.
 repeat rewrite batch_app.
 rewrite Group000.checked.
 rewrite Group026.checked.
 rewrite Group058.checked.
 rewrite Group087.checked.
 rewrite Group088.checked.
 rewrite Group090.checked.
 rewrite Group091.checked.
 rewrite Group118.checked.
 rewrite Group142.checked.
 rewrite Group160.checked.
 rewrite Group170.checked.
 rewrite Group171.checked.
 rewrite Group192.checked.
 rewrite Group214.checked.
 rewrite Group240.checked.
 rewrite Group268.checked.
 rewrite Group299.checked.
 rewrite Group325.checked.
 rewrite Group357.checked.
 rewrite Group389.checked.
 rewrite Group412.checked.
 rewrite Group444.checked.
 rewrite Group476.checked.
 rewrite Group508.checked.
 rewrite Group531.checked.
 rewrite Group544.checked.
 rewrite Group560.checked.
 rewrite Group574.checked.
 rewrite Group586.checked.
 rewrite Group596.checked.
 rewrite Group615.checked.
 rewrite Group632.checked.
 rewrite Group640.checked.
 rewrite Group641.checked.
 rewrite Group662.checked.
 rewrite Group694.checked.
 rewrite Group719.checked.
 rewrite Group737.checked.
 rewrite Group754.checked.
 rewrite Group755.checked.
 rewrite Group775.checked.
 rewrite Group790.checked.
 rewrite Group799.checked.
 rewrite Group805.checked.
 reflexivity.
Qed.
