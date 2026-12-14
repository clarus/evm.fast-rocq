From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0808 : list Row3 := [
 (604220,(156,71));
 (604376,(280,101));
 (604656,(448,367));
 (605104,(16,17));
 (605120,(5008,127127));
 (610128,(7860,172214));
 (617988,(2056,300553));
 (619020,(1024,299527))].
Theorem raised0808 : forallb (test rates floorAt) rows0808 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0808 = true). Qed.
