From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0408 : list Row3 := [
 (277596,(400,161));
 (277996,(1568,1157));
 (278304,(1260,838));
 (279120,(444,264));
 (279564,(452,372));
 (279768,(248,244));
 (280016,(732,660));
 (280748,(396,778))].
Theorem raised0408 : forallb (test rates floorAt) rows0408 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0408 = true). Qed.
