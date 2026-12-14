From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows0704 : list Row3 := [
 (483512,(608,375));
 (484120,(480,298));
 (484600,(1376,1854));
 (485976,(1268,2280));
 (487244,(2660,26088815));
 (489904,(2268,26110036));
 (492172,(3040,26093873));
 (495212,(1416,25994773))].
Theorem raised0704 : forallb (test rates floorAt) rows0704 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows0704 = true). Qed.
