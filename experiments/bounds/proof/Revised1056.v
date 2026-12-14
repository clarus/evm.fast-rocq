From Galette Require Import Base.
From Candidate Require Import Tolls Accounting Rates NativeReserve.
Open Scope N_scope.
Definition rows1056 : list Row3 := [
 (963836,(164,154));
 (964000,(896,62922));
 (964164,(732,55973));
 (964896,(432,299));
 (965328,(2872,210355467));
 (965556,(2644,210355257));
 (965600,(2600,2594));
 (968200,(6604,315615721))].
Theorem raised1056 : forallb (test rates floorAt) rows1056 = true.
Proof. exact (eq_refl true <: forallb (test rates floorAt) rows1056 = true). Qed.
