(** Control projections computed with the pinned challenge decoder. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From InitE.Target Require Import ReducedTypes ReducedDecode.
Open Scope N_scope.
Inductive flow : Type :=
 | Next | Jump (d : N) | Test (d : N) | Indirect | Unchecked.
Definition disp {n} (off : word n) := w2n (word_lsl (sw2sw off : word 64) 1).
Definition project (i : instruction) : flow :=
 match i with
 | Branch (JAL (_,d)) => Jump (disp d)
 | Branch (JALR _) => Indirect
 | Branch (BEQ (_,(_,d))) | Branch (BGE (_,(_,d))) | Branch (BGEU (_,(_,d)))
 | Branch (BLT (_,(_,d))) | Branch (BLTU (_,(_,d))) | Branch (BNE (_,(_,d))) => Test (disp d)
 | ArithI (ADDI _) | ArithI (ANDI _) | ArithI (AUIPC _) | ArithI (LUI _)
 | ArithI (ORI _) | ArithI (XORI _)
 | ArithR (ADD _) | ArithR (AND _) | ArithR (OR _) | ArithR (SLTU _)
 | ArithR (SUB _) | ArithR (XOR _) | Load (LD _) | Load (LBU _)
 | MulDiv (MUL _) | MulDiv (MULHU _) | Shift (SLL _) | Shift (SLLI _)
 | Shift (SRAI _) | Shift (SRL _) | Shift (SRLI _) | Store (SD _) | Store (SB _) => Next
 | _ => Unchecked
 end.
Definition quad (a b c d : word 8) : word 32 :=
 word_concat d (word_concat c (word_concat b a : word 16) : word 24).
Definition class4 a b c d :=
 if fcp_index a 1 && fcp_index a 0 then project (Decode (quad a b c d)) else Unchecked.
Fixpoint classify (xs : list (word 8)) :=
 match xs with
 | a::b::c::d::rest => class4 a b c d :: classify rest
 | [] => []
 | _ => [Unchecked]
 end.
