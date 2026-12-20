import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! # A fixed dictionary of repeated chain rows and coordinate spikes -/

namespace Eto.Alphabet

def chain (m B : ℕ) (j : Fin m) (i : Fin (m+1)) : ℤ :=
  (if i = j.castSucc then 1 else 0) + (B:ℤ) * (if i = j.succ then 1 else 0)

def letter (G : Type) [DecidableEq G] (m B : ℕ) (a : Fin m ⊕ (G × Fin (m+1)))
    (x : G × Fin (m+1)) : ℤ :=
  a.elim (fun j => chain m B j x.2) (fun y => if x = y then 1 else 0)

end Eto.Alphabet
