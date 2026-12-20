import ExactOne
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A cycle with an edge labelled i entering vertex i.
At each vertex the output ports record the incoming and outgoing labels. -/
namespace Eto.RingNet
open scoped Classical

def wire (m : ℕ) (E : Type) [DecidableEq E] (x : Fin (m+1) → E × E) : ℚ :=
  if ∀ i, (x i).2 = (x (finRotate (m+1) i)).1 then 1 else 0

def diag (m : ℕ) (D : Type) [DecidableEq D] (x : Fin (m+1) → D) : ℚ :=
  if ∀ i, x i = x 0 then 1 else 0

def Code (m : ℕ) (D E : Type) (c : ℕ) : Prop :=
  ∃ (col : D → Fin c) (lab : D → Fin (m+1) → E),
    ∀ x : Fin (m+1) → D, (∀ i, col (x i) = col (x 0)) →
      (∀ i, lab (x i) (finRotate (m+1) i) = lab (x (finRotate (m+1) i)) (finRotate (m+1) i)) →
      ∀ i, x i = x 0

end Eto.RingNet
