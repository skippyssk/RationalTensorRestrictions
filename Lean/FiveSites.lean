import LineCuts
import Mathlib.Data.Fintype.Pi

/-!
# The five-site obstruction for general metrics

Give the three sites 0, 1, 2 one colour and the two sites 3, 4 another.
Demand is one on distinct sites of the same colour, supply is one on
opposite colours. Count both orientations. The metric is the shortest
path distance on the complete bipartite graph with these two parts.
-/

namespace Eto.Wires
noncomputable section

private def colour (i : Fin 5) : Bool := decide (i.val < 3)
private def internalEdge (i j : Fin 5) : ℕ :=
  if i ≠ j ∧ colour i = colour j then 1 else 0
private def crossEdge (i j : Fin 5) : ℕ :=
  if colour i = colour j then 0 else 1
private def pathLength (i j : Fin 5) : ℕ :=
  2 * internalEdge i j + crossEdge i j

private def charge (w d : Fin 5 → Fin 5 → ℕ) : ℕ := ∑ i, ∑ j, w i j * d i j
private def separates (c : Fin 5 → Bool) (i j : Fin 5) : ℕ :=
  if c i = c j then 0 else 1

private def liftWeights (w : Fin 5 → Fin 5 → ℕ) (i j : Fin 5) : ℝ := w i j

private theorem lift_price (w d : Fin 5 → Fin 5 → ℕ) :
    price (liftWeights w) (liftWeights d) = (charge w d : ℝ) := by
  simp only [price,liftWeights,charge,Nat.cast_sum,Nat.cast_mul]

private theorem lift_cut (S : Set (Fin 5)) :
    price (liftWeights internalEdge) (cut S) ≤ price (liftWeights crossEdge) (cut S) := by
  classical
  let c : Fin 5 → Bool := fun i => decide (i ∈ S)
  have eq : cut S = liftWeights (separates c) := by
    funext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [cut,liftWeights,separates,c,hi,hj]
  have allCuts : ∀ a : Fin 5 → Bool,
      charge internalEdge (separates a) ≤ charge crossEdge (separates a) := by
    decide +kernel
  rw [eq,lift_price,lift_price]
  exact Nat.cast_le.mpr (allCuts c)

/-- All cut tests hold, but a genuine five-point metric reverses the
price inequality. This concerns the metric implication alone. -/
theorem five_sites :
    ∃ x y d : Fin 5 → Fin 5 → ℝ,
      (∀ i j, 0 ≤ x i j ∧ 0 ≤ y i j) ∧
      (∀ i j, x i j = x j i ∧ y i j = y j i) ∧
      (∀ S, price x (cut S) ≤ price y (cut S)) ∧
      (∀ i j, 0 ≤ d i j) ∧ (∀ i j, d i j = 0 ↔ i = j) ∧
      (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k) ∧
      price x d = 16 ∧ price y d = 12 ∧ price x d > price y d := by
  refine ⟨liftWeights internalEdge,liftWeights crossEdge,liftWeights pathLength,
    fun _ _ => ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩,?_,lift_cut,
    fun _ _ => Nat.cast_nonneg _,?_,?_,?_,?_⟩
  · simp only [liftWeights,Nat.cast_inj]
    decide +kernel
  · simp only [liftWeights,Nat.cast_eq_zero]
    decide +kernel
  · simp only [liftWeights,Nat.cast_inj]
    decide +kernel
  · simp only [liftWeights,← Nat.cast_add,Nat.cast_le]
    decide +kernel
  · have costs : charge internalEdge pathLength = 16 ∧ charge crossEdge pathLength = 12 := by
      decide +kernel
    rw [lift_price,lift_price,costs.1,costs.2]
    exact_mod_cast (show (16:ℕ) = 16 ∧ (12:ℕ) = 12 ∧ (16:ℕ) > 12 by decide)

end
end Eto.Wires
