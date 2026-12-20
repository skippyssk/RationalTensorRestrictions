import NativeBridge

open Filter Real NumberField
namespace Tensor.Arrays
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

/-- Subexponentially many exact rational local restrictions, no error terms.
The scalar of each copy can be absorbed into one site if the sites are nonempty. -/
def ExactQ (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℚ) (b : K → ℚ),
      (Fintype.card K : ℝ) ≤ exp (ε*n) ∧
      ∀ a : Words I n, (∏ i, ι (x (a i))) =
        ∑ j, b j * ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, ι (y (s i))

end
end Tensor.Arrays
