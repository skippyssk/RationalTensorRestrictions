import Concrete
import Mathlib.NumberTheory.NumberField.Basic

/-! Forget the block partition, retaining integer-ring entries and a
uniform archimedean bound. The dyadic denominator can vary by term. -/
open Filter
namespace Eto
variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type} [∀ p, Fintype (J p)]

abbrev KMatrix (K : Type) (I J : P → Type) (n : ℕ) :=
  ∀ p, (Fin n → I p) → (Fin n → J p) → K

def KBound {K : Type} [Field K] (h : ℕ) (a : K) : Prop :=
  IsIntegral ℤ a ∧ ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (2:ℝ)^h

def evalK {K : Type} [Field K] {n : ℕ} (u : (∀ p, J p) → ℤ)
    (M : KMatrix K I J n) (x : Words I n) : K :=
  ∑ y : Words J n, ((∏ i, u (y i) : ℤ) : K) *
    ∏ p, M p (fun i => x i p) (fun i => y i p)

def GlobalTest (K : Type) [Field K] [NumberField K]
    (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ (c : ℕ) (ε : ℝ), 0 < c → 0 < ε →
  ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (W : Type) (_ : Fintype W)
    (d : W → ℕ) (k : W → K) (M : W → KMatrix K I J n),
    (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
    (∀ i, d i ≤ H*n) ∧ (∀ i, KBound (H*n) (k i)) ∧
    (∀ i p r s, KBound (H*n) (M i p r s)) ∧
    ∀ x : Words I n, ∃ z l : K, IsIntegral ℤ z ∧
      ((∏ j, t (x j) : ℤ) : K) =
        (∑ i, (k i / 2^(d i)) * evalK u (M i) x) + 2^(c*n)*z + l ∧
      ∀ σ : K →+* ℂ, ‖σ l‖ ≤ ((2:ℝ)^(c*n))⁻¹
end Eto
