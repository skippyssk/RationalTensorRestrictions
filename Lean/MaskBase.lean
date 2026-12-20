import Concrete

/-! # All the short linear relations on a common family of local images -/

open Filter
namespace Eto
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
  [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

def ShortMasks (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^(L*n)) →
        (∀ w, ∑ a, e a * contract u (M w) a = 0) → ∑ a, e a * tpow t n a = 0

end Eto
