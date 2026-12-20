/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import Spectrum
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
import OAI.NumberTheory.Transcendence.TensorRate.Layout

namespace Tensor.Actual
open Arrays
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {P : Type} [Fintype P]

def obj {I : P → Type} [∀ p, Fintype (I p)] (x : (∀ p, I p) → ℚ) : Obj ℚ P :=
  (Raw.of (cart I) x).obj

def family (f : Obj ℚ P → ℝ) : Family ℚ P :=
  fun _ _ _ x => f (obj x)

end
end Tensor.Actual
