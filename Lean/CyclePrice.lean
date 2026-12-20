import RingResult
import TraceRate

/-!
# Native weighted and singleton comparisons for a cycle

A simultaneous open path lift characterizes the singleton comparison.
For a diagonal demand both native comparisons are decided by the square
of the edge alphabet size.
-/
namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto.RingNet
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {m : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    {I : Fin (m+1) → Type} [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]

theorem cycle_price_iff [Inhabited E]
    (X : (∀ p,I p) → Z) (Y : (Fin (m+1) → E × E) → Z)
    (hy : ι ∘ Y = wire m E) :
    (tensor X,0) ≼ {(tensor (I := fun _ => E × E) Y,0)} ↔ TraceRate E (ι ∘ X) := by
  rw [singleton_iff_exact,exact_iff_ordinary,hy]
  exact trace_rate_iff E _

variable [Nonempty E]

theorem cycle_weighted_iff
    (X : (∀ p,I p) → Z) (Y : (Fin (m+1) → E × E) → Z)
    (hy : ι ∘ Y = wire m E) :
    (tensor X,0) ≼ {(tensor X,1),(tensor (I := fun _ => E × E) Y,0)} ↔
      Eto.Dyadic (J := fun _ => E × E) (ι ∘ X) (wire m E) := by
  rw [← seed_order,rational_order,compareQ_iff_comparison,← Eto.dyadic_iff_comparison,hy]

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem cycle_diag_iff (hm : 0 < m)
    (X : (Fin (m+1) → D) → Z) (Y : (Fin (m+1) → E × E) → Z)
    (hx : ι ∘ X = diag m D) (hy : ι ∘ Y = wire m E) :
    (tensor (I := fun _ : Fin (m+1) => D) X,0) ≼
        {(tensor X,1),(tensor (I := fun _ => E × E) Y,0)} ↔
      (tensor X,0) ≼ {(tensor Y,0)} := by
  rw [cycle_weighted_iff _ _ hy,singleton_iff_exact,exact_iff_ordinary,hx,hy]
  exact Eto.RingNet.iff_exact hm

theorem cycle_diag_weighted_capacity (hm : 0 < m)
    (X : (Fin (m+1) → D) → Z) (Y : (Fin (m+1) → E × E) → Z)
    (hx : ι ∘ X = diag m D) (hy : ι ∘ Y = wire m E) :
    (tensor (I := fun _ : Fin (m+1) => D) X,0) ≼
        {(tensor X,1),(tensor (I := fun _ => E × E) Y,0)} ↔
      Fintype.card D ≤ (Fintype.card E)^2 := by
  rw [cycle_weighted_iff _ _ hy,hx]
  exact Eto.RingNet.iff_capacity hm

theorem cycle_diag_capacity (hm : 0 < m)
    (X : (Fin (m+1) → D) → Z) (Y : (Fin (m+1) → E × E) → Z)
    (hx : ι ∘ X = diag m D) (hy : ι ∘ Y = wire m E) :
    (tensor (I := fun _ : Fin (m+1) => D) X,0) ≼ {(tensor (I := fun _ => E × E) Y,0)} ↔
      Fintype.card D ≤ (Fintype.card E)^2 :=
  (cycle_diag_iff hm X Y hx hy).symm.trans (cycle_diag_weighted_capacity hm X Y hx hy)

end Tensor.Arrays
