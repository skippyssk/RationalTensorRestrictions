import RingFilter
import Resistance

/-! # Even some valid common cycle approximants resist output filters -/
namespace Eto.Hidden
open Eto.MixedCover Eto.RingNet Eto.Support
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open Chain (Bits ones)
noncomputable section

abbrev tri := iwire 2 (Fin 2)

variable {n : ℕ}

theorem triangle_one : OneStep (I := Bits) (J := Source)
    (fun a => (ones a : ℚ)) (RingNet.wire 2 (Fin 2)) := by
  refine ⟨fun _ _ s => if s = (0,0) then 1 else 0,fun a => ?_⟩
  rw [Finset.sum_eq_single (fun _ => (0,0))]
  · simp [ones,RingNet.wire]
  · intro s _ ne
    have diff : ∃ p, s p ≠ (0,0) := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨p,hp⟩ := diff
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp),mul_zero]
  · simp

def NoFilters (Z : Grid Bits n → ℚ) : Prop :=
  ∀ (W : Type) [Fintype W], Fintype.card W * n ≤ 2^(n/2) →
    ∀ (g : W → Gate Bits n), (∀ w p x, g w p x = 0 ∨ g w p x = 1) →
    ∀ c : W → ℚ, ¬ ∀ a : Words Bits n,
      (∑ w, c w * (weight (g w) a : ℚ) * Z (fun p i => a i p)) = 1

theorem read_image (M : Fin n → SiteMatrices Bits Source n)
    (α : Fin n → ℚ) (a : Words Bits n) :
    approximate tri α (fun j => ringMask (M j)) (fun p i => a i p) =
    ∑ j, α j * (contract y (M j) a : ℚ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← ring_contract (M i) a]
  simp only [contract,Int.cast_sum,Int.cast_mul,Int.cast_prod,tpow_apply]

theorem no_filters {M : Fin n → SiteMatrices Bits Source n}
    (hard : Resistant M (2^(n/2)))
    (bin : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) (α : Fin n → ℚ) :
    NoFilters (approximate tri α (fun j => ringMask (M j))) := by
  intro W inst cnt g hg c e
  have card : Fintype.card (W × Fin n) ≤ 2^(n/2) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using cnt
  apply hard _ card Prod.snd (fun z => g z.1) (fun z => hg z.1)
  refine ⟨fun z => trim_binary (hg z.1) (bin z.2),?_⟩
  apply (integral_span_iff _ _).mpr
  refine ⟨fun z => c z.1 * α z.2,fun a => ?_⟩
  have val : tpow ones n a = 1 := by simp [ones]
  rw [val,Int.cast_one,← e a,Fintype.sum_prod_type,read_image]
  simp only [Finset.mul_sum,contract_trim,Int.cast_mul]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring

end
end Eto.Hidden
