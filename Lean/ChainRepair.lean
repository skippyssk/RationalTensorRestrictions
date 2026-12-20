import ChainPower
import MixedCover

/-!
# Repair of the neighboring rows by first-site output filters

Keep the color-zero part of row zero and the successor-color part of
each original row. The k+1 resulting binary matrices are local output
restrictions of the k input matrices. No new input columns are used.
The reciprocal of the successor multiplicity is an outer coefficient.
-/

namespace Eto.Chain
open Eto.MixedCover OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

variable {n k : ℕ}

/-- Row zero supplies color zero. Row j supplies color j+1. -/
def sourceRow (hk : 0 < k) (i : Fin (k+1)) : Fin k :=
  Fin.cases ⟨0,hk⟩ (fun j => j) i

def coefficient (n : ℕ) (i : Fin (k+1)) : ℚ :=
  if i = 0 then 1 else ((2:ℚ)^n)⁻¹

def selectColor (f : (Fin n → Fin 2) → Fin (k+1)) (i : Fin (k+1)) : Gate Bits n :=
  fun p x => if p = 0 ∧ f x ≠ i then 0 else 1

def repaired (hk : 0 < k) (f : (Fin n → Fin 2) → Fin (k+1))
    (i : Fin (k+1)) : SiteMatrices Bits Bits n :=
  trim (selectColor f i) (gate f (sourceRow hk i))

theorem repair_binary (hk : 0 < k) (f : (Fin n → Fin 2) → Fin (k+1)) (i : Fin (k+1)) :
    ∀ p x y, repaired hk f i p x y = 0 ∨ repaired hk f i p x y = 1 := by
  apply trim_binary _ (gate_binary f _)
  intro p x
  unfold selectColor
  split <;> simp

private theorem normalized (n : ℕ) (hk : 0 < k) (i : Fin (k+1)) :
    coefficient n i * (row n (sourceRow hk i) i : ℚ) = 1 := by
  cases i using Fin.cases with
  | zero =>
    have cast : (⟨0,hk⟩ : Fin k).castSucc = 0 := rfl
    simp [coefficient,sourceRow,row,cast]
  | succ j =>
    have diff : j.succ ≠ j.castSucc := by
      intro he
      have h := congrArg Fin.val he
      simp at h
    simp [coefficient,sourceRow,row,diff]

theorem repair_indicator (hk : 0 < k) (f : (Fin n → Fin 2) → Fin (k+1))
    (i : Fin (k+1)) (a : Words Bits n) :
    coefficient n i * (contract ones (repaired hk f i) a : ℚ) =
      if (f fun t => a t 0) = i then 1 else 0 := by
  rw [repaired,contract_trim,gate_row]
  by_cases h : (f fun t => a t 0) = i
  · simp [weight,Fin.prod_univ_three,selectColor,h,normalized]
  · simp [weight,Fin.prod_univ_three,selectColor,h]

theorem repair_sum (hk : 0 < k) (f : (Fin n → Fin 2) → Fin (k+1)) (a : Words Bits n) :
    (∑ i, coefficient n i * (contract ones (repaired hk f i) a : ℚ)) = 1 := by
  simp [repair_indicator]

theorem repair (hk : 0 < k) (f : (Fin n → Fin 2) → Fin (k+1)) :
    Passes ones (repaired hk f) (tpow ones n) := by
  refine ⟨repair_binary hk f,(integral_span_iff _ _).mpr ⟨coefficient n,fun a => ?_⟩⟩
  rw [repair_sum]
  simp [ones]

/-- The original and repaired tests share the same coloring and masks.
Under the short-test budget the original rows pass, yet a longer test
separates them. Filtering those rows makes every integral test pass. -/
theorem failure_and_repair {l : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : (Fin n → Fin 2) → Fin (k+1)) (hf : Function.Surjective f)
    (small : 2^(3*n) * 2^l < 2^(n*k)) :
    (∀ e : Words Bits n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^l) →
      (∀ w, ∑ a, e a * contract ones (gate f w) a = 0) →
        ∑ a, e a * tpow ones n a = 0) ∧
    ¬ Passes ones (gate f) (tpow ones n) ∧ Passes ones (repaired hk f) (tpow ones n) := by
  let color (a : Words Bits n) := f (fun t => a t 0)
  have onto : Function.Surjective color := by
    intro i
    obtain ⟨v,hv⟩ := hf i
    exact ⟨fun t _ => v t,hv⟩
  have size : Fintype.card (Words Bits n) * 2^l < 2^(n*k) := by
    change Fintype.card (Fin n → Fin 3 → Fin 2) * 2^l < _
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,← pow_mul]
    exact small
  have one (a : Words Bits n) : tpow ones n a = 1 := by simp [ones]
  refine ⟨?_,?_,repair hk f⟩
  · intro e he hz
    simp only [one,mul_one]
    apply short n color size e he
    simpa only [gate_row,color] using hz
  · intro full
    obtain ⟨e,hz,ne⟩ := long n hn color onto
    have bad := full.2 e (by simpa only [gate_row,color] using hz)
    exact ne (by simpa only [one,mul_one] using bad)

end Eto.Chain

#print axioms Eto.Chain.repair_binary
#print axioms Eto.Chain.repair_indicator
#print axioms Eto.Chain.repair_sum
#print axioms Eto.Chain.repair

#print axioms Eto.Chain.failure_and_repair
