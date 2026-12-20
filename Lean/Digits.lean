import Transport

/-! Expand a bounded nonnegative integral site matrix tuple in binary
planes. The plane chosen at a site is common to all entries there. -/

namespace Eto.PermTest
open Finset

private theorem planes (K : ℕ) (v : ℤ) (h : 0 ≤ v ∧ v < (2:ℤ)^K) :
    ∃ b : Fin K → ℤ, (∀ i, b i = 0 ∨ b i = 1) ∧
      v = ∑ i, (2:ℤ)^i.val * b i := by
  induction K generalizing v with
  | zero =>
    rw [pow_zero] at h
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, ?_⟩
    simp only [mul_zero,sum_const_zero]
    omega
  | succ K ih =>
    rw [pow_succ] at h
    obtain ⟨b,hb,eq⟩ := ih (v/2) (by omega)
    refine ⟨Fin.cases (v%2) b, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ j => simpa only [Fin.cases_succ] using hb j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
        Fin.cases_succ,pow_succ',mul_assoc,← mul_sum,← eq]
      omega

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]

theorem binary_expand {n K : ℕ} (u : (∀ p,J p) → ℤ) (M : SiteMatrices I J n)
    (hM : ∀ p i j, 0 ≤ M p i j ∧ M p i j < (2:ℤ)^K) :
    ∃ B : (P → Fin K) → SiteMatrices I J n,
      (∀ w p i j, B w p i j = 0 ∨ B w p i j = 1) ∧
      ∀ e : Words I n → ℤ, (∀ w, ∑ a, e a * contract u (B w) a = 0) →
        ∑ a, e a * contract u M a = 0 := by
  choose b hb eq using fun p i j => planes K (M p i j) (hM p i j)
  let B (w : P → Fin K) : SiteMatrices I J n := fun p i j => b p i j (w p)
  refine ⟨B,fun w p i j => hb p i j (w p),?_⟩
  let c (w : P → Fin K) : ℤ := ∏ p, (2:ℤ)^(w p).val
  have dec (a : Words I n) : contract u M a = ∑ w, c w * contract u (B w) a := by
    simp only [contract,eq,Fintype.prod_sum,prod_mul_distrib,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    exact mul_left_comm _ (c w) _
  intro e he
  simp_rw [dec,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun w _ => ?_
  simp_rw [mul_left_comm _ (c w),← mul_sum,he,mul_zero]

end Eto.PermTest

#print axioms Eto.PermTest.binary_expand
