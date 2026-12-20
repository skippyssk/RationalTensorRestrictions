import Transport

/-! Select at most four to the degree many symmetric integer packets.
Testing each ordering of the selected vectors suffices after summing
the test over permutations. -/

namespace Eto.PermTest

open Finset Rebuild
open scoped Classical
noncomputable section

variable {R X : Type} {d : ℕ}

def symmSum (f : (Fin d → X) → ℤ) (x : Fin d → X) : ℤ :=
  ∑ σ : Equiv.Perm (Fin d), f (x ∘ σ)

theorem symmSum_invariant (f : (Fin d → X) → ℤ) : Symmetric (symmSum f) := by
  intro x σ
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin d) => f (x ∘ τ))

theorem symmSum_bound (f : (Fin d → X) → ℤ) {l b : ℕ}
    (hf : ∀ x, |f x| ≤ 2^l) (sz : d ≤ 2^b) :
    ∀ x, |symmSum f x| ≤ 2^(l+b*d) := by
  have perm : Fintype.card (Equiv.Perm (Fin d)) ≤ Fintype.card (Fin d → Fin d) :=
    Fintype.card_le_of_injective (fun σ : Equiv.Perm (Fin d) => (σ : Fin d → Fin d))
      (fun _ _ e => Equiv.ext (congrFun e))
  rw [Fintype.card_fun, Fintype.card_fin] at perm
  have cap : Fintype.card (Equiv.Perm (Fin d)) ≤ 2^(b*d) := by
    rw [pow_mul]
    exact perm.trans (Nat.pow_le_pow_left sz d)
  intro x
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun (σ : Equiv.Perm (Fin d)) _ => hf (x ∘ σ))).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by positivity)

variable [Fintype X]

theorem packet_span (z : R → (Fin d → X) → ℤ) (hz : ∀ i, Symmetric (z i))
    (size : Fintype.card X ≤ d) :
    ∃ B : Finset R, B.card ≤ 4^d ∧ ∀ f : (Fin d → X) → ℤ,
      (∀ i ∈ B, ∑ x, f x * z i x = 0) → ∀ i, ∑ x, f x * z i x = 0 := by
  let Z (i : R) (x : Fin d → X) : ℚ := z i x
  have hz' (i : R) : Symmetric (Z i) := by
    intro x σ
    simp only [Z, hz i x σ]
  obtain ⟨B, fin, r, count, span⟩ := symmetric_basis_choose Z hz'
  refine ⟨univ.image r, card_image_le.trans ?_, ?_⟩
  · rw [card_univ]
    calc
      _ ≤ (Fintype.card X + d - 1).choose d := count
      _ ≤ 2^(Fintype.card X + d - 1) := Nat.choose_le_two_pow _ _
      _ ≤ 2^(2*d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^d := by rw [pow_mul]; rfl
  intro f kill i
  have h (b : B) : ∑ x, (f x : ℚ) * (Z ∘ r) b x = 0 := by
    simp only [Function.comp_apply, Z]
    exact_mod_cast kill (r b) (mem_image_of_mem r (mem_univ b))
  have hi := (FreeLeg.integral_test_iff (Z i) (Z ∘ r)).mpr (span i) f h
  simp only [Z] at hi
  exact_mod_cast hi

theorem symmSum_pair (f z : (Fin d → X) → ℤ) :
    ∑ x, symmSum f x * z x = ∑ x, f x * symmSum z x := by
  simp only [symmSum, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin d → X)))]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d))) _ _ fun σ => ?_
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl X)) _ _ fun x => ?_
  change f (x ∘ σ) * z x = f (x ∘ σ) * z ((x ∘ σ) ∘ σ.symm)
  simp [Function.comp_assoc]

theorem symmSum_cancel (f z : (Fin d → X) → ℤ) (hz : Symmetric z)
    (h : ∑ x, symmSum f x * z x = 0) : ∑ x, f x * z x = 0 := by
  rw [symmSum_pair] at h
  unfold Rebuild.Symmetric at hz
  simp only [symmSum, mul_sum, hz] at h
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast
    (Fintype.card_pos.ne' : Fintype.card (Equiv.Perm (Fin d)) ≠ 0))

theorem symmSum_nonzero (f z : (Fin d → X) → ℤ) (hz : Symmetric z)
    (nz : ∑ x, f x * z x ≠ 0) : ∑ x, symmSum f x * z x ≠ 0 :=
  fun h => nz (symmSum_cancel f z hz h)

theorem compressed_perms (z : R → (Fin d → X) → ℤ) (size : Fintype.card X ≤ d) :
    ∃ B : Finset R, B.card ≤ 4^d ∧ ∀ f : (Fin d → X) → ℤ,
      (∀ i ∈ B, ∀ σ : Equiv.Perm (Fin d), ∑ x, f x * z i (x ∘ σ) = 0) →
        ∀ i, ∑ x, symmSum f x * z i x = 0 := by
  obtain ⟨B, sz, transfer⟩ :=
    packet_span (fun i => symmSum (z i)) (fun i => symmSum_invariant (z i)) size
  refine ⟨B,sz,?_⟩
  intro f kill i
  rw [symmSum_pair]
  apply transfer f _ i
  intro j hj
  simp only [symmSum, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun σ _ => kill j hj σ)

end
end Eto.PermTest

#print axioms Eto.PermTest.symmSum_invariant
#print axioms Eto.PermTest.symmSum_bound
#print axioms Eto.PermTest.packet_span
#print axioms Eto.PermTest.symmSum_pair
#print axioms Eto.PermTest.symmSum_cancel
#print axioms Eto.PermTest.symmSum_nonzero
#print axioms Eto.PermTest.compressed_perms
