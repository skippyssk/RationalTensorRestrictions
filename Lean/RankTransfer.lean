import Basis
import Cube

/-! A common family tested on signed rows detects rational dimension,
even when the signed relations do not span the full kernel. -/

namespace Eto.Rebuild

open Finset

theorem rankTransfer {D R C : Type} [Fintype D] [Fintype R] [Fintype C]
    (A : R → D → ℤ) (T : C → D → ℚ) {B L : ℕ}
    (bound : ∀ i j, |A i j| ≤ (B : ℤ))
    (bits : 2 * Fintype.card D * B + 1 ≤ 2 ^ L)
    (test : ∀ e : D → ℤ, (∀ j, |e j| ≤ 1) → (∀ i, ∑ j, e j * A i j = 0) →
      ∀ c, ∑ j, (e j : ℚ) * T c j = 0) :
    (Matrix.of T).rank ≤ L * (Matrix.of fun i j => (A i j : ℚ)).rank := by
  classical
  obtain ⟨S,fS,_,s,_,_,_,size,_,suff⟩ := choose_minor A
  obtain ⟨P,hP,rel⟩ := Cube.pivots (fun i => A (s i)) (fun i => bound (s i)) bits
  let M := Matrix.of T
  let U := Submodule.span ℚ (Set.range fun j : P => M.col j.val)
  have hcol : Submodule.span ℚ (Set.range M.col) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have inside (i : D) (hi : i ∈ P) : M.col i ∈ U :=
      Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    by_cases hj : j ∈ P
    · exact inside j hj
    obtain ⟨e,ej,eb,eo,ek⟩ := rel j hj
    have kill := test e eb (suff e (fun i => by simpa only [mul_comm] using ek i))
    have eq : M.col j = - ∑ i ∈ P, (e i : ℚ) • M.col i := by
      funext c
      rw [Pi.neg_apply,Finset.sum_apply]
      apply eq_neg_of_add_eq_zero_left
      have z := kill c
      rw [← Finset.sum_subset (Finset.subset_univ (insert j P))
        (fun i _ hi => by rw [eo i (fun a => hi (by simp [a]))
          (fun a => hi (mem_insert_of_mem a)),Int.cast_zero,zero_mul]),
        Finset.sum_insert hj,ej,Int.cast_one,one_mul] at z
      exact z
    rw [eq]
    exact U.neg_mem (U.sum_mem (fun i hi => U.smul_mem _ (inside i hi)))
  rw [Matrix.rank_eq_finrank_span_cols]
  apply (Submodule.finrank_mono hcol).trans
  refine (finrank_range_le_card (fun j : P => M.col j.val)).trans ?_
  rw [Fintype.card_coe,Nat.mul_comm L]
  exact hP.trans (Nat.mul_le_mul_right _ size)

theorem bits_usable {d h m : ℕ} (small : d ≤ 2^h) :
    2 * d * 2^m + 1 ≤ 2^(h+m+2) := by
  rw [pow_add,pow_add]
  have a := Nat.mul_le_mul_right (2^m) small
  have g : 0 < 2^h * 2^m := by positivity
  rw [Nat.mul_assoc 2]
  omega

end Eto.Rebuild

#print axioms Eto.Rebuild.rankTransfer
