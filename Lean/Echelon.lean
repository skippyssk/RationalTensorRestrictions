import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Leading coordinates for product scalings

Order the grid by an injective sum of local integer weights. The number
of attainable leading coordinates bounds the rank, because restriction
to them is injective on the row span. At a sufficiently large positive
rational scale a leading coordinate detects any test largest there.
-/

namespace Eto.Rebuild
open Finset

section Weights
variable {P : Type} [DecidableEq P] {I : P → Type} [∀ p, Fintype (I p)]

private theorem separate_on (I : P → Type) [∀ p, Fintype (I p)] (s : Finset P) :
    ∃ w : ∀ p, I p → ℕ, ∀ a b : (∀ p, I p),
      (∑ p ∈ s, w p (a p)) = (∑ p ∈ s, w p (b p)) → ∀ p ∈ s, a p = b p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w,hw⟩ := ih
    let B := Fintype.card (I i) + 1
    let code (p : P) (x : I p) := (Fintype.equivFin (I p) x).val
    let w' (p : P) (x : I p) := if p = i then code p x else B * w p x
    have eq (a : ∀ p, I p) :
        ∑ p ∈ insert i s, w' p (a p) = code i (a i) + B * ∑ p ∈ s, w p (a p) := by
      rw [Finset.sum_insert hi, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by simp [w']) (Finset.sum_congr rfl ?_)
      intro p hp
      have ne : p ≠ i := fun h => hi (h ▸ hp)
      simp [w',ne]
    refine ⟨w',fun a b h p hp => ?_⟩
    rw [eq a, eq b] at h
    have small (x : I i) : code i x < B :=
      (Fintype.equivFin (I i) x).isLt.trans (Nat.lt_succ_self _)
    have hc : code i (a i) = code i (b i) := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small _)]
        using congrArg (fun z => z % B) h
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact (Fintype.equivFin _).injective (Fin.ext hc)
    · rw [hc] at h
      exact hw a b (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h)) p hps

theorem product_weights [Fintype P] (I : P → Type) [∀ p, Fintype (I p)] :
    ∃ w : ∀ p, I p → ℕ, Function.Injective (fun a : (∀ p, I p) => ∑ p, w p (a p)) := by
  obtain ⟨w,hw⟩ := separate_on I univ
  exact ⟨w, fun a b h => funext fun p => hw a b h p (mem_univ _)⟩
end Weights

variable {A W : Type} [Fintype A]

def Leads (U : Submodule ℚ (A → ℚ)) (w : A → ℕ) (a : A) :=
  ∃ v ∈ U, v a = 1 ∧ ∀ b, v b ≠ 0 → b ≠ a → w b < w a

private theorem lead_nonzero (U : Submodule ℚ (A → ℚ)) (w : A → ℕ)
    (hw : Function.Injective w) (v : A → ℚ) (hv : v ∈ U) (ne : v ≠ 0) :
    ∃ a, Leads U w a ∧ v a ≠ 0 := by
  classical
  let s := univ.filter (fun a => v a ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,maximal⟩ := exists_max_image s w hs
  have nn := (mem_filter.mp ha).2
  refine ⟨a,⟨(v a)⁻¹ • v, U.smul_mem _ hv, inv_mul_cancel₀ nn, ?_⟩,nn⟩
  intro b hb hba
  have hb' : v b ≠ 0 := (mul_ne_zero_iff.mp (show (v a)⁻¹ * v b ≠ 0 from hb)).2
  exact lt_of_le_of_ne (maximal b (mem_filter.mpr ⟨mem_univ _, hb'⟩)) (hw.ne hba)

theorem lead_count [Fintype W] (R : W → A → ℚ) (w : A → ℕ) (hw : Function.Injective w) :
    ∃ S : Finset A, (Matrix.of R).rank ≤ S.card ∧
      ∀ a ∈ S, Leads (Submodule.span ℚ (Set.range R)) w a := by
  classical
  let U := Submodule.span ℚ (Set.range R)
  let S := univ.filter (Leads U w)
  refine ⟨S, ?_, fun _ h => (mem_filter.mp h).2⟩
  let eval : U →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun v a => v.val a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective eval := by
    intro u v h
    apply Subtype.ext
    by_contra ne
    obtain ⟨a,ha,nn⟩ := lead_nonzero U w hw (u.val - v.val)
      (U.sub_mem u.property v.property) (sub_ne_zero.mpr ne)
    have e : u.val a = v.val a :=
      congrFun h (⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩ : S)
    exact nn (sub_eq_zero.mpr e)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at bound
  rw [Matrix.rank_eq_finrank_span_row]
  exact bound

theorem leading_detect [DecidableEq A] (x y : A → ℚ) (w : A → ℕ) (a : A) (z : ℚ)
    (large : 1 + ∑ b, |y b| ≤ z) (maximal : ∀ b, |x b| ≤ |x a|) (nz : x a ≠ 0)
    (unit : y a = 1) (low : ∀ b, y b ≠ 0 → b ≠ a → w b < w a) :
    ∑ b, x b * (z^(w b) * y b) ≠ 0 := by
  let f := fun b => x b * (z^(w b) * y b)
  have z1 : 1 ≤ z := (le_add_of_nonneg_right (by positivity)).trans large
  have zp : 0 < z := zero_lt_one.trans_le z1
  have fa : |f a| = |x a| * z^(w a) := by
    simp only [f,unit,mul_one,abs_mul,abs_of_pos (pow_pos zp _)]
  have fp : 0 < |f a| := by rw [fa]; exact mul_pos (abs_pos.mpr nz) (pow_pos zp _)
  have piece (b : A) (hb : b ∈ univ.erase a) : z * |f b| ≤ |f a| * |y b| := by
    by_cases hy : y b = 0
    · simp [f,hy]
    rw [fa]
    have le := pow_le_pow_right₀ z1 (low b hy (mem_erase.mp hb).1)
    calc
      _ = |x b| * z^(w b + 1) * |y b| := by
        simp only [f, abs_mul, abs_of_pos (pow_pos zp _), pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (maximal b) le (by positivity) (abs_nonneg _)) (abs_nonneg _)
  intro h
  have eq : ∑ b ∈ univ.erase a, f b = - f a :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (mem_univ a)).trans h)
  have impossible : z * |f a| ≤ (∑ b, |y b|) * |f a| := by
    calc
      _ = z * |∑ b ∈ univ.erase a, f b| := by rw [eq,abs_neg]
      _ ≤ z * ∑ b ∈ univ.erase a, |f b| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zp.le
      _ ≤ ∑ b ∈ univ.erase a, |f a| * |y b| := by rw [Finset.mul_sum]; exact sum_le_sum piece
      _ ≤ ∑ b, |f a| * |y b| := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => by positivity
      _ = _ := by rw [← Finset.mul_sum, mul_comm]
  exact (show ∑ b, |y b| < z from (lt_one_add _).trans_le large).not_ge
    ((mul_le_mul_iff_left₀ fp).mp impossible)

end Eto.Rebuild

#print axioms Eto.Rebuild.product_weights
#print axioms Eto.Rebuild.lead_count
#print axioms Eto.Rebuild.leading_detect
