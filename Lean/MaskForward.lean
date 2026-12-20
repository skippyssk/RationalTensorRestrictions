import MaskBase
import ActualOrder

/-! # A single binary family for every short integer test

Use the native mask duality in the Cartesian representative. The
localization step adapts ActualFourier.mask_row to integer coefficients.
-/
namespace Eto
open Filter Real
open Tensor.Actual
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice hiding Words
noncomputable section

private def indicatorBit : ℤ →* ℤ where
  toFun x := if x = 0 then 0 else 1
  map_one' := by simp
  map_mul' := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy]

private theorem binaryBit (x : ℤ) : indicatorBit x = 0 ∨ indicatorBit x = 1 := by
  by_cases h : x = 0 <;> simp [indicatorBit,h]

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] {n : ℕ}

omit [Fintype P] [Nonempty P] [∀ p,Fintype (I p)] in
private theorem repeat_rel (p : P) (a : Words I n) :
    ((cart I).pow n).rel p (Tensor.Arrays.fillRow p (fun i => a i p)) a := by
  intro i q h
  subst q
  simp [Tensor.Arrays.fillRow]

private theorem binary_row (u : (∀ p,J p) → ℤ) (w : Words I n → ℚ)
    (h : Mask ((Raw.of (cart J) (fun j => (u j : ℚ))).power n)
        (Raw.of ((cart I).pow n) w)) :
    ∃ M : SiteMatrices I J n, (∀ p r s, M p r s = 0 ∨ M p r s = 1) ∧
      ∀ a, (contract u M a : ℚ) = w a := by
  obtain ⟨k,hk,hb,eq⟩ := h
  obtain ⟨f,hf,ef⟩ := hk.factor_all
  let M : SiteMatrices I J n := fun p r s =>
    indicatorBit (f p (Tensor.Arrays.fillRow p s,Tensor.Arrays.fillRow p r))
  refine ⟨M,fun _ _ _ => binaryBit _,?_⟩
  intro a
  have e (s : Words J n) :
      (∏ p, M p (fun i => a i p) (fun i => s i p)) = k (s,a) := by
    calc
      _ = indicatorBit (k (s,a)) := by
        rw [ef,map_prod]
        exact Finset.prod_congr rfl fun p _ =>
          congrArg indicatorBit (hf p _ _ ⟨repeat_rel p s,repeat_rel p a⟩)
      _ = _ := by rcases hb (s,a) with h|h <;> simp [h,indicatorBit]
  have hw : w a = ∑ᶠ s : Words J n, (∏ i, (u (s i) : ℚ)) * (k (s,a) : ℚ) := eq a
  rw [hw,finsum_eq_sum_of_fintype,contract,Int.cast_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [e,Int.cast_mul,Int.cast_prod]

theorem shortMasks_of_dyadic {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) : ShortMasks t u := by
  classical
  intro L ε he
  have below := (rational_order _ _).mpr
    (compareQ_iff_comparison.mpr (dyadic_iff_comparison.mp h))
  have tests := maskDual (x := Raw.of (cart I) (fun i => (t i : ℚ)))
    (y := Raw.of (cart J) (fun j => (u j : ℚ))) (span_of_order below)
    (show 0 < ((L+1 : ℕ) : ℝ) by positivity) he
  filter_upwards [tests] with n hn
  let v : Words I n → ℚ := fun a => ∏ i, (t (a i) : ℚ)
  obtain ⟨W,hW,hw,test⟩ := hn (Words I n) ((cart I).pow n) v
    ((Raw.of (cart I) (fun i => (t i : ℚ))).power_obj n)
  choose M bm em using fun j : W => binary_row u j.val (hw j.val j.property _ rfl)
  refine ⟨W,inferInstance,M,?_,bm,?_⟩
  · rw [Fintype.card_coe]
    refine hW.trans ?_
    rw [rpow_def_of_pos (by norm_num),exp_le_exp]
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_of_le_one_left (by positivity) h2
  intro e he' hz
  have hs (a : Words I n) : ShortEntry (((L+1 : ℕ) : ℝ)*n) (e a : ℚ) := by
    apply ShortEntry.int
    rw [← Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast (he' a).trans (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
      (Nat.mul_le_mul_right n (Nat.le_succ L)))
  have kill (w) (hW' : w ∈ W) : ∑ a, (e a : ℚ) * w a = 0 := by
    let j : W := ⟨w,hW'⟩
    have hq : ∑ a, (e a : ℚ) * (contract u (M j) a : ℚ) = 0 := by exact_mod_cast hz j
    simpa only [em] using hq
  have target := test (fun a => (e a : ℚ)) hs kill
  simp only [v] at target
  simp only [tpow_apply]
  exact_mod_cast target

end
end Eto

#print axioms Eto.shortMasks_of_dyadic
