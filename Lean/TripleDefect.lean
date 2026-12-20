import TripleMaps
import PowerBudget

/-! # A quotient-dimension criterion for rational three-site comparison

At every large power choose arbitrary pairs of site maps. The number of
pairs and dimension of the missing slice space in the quotient must both
have arbitrarily small exponential cost. The signed-test family comes
separately from modular comparison.
-/
namespace Eto.Rebuild.Triple
open Filter

variable {I J : Fin 3 → Type} [∀ p, Fintype (J p)]
    {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}

def SubexpDefect (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (A : W → At I J n 0) (B : W → At I J n 1),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (missing x y n A B : ℝ) ≤ Real.exp (ε*n)

theorem defect_of_exact (h : ExactRestriction x y) : SubexpDefect x y := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨W,inst,M,cnt,hM⟩ := hn
  refine ⟨W,inst,fun w => M w 0,fun w => M w 1,cnt,?_⟩
  rw [forget x y M hM, Nat.cast_zero]
  exact (Real.exp_pos _).le

private theorem cost_bound {w v k d r n : ℕ} {ε : ℝ}
    (he : 0 < ε) (hn : 1 ≤ n)
    (budget : ∀ m : ℕ, (m:ℝ) ≤ Real.exp (ε/2*n) →
      ((m * (n+1)^0 * ((d+r+1)*n + 2) : ℕ) : ℝ) ≤ Real.exp (ε*n))
    (hw : (w:ℝ) ≤ Real.exp (ε/2/2*n)) (hv : (v:ℝ) ≤ Real.exp (ε/2/2*n))
    (hk : (k:ℝ) ≤ Real.exp (ε/2/2*n)) :
    ((w + k*((d*n+r*n+2)*v) : ℕ) : ℝ) ≤ Real.exp (ε*n) := by
  let m := max w (k*v)
  have hm : (m:ℝ) ≤ Real.exp (ε/2*n) := by
    rw [show m = max w (k*v) from rfl, Nat.cast_max]
    refine max_le (hw.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))) ?_
    rw [Nat.cast_mul]
    apply (mul_le_mul hk hv (by positivity) (by positivity)).trans
    rw [← Real.exp_add, ← add_mul, add_halves]
  apply le_trans _ (budget m hm)
  apply Nat.cast_le.mpr
  simp only [pow_zero, mul_one]
  calc
    _ = w + (k*v)*(d*n+r*n+2) := by ring
    _ ≤ m + m*(d*n+r*n+2) := Nat.add_le_add (le_max_left _ _)
      (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ = m*(1+(d*n+r*n+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [add_mul,add_mul,one_mul]; omega)

variable [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

/-- Independent subexponential defect suffices for exact comparison.
No coefficients of the partial maps are bounded. -/
theorem exact_of_defect (h : Dyadic x y) (low : SubexpDefect x y) :
    ExactRestriction x y := by
  obtain ⟨a,b,t,u,ha,hb,hx,hy,_⟩ := all_fields h
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have short : ShortMasks t u := (two_cleared_orders ha' hb' hx hy).1.mp h
  intro ε he
  have hp : 0 < ε/2/2 := by positivity
  filter_upwards [eventually_ge_atTop 1, low _ hp, short 0 _ hp,
    power_budget he (Fintype.card (I 1)) (rate u) 1 0] with n hn partials masks budget
  obtain ⟨W,inst,A,B,cnt,hd⟩ := partials
  obtain ⟨V,inst',M,cnt',bit,tests⟩ := masks
  simp only [zero_mul,pow_zero] at tests
  obtain ⟨T,inst'',N,size,eq⟩ := separate ha' hb' hx hy M bit tests A B
  refine ⟨T,inst'',N,?_,eq⟩
  rw [size]
  exact cost_bound he hn budget cnt cnt' hd

theorem exact_iff :
    ExactRestriction x y ↔ Dyadic x y ∧ SubexpDefect x y :=
  ⟨fun h => ⟨h.dyadic, defect_of_exact h⟩, fun h => exact_of_defect h.1 h.2⟩

end Eto.Rebuild.Triple

#print axioms Eto.Rebuild.Triple.defect_of_exact
#print axioms Eto.Rebuild.Triple.exact_of_defect
#print axioms Eto.Rebuild.Triple.exact_iff
