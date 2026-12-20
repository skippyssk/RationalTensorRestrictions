import TripleDefect
import SinglePower

/-! # Sparse sequences of small quotient dimension suffice

Combine independent signed and partial witnesses only at the favorable
lengths. The resulting exact blocks can then be repeated. Any separating
pair must therefore have exponentially many missing directions at *every*
large length for all sufficiently inexpensive partial maps.
-/

namespace Eto.Rebuild.Triple
open Filter

variable {I J : Fin 3 → Type} [∀ p, Fintype (J p)]
    {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}

def OftenSmall (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (A : W → At I J n 0) (B : W → At I J n 1),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (missing x y n A B : ℝ) ≤ Real.exp (ε*n)

variable [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

/-- The powers furnishing good partial maps can be arbitrarily far apart. -/
theorem exact_of_often (h : Dyadic x y) (low : OftenSmall x y) :
    ExactRestriction x y := by
  obtain ⟨a,b,t,u,ha,hb,hx,hy,_⟩ := all_fields h
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have short : ShortMasks t u := (two_cleared_orders ha' hb' hx hy).1.mp h
  apply exact_iff_single.mpr
  intro ε he
  have hp : 0 < ε/2/2 := by positivity
  let d := Fintype.card (I 1)
  let r := rate u
  have others := (eventually_ge_atTop 1).and
    ((short 0 _ hp).and (power_budget he d r 1 0))
  obtain ⟨n,⟨W,inst,A,B,cnt,hd⟩,hn,⟨V,inst',M,cnt',bit,tests⟩,budget⟩ :=
    ((low _ hp).and_eventually others).exists
  simp only [zero_mul,pow_zero] at tests
  obtain ⟨T,inst'',N,size,eq⟩ := separate ha' hb' hx hy M bit tests A B
  refine ⟨n,hn,T,inst'',N,?_,eq⟩
  let k := missing x y n A B
  let m := max (Fintype.card W) (k * Fintype.card V)
  have hm : (m:ℝ) ≤ Real.exp (ε/2*n) := by
    unfold m
    rw [Nat.cast_max, Nat.cast_mul]
    refine max_le (cnt.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))) ?_
    apply (mul_le_mul hd cnt' (by positivity) (by positivity)).trans
    rw [← Real.exp_add, ← add_mul, add_halves]
  apply le_trans _ (budget m hm)
  apply Nat.cast_le.mpr
  rw [size,pow_zero,mul_one]
  calc
    _ = Fintype.card W + (k * Fintype.card V)*(d*n+r*n+2) := by
      unfold k d r
      ring
    _ ≤ m + m*(d*n+r*n+2) :=
      Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ = m*(1+(d*n+r*n+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [add_mul,add_mul,one_mul]; omega)

theorem exact_iff_often : ExactRestriction x y ↔ Dyadic x y ∧ OftenSmall x y :=
  ⟨fun h => ⟨h.dyadic, fun ε he => (defect_of_exact h ε he).frequently⟩,
    fun h => exact_of_often h.1 h.2⟩

theorem obstruction (h : Dyadic x y) (fail : ¬ ExactRestriction x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (W : Type) [Fintype W] (A : W → At I J n 0) (B : W → At I J n 1),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) →
      Real.exp (ε*n) < (missing x y n A B : ℝ) := by
  have ne : ¬ OftenSmall x y := fun low => fail (exact_of_often h low)
  unfold OftenSmall at ne
  obtain ⟨ε,ne'⟩ := not_forall.mp ne
  obtain ⟨he,hf⟩ := not_imp.mp ne'
  refine ⟨ε,he,?_⟩
  filter_upwards [not_frequently.mp hf] with n hn W inst A B hw
  exact lt_of_not_ge (fun hk => hn ⟨W,inst,A,B,hw,hk⟩)

end Eto.Rebuild.Triple

#print axioms Eto.Rebuild.Triple.exact_iff_often
#print axioms Eto.Rebuild.Triple.obstruction
