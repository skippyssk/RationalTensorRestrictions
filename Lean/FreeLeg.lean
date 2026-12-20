import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Localization.Integer

/-!
A local map at a distinguished site may be rebuilt from scratch when all
other local maps have already been chosen.  The test acts only on the
remaining sites.  No nonemptiness is required of the local alphabets.
-/

noncomputable section

namespace Eto.FreeLeg

/-- Integer annihilators detect rational span, with no height bound. -/
theorem integral_test_iff {A B : Type} [Fintype A] [Fintype B] (v : A → ℚ) (R : B → A → ℚ) :
    (∀ e : A → ℤ, (∀ j, ∑ a, (e a : ℚ) * R j a = 0) → ∑ a, (e a : ℚ) * v a = 0) ↔
      ∃ c : B → ℚ, ∀ a, v a = ∑ j, c j * R j a := by
  classical
  constructor
  · intro h
    have hm : v ∈ Submodule.span ℚ (Set.range R) := by
      by_contra hn
      obtain ⟨f,nf,hf⟩ := Submodule.exists_le_ker_of_notMem hn
      let e := Pi.basisFun ℚ A
      obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
        (nonZeroDivisors ℤ) (fun i => f (e i))
      have hh (i : A) : ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * f (e i) := by
        obtain ⟨z,hz⟩ := hd i
        exact ⟨z, by simpa using hz⟩
      choose φ hφ using hh
      have ev (y : A → ℚ) : (∑ i, (φ i : ℚ) * y i) = (d.val : ℚ) * f y := by
        have hy : (∑ i, y i • e i) = y := by
          simpa only [e, Pi.basisFun_repr] using e.sum_repr y
        calc
          _ = (d.val : ℚ) * f (∑ i, y i • e i) := by
            simp only [map_sum, map_smul, smul_eq_mul, hφ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_comm (f (e i))]
          _ = _ := by rw [hy]
      have z (j : B) : ∑ i, (φ i : ℚ) * R j i = 0 := by
        have hz : f (R j) = 0 := hf (Submodule.subset_span (Set.mem_range_self j))
        rw [ev, hz, mul_zero]
      have dz : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
      exact (mul_ne_zero dz nf) ((ev v).symm.trans (h φ z))
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
    exact ⟨b, fun a => by
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using (congrFun hb a).symm⟩
  · rintro ⟨c,hc⟩ e he
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      simp_rw [mul_left_comm _ (c j), ← Finset.mul_sum, he, mul_zero]

variable {P W : Type} [Fintype P] [DecidableEq P] {I J : P → Type}

/-- Output labels on the complement of the distinguished site. -/
abbrev Rest (p : P) (I : P → Type) := ∀ i : {q // q ≠ p}, I i.val

def slice (p : P) (x : (∀ q, I q) → ℚ) (i : I p) (a : Rest p I) :=
  x ((Equiv.piSplitAt p I).symm (i, a))

omit [Fintype P] in
theorem slice_entry (p : P) (x : (∀ q, I q) → ℚ) (a : ∀ q, I q) :
    slice p x (a p) (fun q => a q.val) = x a :=
  congrArg x ((Equiv.piSplitAt p I).symm_apply_apply a)

variable [∀ q, Fintype (J q)]

/-- Contract the supply, fixing the input at p and skipping the p-map. -/
def partialRow (p : P) (y : (∀ q, J q) → ℚ) (M : W → ∀ q, I q → J q → ℚ)
    (w : W) (j : J p) (a : Rest p I) :=
  ∑ b : Rest p J, slice p y j b * ∏ q : {i // i ≠ p}, M w q.val (a q) (b q)

variable [Fintype W]

def Rebuild (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (M : W → ∀ q, I q → J q → ℚ) : Prop :=
  ∃ F : W → I p → J p → ℚ, ∀ a,
    x a = ∑ w, ∑ b : ∀ q, J q, y b * ∏ q, Function.update (M w) p (F w) q (a q) (b q)

/-- Splitting the input at p writes the contraction as a sum of weighted slices. -/
theorem action (p : P) (y : (∀ q, J q) → ℚ) (M : W → ∀ q, I q → J q → ℚ)
    (F : W → I p → J p → ℚ) (a : ∀ q, I q) :
    (∑ w, ∑ b : ∀ q, J q, y b * ∏ q, Function.update (M w) p (F w) q (a q) (b q)) =
    ∑ s : W × J p, F s.1 (a p) s.2 * partialRow p y M s.1 s.2 (fun q => a q.val) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [partialRow, Finset.mul_sum]
  let g : J p × Rest p J → ℚ := fun s =>
    F w (a p) s.1 * (slice p y s.1 s.2 * ∏ q : {i // i ≠ p}, M w q.val (a q.val) (s.2 q))
  refine Eq.trans ?_ (Fintype.sum_prod_type g)
  refine Fintype.sum_equiv (Equiv.piSplitAt p J) _ _ fun b => ?_
  change y b * _ = F w (a p) (b p) *
    (slice p y (b p) (fun q => b q.val) * ∏ q : {i // i ≠ p}, M w q.val (a q.val) (b q.val))
  rw [slice_entry, Fintype.prod_eq_mul_prod_subtype_ne _ p, Function.update_self, mul_left_comm]
  exact congrArg (F w (a p) (b p) * ·) (congrArg (y b * ·) (Finset.prod_congr rfl
    fun q _ => by rw [Function.update_of_ne q.property]))

theorem iff_span (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (M : W → ∀ q, I q → J q → ℚ) :
    Rebuild p x y M ↔ ∀ i, ∃ c : W × J p → ℚ, ∀ a,
      slice p x i a = ∑ s : W × J p, c s * partialRow p y M s.1 s.2 a := by
  constructor
  · rintro ⟨F,hF⟩ i
    refine ⟨fun s => F s.1 i s.2, fun a => ?_⟩
    obtain ⟨u,h⟩ := (Equiv.piSplitAt p I).surjective (i,a)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [slice_entry, hF, action]
  · intro h
    choose c hc using h
    refine ⟨fun w i j => c i (w,j), fun a => ?_⟩
    rw [action, ← slice_entry p x a]
    exact hc (a p) (fun q => a q.val)

variable [∀ q, Fintype (I q)]

def Tests (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (M : W → ∀ q, I q → J q → ℚ) : Prop :=
  ∀ e : Rest p I → ℤ,
    (∀ w j, ∑ a, (e a : ℚ) * partialRow p y M w j a = 0) →
      ∀ i, ∑ a, (e a : ℚ) * slice p x i a = 0

theorem iff_tests (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (M : W → ∀ q, I q → J q → ℚ) :
    Rebuild p x y M ↔ Tests p x y M := by
  rw [iff_span]
  let R : W × J p → Rest p I → ℚ := fun s => partialRow p y M s.1 s.2
  constructor
  · intro h e he i
    exact (integral_test_iff (slice p x i) R).mpr (h i) e (fun s => he s.1 s.2)
  · intro h i
    exact (integral_test_iff (slice p x i) R).mp (fun e he => h e (fun w j => he (w,j)) i)

end Eto.FreeLeg

#print axioms Eto.FreeLeg.integral_test_iff
#print axioms Eto.FreeLeg.iff_span
#print axioms Eto.FreeLeg.iff_tests
