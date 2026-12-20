import Coded

/-!
# Signed tests yield a complex product basis

The analysis rows form a basis over the rationals. Take their dual
coordinates on the standard basis for reconstruction, then extend the
identities to the complex numbers. The support of the coefficients
is exactly the support of the integer tests.
-/

namespace Eto.Support
noncomputable section
open scoped Classical
open Module

private theorem local_inverse {D : Type} [Fintype D] (b : D → D → ℤ)
    (hb : LinearIndependent ℚ (fun i x => (b i x : ℚ))) :
    ∃ V : D → D → ℂ, LinearIndependent ℂ V ∧
      ∀ x y, ∑ i, (b i y : ℂ) * V i x = if y = x then 1 else 0 := by
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hb (Module.finrank_pi ℚ).symm
  have hB (i x : D) : B i x = (b i x : ℚ) := by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  let V (i x : D) : ℂ := (B.repr (Pi.basisFun ℚ D x) i : ℚ)
  let F (i : D) : Module.Dual ℂ (D → ℂ) :=
    ∑ x, (b i x : ℂ) • (LinearMap.proj x : (D → ℂ) →ₗ[ℂ] ℂ)
  have dual (i j : D) : F i (V j) = if i = j then 1 else 0 := by
    have h := congrArg (B.coord j) ((Pi.basisFun ℚ D).sum_repr (B i))
    rw [map_sum,Basis.coord_apply,Basis.repr_self_apply] at h
    simp only [map_smul,smul_eq_mul,Pi.basisFun_repr,Basis.coord_apply,hB] at h
    have e := congrArg (Rat.cast (K := ℂ)) h
    simpa only [F,V,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,apply_ite Rat.cast,
      Rat.cast_one,Rat.cast_zero] using e
  refine ⟨V,LinearIndependent.of_pairwise_dual_eq_zero_one V F
    (fun i j h => by simp [dual,h]) (fun i => by simp [dual]),?_⟩
  intro x y
  have h := congrFun (B.sum_repr (Pi.basisFun ℚ D x)) y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hB] at h
  rw [Pi.basisFun_apply,Pi.single_apply] at h
  have e := congrArg (Rat.cast (K := ℂ)) h
  simpa only [V,Pi.basisFun_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
    apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero,mul_comm] using e

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I : P → Type} [∀ p, Fintype (I p)]

/-- An expansion in local complex bases with a weighted support bound. -/
def Expansion (t : (∀ p,I p) → ℤ) (θ : P → ℝ) (R : ℝ) : Prop :=
  ∃ (Y : (∀ p,I p) → ℂ) (V : ∀ p, I p → I p → ℂ),
    (∀ p, LinearIndependent ℂ (V p)) ∧
    (∀ x, (t x : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (x p)) ∧
    Upper θ (fun a => Y a ≠ 0) R

private theorem recover (u : (∀ p,I p) → ℤ) (b : ∀ p, I p → I p → ℤ)
    (V : ∀ p, I p → I p → ℂ)
    (inv : ∀ p x y, ∑ i, (b p i y : ℂ) * V p i x = if y = x then 1 else 0)
    (x : ∀ p,I p) :
    (u x : ℂ) = ∑ a : (∀ p,I p),
      ((∑ y : (∀ p,I p), (∏ p, b p (a p) (y p)) * u y : ℤ) : ℂ) *
        ∏ p, V p (a p) (x p) := by
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Finset.sum_mul]
  rw [Finset.sum_comm]
  have step (y : ∀ p,I p) :
      (∑ a : (∀ p,I p), (∏ p, (b p (a p) (y p) : ℂ)) * u y *
        ∏ p, V p (a p) (x p)) = if y = x then (u y : ℂ) else 0 := by
    simp_rw [mul_right_comm _ (u y : ℂ), ← Finset.prod_mul_distrib]
    rw [← Finset.sum_mul,← Fintype.prod_sum (fun p i => (b p i (y p) : ℂ) * V p i (x p))]
    simp only [inv,Finset.prod_ite_zero,Finset.mem_univ,forall_const,Finset.prod_const_one,
      ← funext_iff,ite_mul,one_mul,zero_mul]
  simp only [step,Fintype.sum_ite_eq']

theorem SignedBound.expansion {t : (∀ p,I p) → ℤ} {θ : P → ℝ} {n : ℕ} {R : ℝ}
    (h : SignedBound t θ n R) :
    Expansion (I := fun p => Fin n → I p) (entry t) θ R := by
  obtain ⟨b,_,li,hu⟩ := h
  choose V hi hv using fun p => local_inverse (b p) (li p)
  refine ⟨fun a => (tested t b a : ℂ),V,hi,recover (entry t) b V hv,?_⟩
  intro w hw hs live
  exact hu w hw hs (fun i h => fun z => live i h (by simp [z]))

end
end Eto.Support
