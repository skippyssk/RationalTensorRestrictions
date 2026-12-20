import BlockDefinition
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# From per-term block partitions to global local matrices

Each tiling supplies one product matrix per site. The result does not use
any relation between different tilings, even within a single witness.
-/

open Filter
namespace Eto
noncomputable section

variable {P : Type} {I J : P → Type} {n : ℕ}
variable {K : Type} [Field K] {A : Catalogue K I J}

/-- Tensor the chosen block matrices together independently at each site. -/
def Tiling.globalMatrix (s : Tiling A n) : KMatrix K I J n :=
  fun p x y => ∏ j, A.op (s.pick j) p
    (fun a => x (s.split.symm ⟨j,a⟩)) (fun a => y (s.split.symm ⟨j,a⟩))

private def splitWords (s : Tiling A n) : Words J n ≃
    (∀ j, Words J (A.size (s.pick j))) :=
  (s.split.arrowCongr (Equiv.refl _)).trans
    ⟨fun f j a => f ⟨j,a⟩,fun g i => g i.1 i.2,fun _ => rfl,fun _ => rfl⟩

/-- The blockwise evaluation is exactly one global evaluation. -/
theorem Tiling.eval_global [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
    (s : Tiling A n) (u : (∀ p,J p) → ℤ) (x : Words I n) :
    evalK u s.globalMatrix x = s.eval u x := by
  classical
  unfold eval evalK
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (splitWords s) _ _ fun y => ?_
  rw [Finset.prod_mul_distrib, ← Int.cast_prod]
  congr 1
  · rw [← s.split.symm.prod_comp (fun i => u (y i)), Fintype.prod_sigma]
    rfl
  · unfold globalMatrix
    rw [Finset.prod_comm]
    rfl

/-- Every block contains at least one position. -/
theorem Tiling.card_le (s : Tiling A n) : Fintype.card s.B ≤ n := by
  let f (j : s.B) := s.split.symm ⟨j,⟨0,s.pos j⟩⟩
  have inj : Function.Injective f :=
    fun _ _ h => congrArg Sigma.fst (s.split.symm.injective h)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- The finite catalogue gives one height bound simultaneously for all
matrix entries and embeddings of the coefficient field. -/
theorem Catalogue.height [NumberField K] [Fintype P]
    [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] (C : Catalogue K I J) :
    ∃ D : ℕ, ∀ a p x y (σ : K →+* ℂ), ‖σ (C.op a p x y)‖ ≤ (2:ℝ)^D := by
  let Z := Σ a : C.E, Σ p : P, (Fin (C.size a) → I p) × (Fin (C.size a) → J p) × (K →+* ℂ)
  let g (z : Z) := ‖z.2.2.2.2 (C.op z.1 z.2.1 z.2.2.1 z.2.2.2.1)‖
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt (∑ z, g z) one_lt_two
  refine ⟨D,fun a p x y σ => ?_⟩
  exact (Finset.single_le_sum (f := g) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ ⟨a,p,x,y,σ⟩)).trans hD.le

theorem Tiling.global_bound (s : Tiling A n) {D : ℕ}
    (hD : ∀ a p x y (σ : K →+* ℂ), ‖σ (A.op a p x y)‖ ≤ (2:ℝ)^D)
    (p : P) (x : Fin n → I p) (y : Fin n → J p) :
    KBound (D*n) (s.globalMatrix p x y) := by
  refine ⟨IsIntegral.prod _ (fun _ _ => A.integral ..),fun σ => ?_⟩
  rw [globalMatrix,map_prod,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hD ..)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ s.card_le)

private theorem numerator [NumberField K] {k : K} {d h : ℕ}
    (hd : d ≤ h) (hk : ∀ σ : K →+* ℂ, ‖σ (k / 2^d)‖ ≤ (2:ℝ)^h)
    (σ : K →+* ℂ) : ‖σ k‖ ≤ (2:ℝ)^(h+h) := by
  rw [← div_mul_cancel₀ k (show (2:K)^d ≠ 0 from pow_ne_zero d two_ne_zero),map_mul,norm_mul,
    map_pow,map_ofNat,norm_pow,Complex.norm_ofNat,pow_add]
  exact mul_le_mul (hk σ) (pow_le_pow_right₀ one_le_two hd) (by positivity) (by positivity)

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- Test on the partition into singletons. The evaluation and number of
terms are unchanged. Only the exponential height constant is enlarged. -/
theorem ADL.globalTest [NumberField K]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : ADL K t u) : GlobalTest K t u := by
  intro c ε hc he
  obtain ⟨H,C,ev⟩ := h c ε 1 hc he (by decide)
  obtain ⟨D,hD⟩ := C.height
  refine ⟨H+H+D,?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨W,fin,s,d,k,count,_,hd,integral,hk,err⟩ := hn id (fun _ =>
    Finset.card_le_one.mpr (fun x hx y hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  refine ⟨W,fin,d,k,fun i => (s i).globalMatrix,count,?_,?_,?_,?_⟩
  · intro i
    exact (hd i).trans (Nat.mul_le_mul_right _ (by omega))
  · intro i
    refine ⟨integral i,fun σ => (numerator (hd i) (hk i) σ).trans ?_⟩
    apply pow_le_pow_right₀ one_le_two
    rw [add_mul,add_mul]
    omega
  · intro i p x y
    obtain ⟨a,b⟩ := (s i).global_bound hD p x y
    exact ⟨a,fun σ => (b σ).trans (pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul_right _ (by omega)))⟩
  · intro x
    simp only [Tiling.eval_global]
    exact err x

end
end Eto

#print axioms Eto.ADL.globalTest
#print axioms Eto.Tiling.eval_global
