import OneMod

/-! An integer Gram determinant detects a lift outside a rational span.
Every modulus at which that lift falls back into the span divides the
same nonzero integer. -/
namespace Eto.Lift
open Finset Matrix
open scoped Classical
noncomputable section
variable {X W B : Type} [Fintype X] [Fintype W] [Fintype B] {a d k R : ℕ}

def rat (v : X → ℤ) : X → ℚ := fun i => v i
def hull (A : W → X → ℤ) : Submodule ℚ (X → ℚ) :=
  Submodule.span ℚ (Set.range (rat ∘ A))

def joined (A : B → X → ℤ) (v : X → ℤ) : Matrix X (Option B) ℤ :=
  Matrix.of fun x j => j.elim (v x) (fun i => A i x)

def gram (A : B → X → ℤ) (v : X → ℤ) : ℤ :=
  ((joined A v)ᵀ * joined A v).det

theorem gram_map (A : B → X → ℤ) (v : X → ℤ) {K : Type} [CommRing K] (f : ℤ →+* K) :
    f (gram A v) = (((joined A v).map f)ᵀ * (joined A v).map f).det := by
  rw [gram,RingHom.map_det]
  change (((joined A v)ᵀ * joined A v).map f).det = _
  rw [Matrix.map_mul]
  rfl

theorem gram_iff {A : B → X → ℤ} (ind : LinearIndependent ℚ (rat ∘ A)) (v : X → ℤ) :
    gram A v ≠ 0 ↔ rat v ∉ hull A := by
  let G := (joined A v).map (Int.castRingHom ℚ)
  have key : gram A v ≠ 0 ↔ (Gᵀ * G).det ≠ 0 := by
    rw [← gram_map A v (Int.castRingHom ℚ)]
    simp
  rw [key,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Gᵀ * G).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
  change Function.Injective G.mulVec ↔ _
  rw [Matrix.mulVec_injective_iff, linearIndependent_option]
  change (LinearIndependent ℚ (rat ∘ A) ∧ rat v ∉ hull A) ↔ _
  exact and_iff_right ind

omit [Fintype X] in
theorem hull_of_sum (A : W → X → ℤ) (b : W → ℤ) :
    rat (fun x => ∑ i, b i*A i x) ∈ hull A := by
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun i => (b i:ℚ),?_⟩
  funext x
  simp [Finset.sum_apply,rat]

theorem gram_divisor {A : B → X → ℤ} (ind : LinearIndependent ℚ (rat ∘ A))
    {V : W → X → ℤ} (eq : hull A = hull V) {v : X → ℤ}
    (modulo : ∃ b : W → ℤ, ∀ x, (R:ℤ) ∣ v x - ∑ i, b i*V i x) :
    R ∣ (gram A v).natAbs := by
  obtain ⟨b,hb⟩ := modulo
  let w (x : X) := ∑ i, b i*V i x
  have inside : rat w ∈ hull A := eq.symm ▸ hull_of_sum V b
  have zero : gram A w = 0 := by_contra fun ne => (gram_iff ind w).mp ne inside
  let f := Int.castRingHom (ZMod R)
  have same : (joined A v).map f = (joined A w).map f := by
    ext x i
    cases i with
    | none =>
      change (v x : ZMod R) = (w x : ZMod R)
      apply sub_eq_zero.mp
      rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hb x)
    | some j => rfl
  suffices h : (R:ℤ) ∣ gram A v by simpa using Int.natAbs_dvd_natAbs.mpr h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f (gram A v) = 0
  rw [gram_map,same,← gram_map,zero,map_zero]

theorem det_bound [DecidableEq B] (M : Matrix B B ℤ) (ac : Fintype.card B ≤ 2^a)
    (h : ∀ i j, |M i j| ≤ 2^k) :
    |M.det| ≤ 2^((a+k)*2^a) := by
  rw [Matrix.det_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (σ : Equiv.Perm B) :
      |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ (2:ℤ)^(k*Fintype.card B) := by
    have le : |∏ i, M (σ i) i| ≤ (2:ℤ)^(k*Fintype.card B) := by
      rw [abs_prod]
      apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans
      rw [prod_const,card_univ,← pow_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using le
  apply (sum_le_sum (fun σ _ => each σ)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm]
  have nn : (Fintype.card B).factorial ≤ 2^(a*Fintype.card B) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ac _)
  apply (mul_le_mul_of_nonneg_right
    (by exact_mod_cast nn : ((Fintype.card B).factorial:ℤ) ≤ 2^(a*Fintype.card B))
    (by positivity : 0 ≤ (2:ℤ)^(k*Fintype.card B))).trans
  rw [← pow_add,← add_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ ac)

theorem gram_bound (A : B → X → ℤ) (v : X → ℤ) (ac : Fintype.card B + 1 ≤ 2^a)
    (dc : Fintype.card X ≤ 2^d) (ha : ∀ i x, |A i x| ≤ 2^k) (hv : ∀ x, |v x| ≤ 2^k) :
    (gram A v).natAbs ≤ 2^((a+(d+(k+k)))*2^a) := by
  have bound (x i) : |joined A v x i| ≤ 2^k := by
    cases i
    · exact hv x
    · exact ha _ x
  rw [← Int.ofNat_le,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
  unfold gram
  refine det_bound (a := a) (k := d+(k+k)) ((joined A v)ᵀ * joined A v) (by simpa using ac) ?_
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have term (x : X) :
      |(joined A v)ᵀ i x * joined A v x j| ≤ (2:ℤ)^(k+k) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul (bound x i) (bound x j) (abs_nonneg _) (by positivity)
  apply (sum_le_sum (fun x _ => term x)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,pow_add _ d]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast dc) (by positivity)

end
end Eto.Lift
