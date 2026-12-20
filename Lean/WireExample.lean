import Pointwise
import New.Seed.Main

/-!
An explicit application to ordinary four-site modular points.
The first two lemmas use Spectrum.lean alone. The final result invokes
the upstream existence theorem in New.Seed.Main.
-/
open NumberField Real Finset
namespace Tensor.Arrays
open TensorClass Partitions Scaling
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

def wireTuple (p q : P) (s : Bool) (r : P) : Bool :=
  if r = p ∨ r = q then s else false

/-- A rational array with a shared bit on p,q and a fixed bit elsewhere. -/
def wireArray (p q : P) (a : P → Bool) : ℚ :=
  ∑ s : Bool with wireTuple p q s = a, 1

def price (W : Family ℚ P) (p q : P) : ℝ :=
  logb 2 (W (fun _ => Bool) (wireArray p q))

omit [Nonempty P] in
theorem price_eq (F : Functional (𝓞 ℚ) P) (p q : P) :
    price (evaluate F) p q = F.dist p q := by
  have e : extend F (wire ℚ p q Bool) =
      extend F (tensor (I := fun _ => Bool) (wireArray p q)) := by
    unfold wire ghz
    rw [push_classOf_eq]
    apply presentation (extend_mono F) (wireTuple p q) (fun _ => rfl)
    intro r s t
    rw [push_apply]
    constructor
    · intro h
      by_cases h₁ : r = p ∨ r = q
      · simp only [wireTuple,h₁,ite_true]
        rcases h₁ with a|a
        · exact h 0 a.symm
        · exact h 1 a.symm
      · simp [wireTuple,h₁]
    · intro h i hi
      have good : r = p ∨ r = q := by
        fin_cases i <;> simp_all
      change s = t
      simpa only [wireTuple,good,ite_true] using h
  have w : TensorClass.map (algebraMap (𝓞 ℚ) ℚ) (wire (𝓞 ℚ) p q Bool) = wire ℚ p q Bool := by
    simp [wire]
  unfold price evaluate
  rw [← e,← w,extend_map]
  rfl

theorem transfer_square (seed : Tensor.HasNonTreeFunctional ℚ) :
    ∃ W : Family ℚ (Fin 4), Point W ∧
      max (price W 0 1 + price W 2 3) (price W 0 3 + price W 1 2) <
        price W 0 2 + price W 1 3 := by
  obtain ⟨F,h⟩ := seed
  let a := F.ghzRate (id : Fin 4 → Fin 4)
  have bound (p q : Fin 4) : F.dist p q ≤ a :=
    F.ghzRate_mono (by simp)
  have ha : 0 < a := by
    have h0 := (le_max_left _ _).trans_lt h
    linarith [bound 0 2, bound 1 3,F.dist_nonneg 0 1,F.dist_nonneg 2 3]
  let G := F.scale (inv_pos.mpr ha)
  have n : G.ghzRate (id : Fin 4 → Fin 4) = 1 := by
    unfold G a Functional.ghzRate
    rw [Functional.comap_scale,Functional.scale_apply,
      logb_rpow_eq_mul_logb_of_pos (Functional.apply_ghz_pos _ _)]
    exact inv_mul_cancel₀ ha.ne'
  refine ⟨evaluate G,evaluate_point G n,?_⟩
  simp only [price_eq,G,Functional.dist_scale,← mul_add,← mul_max_of_nonneg _ _ (inv_pos.mpr ha).le]
  exact mul_lt_mul_of_pos_left h (inv_pos.mpr ha)

theorem non_tree_modular_point :
    ∃ W : Family ℚ (Fin 4), Tensor.Paper.SpectralPoint W ∧
      max (price W 0 1 + price W 2 3) (price W 0 3 + price W 1 2) <
        price W 0 2 + price W 1 3 :=
  by
    simp only [Tensor.Paper.dyadic_iff,Tensor.Paper.modular_iff_point]
    exact transfer_square (PlaneNet.hasNonTreeFunctional ℚ)

end
end Tensor.Arrays
