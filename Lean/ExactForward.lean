import ExactDef

/- Algebraic separation over a number field, followed by extraction of
exact local maps from the original weighted relation with a singleton. -/
open Filter Real NumberField Finset
noncomputable section
namespace Tensor.Arrays
open TensorClass Bridge
section
variable {L : Type} [Field L] [NumberField L]
local notation "Z" => (𝓞 L)
local notation "ι" => (algebraMap Z L)

/-- A common list detects all integral forms exactly if and only if
the target lies in the fraction-field span. There is no height bound. -/
theorem exact_forms_iff {A K : Type} [Fintype A] [Fintype K] (S : A → Z)
    (R : K → A → Z) :
    (∀ φ : A → Z, (∀ j, φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0) ↔
    ∃ b : K → L, ∀ a, ι (S a) = ∑ j, b j * ι (R j a) := by
  classical
  let v (y : A → Z) := ι ∘ y
  have inj : Function.Injective ι := RingOfIntegers.coe_injective
  constructor
  · intro h
    have hm : v S ∈ Submodule.span L (Set.range (fun j => v (R j))) := by
      by_contra hn
      obtain ⟨f,nf,hf⟩ := Submodule.exists_le_ker_of_notMem hn
      let e := Pi.basisFun L A
      obtain ⟨d,φ,hd,hφ⟩ := Scaling.clear_weights (fun a => f (e a))
      have ev (y : A → Z) : ι (φ ⬝ᵥ y) = ι d * f (v y) := by
        have hy : (∑ i, v y i • e i) = v y := by
          simpa only [e,Pi.basisFun_repr] using e.sum_repr (v y)
        calc
          _ = ι d * f (∑ i, v y i • e i) := by
            simp only [dotProduct, map_sum, map_mul, map_smul, smul_eq_mul, hφ, mul_sum]
            apply sum_congr rfl
            intro i _
            simp only [v,Function.comp_apply]
            ring
          _ = _ := by rw [hy]
      have z (j : K) : φ ⬝ᵥ R j = 0 := by
        have hz : f (v (R j)) = 0 := hf (Submodule.subset_span (Set.mem_range_self j))
        exact inj (by rw [ev,hz,mul_zero,map_zero])
      exact (mul_ne_zero ((map_ne_zero_iff ι inj).mpr hd) nf)
        ((ev S).symm.trans (by rw [h φ z,map_zero]))
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hm
    exact ⟨b,fun a => by simpa only [v,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
      Function.comp_apply] using (congrFun hb a).symm⟩
  · rintro ⟨b,hb⟩ φ hz
    apply inj
    calc
      _ = ∑ j, b j * ι (φ ⬝ᵥ R j) := by
        simp only [dotProduct, map_sum, map_mul, hb, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      _ = _ := by simp [hz]
end

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
variable [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

/-- Singleton restriction entails an exact decomposition at every large power,
with subexponentially many rational local restrictions. -/
theorem exactQ_of_singleton (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z)
    (h : (tensor x, (0:ℝ)) ≼ {(tensor y,0)}) : ExactQ x y := by
  classical
  intro ε he
  obtain ⟨D,_,H⟩ := (Actual.seed_singleton_iff _ _).mp h (ε/2) (by positivity)
  have large : ∀ᶠ n : ℕ in atTop, D < ε/2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε/2)).eventually
      (eventually_gt_atTop _)
  filter_upwards [large] with n hn
  let V := Forward.canonical (layout I n) (fun s => ∏ i, x (s i))
  obtain ⟨K,inst,R,cnt,mem,det⟩ := H n id (Forward.proj P (Words I n)) V (by
    unfold tensor
    rw [TensorClass.push_id, ← classOf_pow]
    exact Forward.canonical_mem ..)
  obtain ⟨b,hb⟩ := (exact_forms_iff V R).mp det
  have maps (j : K) : MatrixMaps (layout J n) (fun s => ∏ i, y (s i)) (R j) 1 := by
    apply maps_of_image _ _ _ (by decide)
    have hh := mem j
    unfold tensor at hh
    rw [TensorClass.push_id, ← classOf_pow] at hh
    exact hh
  choose M bound vis eq using maps
  let m (j : K) (p : P) (r : Fin n → I p) (s : Fin n → J p) :=
    M j p (Forward.repr (layout I n) (fillRow p r) p) (fillRow p s)
  refine ⟨K,inst,fun j p r s => ι (m j p r s),b,
    cnt.trans (exp_le_exp.mpr (by linarith)),?_⟩
  intro a
  have ex (j : K) : (∑ s : Words J n,
      (∏ p, m j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)) =
      R j (Forward.repr (layout I n) a) := by
    rw [eq]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    unfold m
    rw [Forward.repr_eq (fill_eq p a)]
    exact vis _ _ _ _ _ (fill_eq p s)
  have h' := hb (Forward.repr (layout I n) a)
  simp only [V, exact_entry, ← ex, map_prod, map_sum, map_mul] at h'
  exact h'

end Tensor.Arrays
end
#print axioms Tensor.Arrays.exact_forms_iff
#print axioms Tensor.Arrays.exactQ_of_singleton
