import Amort
import Bare

/- Ordinary rational restriction at rate one with subexponential diagonal
overhead. The identity below writes out the local matrices on copies of Y.
No height cutoff, topology or approximation enters this definition. -/
open NumberField Filter Real
noncomputable section
namespace Tensor.Arrays
open TensorClass Bridge Actual
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

def Ordinary (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℚ),
    (Fintype.card K : ℝ) ≤ exp (ε*n) ∧
    ∀ a : Words I n, (∏ i, x (a i)) =
      ∑ j, ∑ s : Words J n,
        (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)

variable [Nonempty P]

theorem ExactQ.singleton {X : (∀ p,I p) → Z} {Y : (∀ p,J p) → Z}
    (h : ExactQ X Y) : (tensor X,0) ≼ {(tensor Y,0)} :=
  Amort.amortize X Y h h.blocks

omit [∀ p,Fintype (I p)] in
/-- Absorb a scalar into one leg. -/
theorem exact_iff_ordinary (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) :
    ExactQ X Y ↔ Ordinary (ι ∘ X) (ι ∘ Y) := by
  classical
  constructor
  · intro h ε he
    filter_upwards [h ε he] with n hn
    obtain ⟨K,inst,M,b,cnt,eq⟩ := hn
    let p₀ := Classical.arbitrary P
    refine ⟨K,inst,fun j p u v => (if p = p₀ then b j else 1) * M j p u v,cnt,?_⟩
    intro a
    simp only [Function.comp_apply]
    rw [eq]
    simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      Finset.mul_sum,mul_assoc]
  · intro h ε he
    filter_upwards [h ε he] with n hn
    obtain ⟨K,inst,M,cnt,eq⟩ := hn
    exact ⟨K,inst,M,fun _ => 1,cnt,fun a => by simpa using eq a⟩

omit [∀ p,Fintype (I p)] in
private theorem rescale {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    (h : Ordinary x y) (c d : ℚ) (hd : d ≠ 0) : Ordinary (c • x) (d • y) := by
  classical
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨K,inst,M,cnt,eq⟩ := hn
  let p₀ := Classical.arbitrary P
  refine ⟨K,inst,fun j p u v => (if p = p₀ then c^n/d^n else 1) * M j p u v,cnt,?_⟩
  intro a
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rw [eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  field_simp

omit [∀ p,Fintype (I p)] in
theorem rescale_iff (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    {c d : ℚ} (hc : c ≠ 0) (hd : d ≠ 0) : Ordinary x y ↔ Ordinary (c • x) (d • y) :=
  ⟨fun h => rescale h c d hd,fun h => by
    simpa [inv_smul_smul₀ hc,inv_smul_smul₀ hd] using rescale h c⁻¹ d⁻¹ (inv_ne_zero hd)⟩

variable [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem singleton_iff_exact (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) :
    (tensor X,0) ≼ {(tensor Y,0)} ↔ ExactQ X Y :=
  ⟨exactQ_of_singleton X Y,ExactQ.singleton⟩

/-- A common integral model identifies both comparisons pointwise. -/
theorem two_orders (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    ∃ (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
    (BelowMod (obj x) (obj y) ↔ (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)}) ∧
    (Ordinary x y ↔ (tensor X,0) ≼ {(tensor Y,0)}) := by
  obtain ⟨a,X,ha,hX⟩ := Scaling.clear_weights x
  obtain ⟨b,Y,hb,hY⟩ := Scaling.clear_weights y
  have ex : ι ∘ X = ι a • x := funext hX
  have ey : ι ∘ Y = ι b • y := funext hY
  have hna : ι a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp ha
  have hnb : ι b ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hb
  refine ⟨X,Y,?_,?_⟩
  · rw [← seed_order,ex,ey]
    exact ⟨fun h => below_res h (obj_smul x _) (obj_unscale y hnb),
      fun h => below_res h (obj_unscale x hna) (obj_smul y _)⟩
  · rw [singleton_iff_exact,exact_iff_ordinary,ex,ey]
    exact rescale_iff x y hna hnb

theorem modular_of_ordinary {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    (h : Ordinary x y) : BelowMod (obj x) (obj y) := by
  obtain ⟨X,Y,modu,ord⟩ := two_orders x y
  exact modu.mpr ((ord.mp h).mono (Set.subset_insert _ _))

/-- A reduction, not an assertion of either side. The issue of deleting the
price-one option is exactly the issue of the two rational array orders agreeing. -/
theorem removal_iff_agreement :
    (∀ (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} → (tensor X,0) ≼ {(tensor Y,0)}) ↔
    (∀ (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ),
      BelowMod (obj x) (obj y) ↔ Ordinary x y) := by
  constructor
  · intro h x y
    obtain ⟨X,Y,modu,ord⟩ := two_orders x y
    exact ⟨fun r => ord.mpr (h X Y (modu.mp r)),modular_of_ordinary⟩
  · intro h X Y r
    apply ExactQ.singleton
    exact (exact_iff_ordinary X Y).mpr ((h _ _).mp ((seed_order X Y).mpr r))

end Tensor.Arrays
end
#print axioms Tensor.Arrays.singleton_iff_exact
#print axioms Tensor.Arrays.two_orders
#print axioms Tensor.Arrays.modular_of_ordinary
#print axioms Tensor.Arrays.removal_iff_agreement
