import NearOrder
import SinglePower

/-! # The cost of reconstructing the two integral points by fresh rational images -/

namespace Eto.Near
open Filter Finset PermTest
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor

variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p, Fintype (J p)] {n : ℕ}
  {t : Entry I → ℤ} {u : Entry J → ℤ}

noncomputable section

def applyQ (u : Entry J → ℤ) (A : KMatrix ℚ I J n) (a : Words I n) : ℚ :=
  ∑ s : Words J n, (∏ p, A p (fun i => a i p) (fun i => s i p)) *
      ∏ i, (u (s i) : ℚ)

/-- This finite cost counts arbitrary rational local images. No entries or lists
are inherited from the hypotheses. -/
def Cost (u : Entry J → ℤ) (v : Words I n → ℤ) (r : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (A : W → KMatrix ℚ I J n),
    (Fintype.card W : ℝ) ≤ r ∧ ∀ a, (v a : ℚ) = ∑ i, applyQ u (A i) a

variable {v w : Words I n → ℤ} {r s : ℝ}

theorem Cost.add (hv : Cost u v r) (hw : Cost u w s) :
    Cost u (fun a => v a + w a) (r+s) := by
  obtain ⟨V,fV,A,hc,eq⟩ := hv
  obtain ⟨W,fW,B,hd,ee⟩ := hw
  refine ⟨V ⊕ W,inferInstance,Sum.elim A B,?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    exact add_le_add hc hd
  · intro a
    simp only [Int.cast_add,eq,ee,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

variable [Nonempty P]

omit [Nonempty P] in
theorem applyQ_scale (p₀ : P) (k : ℚ) (A : KMatrix ℚ I J n) (a : Words I n) :
    applyQ u (fun p i j => (if p = p₀ then k else 1) * A p i j) a =
      k * applyQ u A a := by
  simp only [applyQ,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,mul_sum,mul_assoc]

theorem Cost.mul (hv : Cost u v r) (k : ℤ) : Cost u (fun a => k * v a) r := by
  obtain ⟨V,fV,A,hc,eq⟩ := hv
  refine ⟨V,fV,fun i p x y => (if p = Classical.arbitrary P then (k : ℚ) else 1) * A i p x y,hc,?_⟩
  intro a
  simp only [applyQ_scale, Int.cast_mul,eq,mul_sum]

theorem cost_binary {W : Type} [fW : Fintype W] (M : W → SiteMatrices I J n)
    (b : W → ℤ) (hc : (Fintype.card W : ℝ) ≤ r) :
    Cost u (fun a => ∑ i, b i * contract u (M i) a) r := by
  let p₀ := Classical.arbitrary P
  refine ⟨W,fW,fun i p x y => (if p = p₀ then (b i : ℚ) else 1) * (M i p x y : ℚ),hc,?_⟩
  intro a
  simp only [applyQ_scale, Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl
  intro i _
  simp only [contract,Int.cast_sum,Int.cast_mul,Int.cast_prod,applyQ]
  apply congrArg
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem reconstruct {W : Type} [Fintype W] (M : W → SiteMatrices I J n)
    (hc : (Fintype.card W : ℝ) ≤ r) {m : ℕ} {b : W → ℤ} (x : Words I n → ℤ)
    (h : ∀ a, x a = v a + 2^m * w a + ∑ i, b i * contract u (M i) a)
    (hv : Cost u v r) (hw : Cost u w r) :
    Cost u x (3*r) := by
  rw [funext h,show 3 * r = r + r + r by ring]
  exact (hv.add (hw.mul (2^m))).add (cost_binary M b hc)

omit [Nonempty P] in
theorem cost_iff :
    ExactRestriction (fun i => (t i : ℚ)) (fun i => (u i : ℚ)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Cost u (tpow t n) (Real.exp (ε*n)) := by
  simp only [ExactRestriction, Cost, applyQ, tpow_apply,Int.cast_prod]

private theorem triple {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 3 * Real.exp (δ*n) ≤ Real.exp (2*δ*n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 3 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have bound : 3 ≤ Real.exp (δ*n) := by
    rw [← Real.log_le_iff_le_exp (by norm_num), mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hn))
  rw [show 2*δ*(n:ℝ) = δ*n + δ*n by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

variable [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

def UnstableAt (I : P → Type) (u : Entry J → ℤ) (n a : ℕ) (r s : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n) (v : Words I n → ℤ),
    (Fintype.card W : ℝ) ≤ r ∧
    (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
    Close (fun i => contract u (M i)) v a ∧ ¬ Cost u v s

def Unstable (I : P → Type) (u : Entry J → ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, UnstableAt I u n (L*n) (Real.exp (ε*n)) (Real.exp (δ*n))

omit [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)] in
theorem instability (near : TwoPoints t u)
    (fail : ¬ ExactRestriction (fun i => (t i : ℚ)) (fun i => (u i : ℚ))) :
    Unstable I u := by
  rw [exact_iff_single] at fail
  push Not at fail
  obtain ⟨η,hη,all⟩ := fail
  let δ := η / 2
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,?_⟩
  intro L ε he
  filter_upwards [near L (min ε δ) (lt_min he pos),triple pos,eventually_gt_atTop 0]
    with n good size npos
  have bad : ¬ Cost u (tpow t n) (Real.exp (η*n)) := by
    intro witness
    apply all n npos
    simpa only [Cost,applyQ,tpow_apply,Int.cast_prod,ExactAt] using witness
  obtain ⟨W,fW,M,hc,bit,v,w,m,b,hv,hw,eq⟩ := good
  have le (r : ℝ) (hr : min ε δ ≤ r) :
      (Fintype.card W : ℝ) ≤ Real.exp (r*n) :=
    hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (by positivity)))
  by_cases low : Cost u v (Real.exp (δ*n))
  · refine ⟨W,fW,M,w,le _ (min_le_left _ _),bit,hw,fun low' => bad ?_⟩
    obtain ⟨U,fU,B,cnt,id⟩ := reconstruct M (le _ (min_le_right _ _)) _ eq low low'
    rw [show 2*δ = η by unfold δ; ring] at size
    exact ⟨U,fU,B,cnt.trans size,id⟩
  · exact ⟨W,fW,M,v,le _ (min_le_left _ _),bit,hv,low⟩

theorem exact_of_stability (h : ¬ Unstable I u)
    (hy : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) := by
  by_contra fail
  exact h (instability (dyadic_iff_points.mp hy) fail)

end
end Eto.Near
