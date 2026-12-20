import Remainders

/-! Two equivalent congruence characterizations of the Dyadic order. -/
namespace Eto.Lift
open Finset Filter PermTest Trains Near OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section

variable {P : Type} {I J : P → Type} {C : Type} {q r m k : ℕ} {R : ℤ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def UniformMod (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J q) (m : ℕ),
      Fintype.card W ≤ 2^(q/r) ∧
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      ∀ R : ℤ, 0 < R → R ≤ 2^(L*q) →
        TwoMod (fun i => contract u (M i)) (tpow t q) m R

omit [∀ p,Fintype (I p)] in
theorem uniform_of_points (h : TwoPoints t u) : UniformMod t u := by
  intro r L hr
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [h L _ he,eventually_ge_atTop r] with q hq le
  obtain ⟨W,fW,M,cnt,bit,sp⟩ := hq
  obtain ⟨m,all⟩ := two_mod sp
  exact ⟨W,fW,M,m,bit_limit hr le cnt,bit,all⟩

theorem inner_residue {X : Type} [Fintype C] {A : C → X → ℤ} {v : X → ℤ}
    {d : C → ℤ} {x : X} (h : |v x| ≤ 2^k) (hv : R ∣ v x - ∑ i, d i*A i x) :
    Residue k R (v x) (∑ i, (d i : ℝ) * (A i x : ℝ)) := by
  obtain ⟨z,eq⟩ := hv
  exact ⟨h,z,by exact_mod_cast eq⟩

set_option maxHeartbeats 600000 in
theorem residue_via [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (height : ∀ x, ∑ i, |contract u (M i) x| ≤ 2^k) (pr : 0 < R)
    (sp : TwoMod (fun i => contract u (M i)) (tpow t q) m R) :
    Via t u q r (Residue k R) := by
  let A := fun i => contract u (M i)
  obtain ⟨v,z,b,⟨hv,d,ev⟩,⟨hz,e,ez⟩,eq⟩ := sp
  let V : Option (Option C) → Words I q → ℤ := fun j => j.elim v (fun i => i.elim z A)
  let a : Option (Option C) → ℝ := fun j =>
    j.elim 1 (fun i => i.elim (2^m) (fun w => b w))
  let F : Option (Option C) → C → ℝ := fun j =>
    j.elim (fun w => d w) (fun i =>
      i.elim (fun w => e w) (fun w w' => if w = w' then 1 else 0))
  refine ⟨Block I q,inferInstance,C,Option (Option C),inferInstance,inferInstance,
    fun i => fromInt (M i),fun j x => V j ((pack I q).symm x),F,
    fun j => (R:ℝ)⁻¹ * a j,idMap _,hc,?_,?_⟩
  · intro j x
    simp only [fromInt_apply]
    rcases j with _ | (_ | w)
    · exact inner_residue (A := A) (v := v) (d := d)
        ((hv _).trans (height _)) (ev _)
    · exact inner_residue (A := A) (v := z) (d := e)
        ((hz _).trans (height _)) (ez _)
    · refine ⟨(single_le_sum (f := fun i => |contract u (M i) ((pack I q).symm x)|)
        (fun _ _ => abs_nonneg _) (mem_univ w)).trans (height _),0,?_⟩
      simp [F,V,A,ite_mul]
  · funext x
    rw [pull_id]
    simp only [mul_assoc,← mul_sum]
    have rp : (R:ℝ) ≠ 0 := by exact_mod_cast pr.ne'
    apply mul_left_cancel₀ rp
    rw [mul_inv_cancel_left₀ rp]
    simp only [power,Fintype.sum_option,V,a,Option.elim_some,Option.elim_none,A,one_mul]
    have ee := congrArg (fun z : ℤ => (z:ℝ)) (eq ((pack I q).symm x))
    simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_sum,Int.cast_ofNat] at ee
    rw [ee]
    ring

theorem congruent_of_uniform (h : UniformMod t u) : Congruent t u := by
  intro r L hr
  let k := 1 + rate u
  filter_upwards [h r (L*(1+k)) hr] with q hq
  obtain ⟨W,fW,M,m,hc,bit,all⟩ := hq
  have pr : 0 < (2:ℤ)^(L*(q+k*q)) := by positivity
  refine ⟨k*q,_,le_rfl,residue_via M hc ?_ pr (all _ pr (by rw [show L*(q+k*q) = L*(1+k)*q by ring]))⟩
  intro x
  have bound (i) : |contract u (M i) x| ≤ (2:ℤ)^(rate u*q) := by
    rw [pow_mul]
    exact (ShortMasks.contract_bound u (M i) (bit i) x).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
  apply (sum_le_sum fun i _ => bound i).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k
  rw [add_mul,one_mul,pow_add]
  have le := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self q r))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem dyadic_iff_congruent :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Congruent t u :=
  ⟨fun h => congruent_of_uniform (uniform_of_points (Near.dyadic_iff_points.mp h)),
   fun h => dyadic_iff_boundedBand.mpr (bounded_of_congruent h)⟩

theorem dyadic_iff_uniform :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ UniformMod t u :=
  ⟨fun h => uniform_of_points (Near.dyadic_iff_points.mp h),
    fun h => dyadic_iff_congruent.mpr (congruent_of_uniform h)⟩

theorem congruence_gap_iff :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Congruent t u → OnSpan t u) := by
  rw [dyadic_iff_congruent,exact_iff_span]

end
end Eto.Lift
