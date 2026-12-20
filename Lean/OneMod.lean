import ModBatch
import OneLift

/-! An exact one-block congruence criterion with no upper bound on the modulus. -/
namespace Eto.Lift
open Finset Filter PermTest Trains Near OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C : Type} {q r m k : ℕ} {R : ℤ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def SingleMod (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s L : ℕ, 0 < s → ∃ (q a e k z : ℕ) (R : ℤ),
    0 < q ∧ 0 < z ∧ s*(a+1) ≤ q ∧ s*e ≤ z*q ∧ 2^((L+2)*(q+k)*z) ≤ R ∧
    FiniteCongruence t u q a e k R

omit [∀ p,Fintype (I p)] in
theorem congruent_of_single (ht : ∃ i, t i ≠ 0) (h : SingleMod t u) : Congruent t u := by
  intro r L hr
  obtain ⟨q,a,e,k,z,R,hq,hz,hc,he,tight,lift⟩ := h (8*r) L (by positivity)
  let D := Fintype.card (Entry J)
  filter_upwards [eventually_ge_atTop (q+2*r*D*q)] with n hn
  obtain ⟨m,b,eq,short⟩ := rounding hq n
  have nm : n ≤ m*q := by omega
  have gt : k < (L+2)*(q+k)*z :=
    lt_of_lt_of_le (by omega : k < q+k)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hz))
  have hr' : 2^k < R := (pow_lt_pow_right₀ (by norm_num) gt).trans_le tight
  have use := batch_congruence hr' m (m/z) lift ht
  have bd := batch_price hc he m
  rw [← eq] at use bd
  refine ⟨k*m,_,?_,shorten (b := b) ht use ?_⟩
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) tight _)
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have budget' := batch_precision hq hz nm (le_refl ((L+2)*(q+k)*z))
    omega
  · apply (Nat.mul_le_mul_left _ (pad_size J b)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (final_price hr bd short hn)

set_option maxHeartbeats 600000 in
theorem residue_finite [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^r)
    (height : ∀ x, ∑ i, |contract u (M i) x| ≤ 2^k) (pr : 0 < R)
    (sp : TwoMod (fun i => contract u (M i)) (tpow t q) m R) :
    FiniteCongruence t u q r (Fintype.card (Entry I)*q) k R := by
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
    fun j => (R:ℝ)⁻¹ * a j,idMap _,hc,pad_size I q,?_,?_⟩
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

theorem single_of_uniform (h : UniformMod t u) : SingleMod t u := by
  intro s L hs
  let z := s*(Fintype.card (Entry I)+1)
  let k := 1 + rate u
  have pos : 0 < 2*s := by positivity
  obtain ⟨q,hq,hq'⟩ := ((h (2*s) ((L+2)*(1+k)*z) pos).and (eventually_ge_atTop (2*s))).exists
  obtain ⟨W,fW,M,m,hc,bit,all⟩ := hq
  have bound : s*(q/(2*s)+1) ≤ q := by
    have h' := Nat.mul_div_le q (2*s)
    nlinarith
  have budget' : s*(Fintype.card (Entry I)*q) ≤ z*q := by
    unfold z
    nlinarith [Nat.zero_le (s*q)]
  have pr : 0 < (2:ℤ)^((L+2)*(q+k*q)*z) := by positivity
  refine ⟨q,q/(2*s),Fintype.card (Entry I)*q,k*q,z,_,pos.trans_le hq',
    by unfold z; positivity,bound,budget',le_rfl,residue_finite M hc ?_ pr (all _ pr ?_)⟩
  · intro x
    have bound (i) : |contract u (M i) x| ≤ (2:ℤ)^(rate u*q) := by
      rw [pow_mul]
      exact (ShortMasks.contract_bound u (M i) (bit i) x).trans
        (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
    apply (sum_le_sum fun i _ => bound i).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold k
    rw [add_mul,one_mul,pow_add]
    have le := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self q (2*s)))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  · rw [show (L+2)*(q+k*q)*z = (L+2)*(1+k)*z*q by ring]

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem dyadic_iff_single_mod :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ SingleMod t u := by
  constructor
  · exact fun h => single_of_uniform (dyadic_iff_uniform.mp h)
  intro h
  by_cases ht : ∃ i, t i ≠ 0
  · exact dyadic_iff_congruent.mpr (congruent_of_single ht h)
  push Not at ht
  apply dyadic_iff_nearby.mpr
  intro r L hr
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨0,fun _ => Unit,inferInstance,Empty,Empty,inferInstance,inferInstance,
    fun x => x.elim,fun x => x.elim,fun x => x.elim,fun x => x.elim,
    fun _ _ _ => 0,by simp,fun j => j.elim,?_⟩
  funext x
  simp [power,pull,ht,zero_pow hn.ne']

theorem exact_gap :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (SingleMod t u → OnSpan t u) := by
  rw [dyadic_iff_single_mod,exact_iff_span]

end
end Eto.Lift
