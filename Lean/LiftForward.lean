import LiftTest

/-! Forward implications from the two original comparisons. -/
namespace Eto.Lift
open PermTest Trains Finset Filter Near OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C : Type} {q r k l : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

open Real in
theorem bit_limit {q rate m : ℕ} (hr : 0 < rate) (hq : rate ≤ q)
    (size : (m : ℝ) ≤ exp (log 2 / (2*rate) * q)) : m ≤ 2^(q/rate) := by
  have h : q ≤ 2*rate*(q/rate) := by
    have e := Nat.mod_add_div q rate
    have f := Nat.mod_lt q hr
    have g : rate ≤ rate*(q/rate) :=
      Nat.le_mul_of_pos_right rate ((Nat.le_div_iff_mul_le hr).mpr (by simpa using hq))
    rw [mul_assoc]
    omega
  have h' : (m : ℝ) ≤ 2^(q/rate) := by
    refine size.trans ?_
    conv_rhs => rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have le : (q : ℝ) ≤ 2*rate*((q/rate : ℕ) : ℝ) := by exact_mod_cast h
    have nonneg := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    exact (mul_le_mul_of_nonneg_left le nonneg).trans_eq (by ring)
  exact_mod_cast h'

theorem integral_via [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (height : ∀ x, ∑ i, |contract u (M i) x| ≤ 2^k)
    (sp : Near.Split (fun i => contract u (M i)) (tpow t q) l) :
    Via t u q r (Precise k l) := by
  let A := fun i => contract u (M i)
  obtain ⟨v,z,m,b,hv,hz,eq⟩ := sp
  have bv (x) := (hv.bound x).trans (height x)
  have bz (x) := (hz.bound x).trans (height x)
  obtain ⟨f,_,ev⟩ := hv
  obtain ⟨g,_,ez⟩ := hz
  let V : Option (Option C) → Words I q → ℤ := fun j => j.elim v (fun i => i.elim z A)
  let a : Option (Option C) → ℝ := fun j =>
    j.elim 1 (fun i => i.elim (2^m) (fun w => b w))
  let F : Option (Option C) → C → ℝ := fun j =>
    j.elim f (fun i => i.elim g (fun w w' => if w = w' then 1 else 0))
  refine ⟨Block I q,inferInstance,C,Option (Option C),inferInstance,inferInstance,
    fun i => fromInt (M i),fun j x => V j ((pack I q).symm x),F,a,idMap _,hc,?_,?_⟩
  · intro j x
    simp only [fromInt_apply]
    rcases j with _ | (_ | w)
    · exact ⟨bv _,ev _⟩
    · exact ⟨bz _,ez _⟩
    · refine ⟨(single_le_sum (f := fun i => |contract u (M i) ((pack I q).symm x)|)
        (fun _ _ => abs_nonneg _) (mem_univ w)).trans (height _),?_⟩
      simp [F,V,A,ite_mul]
  · funext x
    rw [pull_id]
    simp only [power,eq,Fintype.sum_option,V,a,Option.elim_some,Option.elim_none,A,
      Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,one_mul]
    ring

theorem nearby_of_points (h : TwoPoints t u) : Nearby t u := by
  intro r L hr
  let k := 1 + rate u
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [h (L*(1+k)) _ he,eventually_ge_atTop r] with q hq hq'
  obtain ⟨W,fW,M,cnt,bit,sp⟩ := hq
  have hc := bit_limit hr hq' cnt
  refine ⟨k*q,integral_via M hc ?_ ?_⟩
  · intro x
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
  · rwa [show L*(q+k*q) = L*(1+k)*q by ring]

theorem span_of_exact (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    OnSpan t u := by
  intro r hr
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [h _ he,eventually_ge_atTop r] with q hq hq'
  obtain ⟨W,fW,M,cnt,eq⟩ := hq
  refine ⟨Block I q,inferInstance,W,Unit,inferInstance,inferInstance,
    fun i p x y => (M i p x y : ℝ),
    fun _ x => tpow t q ((pack I q).symm x),fun _ _ => 1,fun _ => 1,
    idMap _,bit_limit hr hq' cnt,?_,?_⟩
  · intro j x
    simp only [Exact,pull,one_mul]
    have e := congrArg (fun z : ℚ => (z:ℝ)) (eq ((pack I q).symm x))
    push_cast at e
    rw [tpow_apply,Int.cast_prod,e]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (pack J q)]
    refine sum_congr rfl fun y _ => ?_
    unfold power
    rw [tpow_apply,Int.cast_prod,mul_comm]
    rfl
  · funext x
    simp [pull_id,power]

end
end Eto.Lift
