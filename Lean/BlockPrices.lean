import LiftBatch

/-! # One block for each requested rate and precision -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {s z r q a e k l n m L b : ℕ}

theorem batch_precision (hq : 0 < q) (hz : 0 < z) (large : n ≤ m*q)
    (tight : (L+2)*(q+k)*z ≤ l) :
    m + (k+1)*m + L*(n+k*m) < l*(m/z+1) := by
  have t : m < z*(m/z+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div m z
    have := Nat.mod_lt m hz
    omega
  calc
    _ ≤ m + (k+1)*m + L*(m*q+k*m) := by gcongr
    _ ≤ (L+2)*(q+k)*m := by nlinarith [Nat.le_mul_of_pos_left m hq,Nat.zero_le (k*m)]
    _ < (L+2)*(q+k)*(z*(m/z+1)) := Nat.mul_lt_mul_of_pos_left t (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ tight

theorem batch_price (hc : s*(a+1) ≤ q) (he : s*e ≤ z*q) (m : ℕ) :
    s*(m + a*m + e*(m/z)) ≤ 2*(m*q) := by
  have f : s*(e*(m/z)) ≤ m*q := by
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ he).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le m z)
  have g := Nat.mul_le_mul_right m hc
  nlinarith

theorem final_price {D : ℕ} (hr : 0 < r) (bound : 8*r*a ≤ 2*(n+b))
    (short : b ≤ q) (large : q + 2*r*D*q ≤ n) : a + D*b ≤ n/r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  have t : 2*r*D*b ≤ 2*r*D*q := Nat.mul_le_mul_left _ short
  have qn : q ≤ n := by omega
  nlinarith

variable {P : Type} {I J : P → Type} [Fintype P] [DecidableEq P]
  [∀ p,Fintype (J p)] {t : Entry I → ℤ} {u : Entry J → ℤ}

def SingleLift (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s L : ℕ, 0 < s → ∃ q a e k l z : ℕ,
    0 < q ∧ 0 < z ∧ s*(a+1) ≤ q ∧ s*e ≤ z*q ∧ (L+2)*(q+k)*z ≤ l ∧
    FiniteLift t u q a e k l

theorem rounding (hq : 0 < q) (n : ℕ) : ∃ m b : ℕ, n+b = m*q ∧ b ≤ q := by
  have h := Nat.mod_add_div n q
  have f := Nat.mod_lt n hq
  refine ⟨n/q+1,q-n%q,?_,by omega⟩
  rw [add_mul,mul_comm (n/q),one_mul]
  omega

theorem pad_size (J : P → Type) [∀ p,Fintype (J p)] (b : ℕ) :
    Fintype.card (Entry (Block J b)) ≤ 2^(Fintype.card (Entry J)*b) := by
  rw [← Fintype.card_congr (pack J b)]
  change Fintype.card (Fin b → Entry J) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem nearby_of_single (h : SingleLift t u) : Nearby t u := by
  intro r L hr
  by_cases ht : ∃ i, t i ≠ 0
  swap
  · push Not at ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨0,fun _ => Unit,inferInstance,Empty,Empty,inferInstance,inferInstance,
      fun x => x.elim,fun x => x.elim,fun x => x.elim,fun x => x.elim,
      fun _ _ _ => 0,by simp,fun j => j.elim,?_⟩
    funext x
    simp [power,pull,ht,zero_pow hn.ne']
  obtain ⟨q,a,e,k,l,z,hq,hz,hc,he,tight,lift⟩ := h (8*r) L (by positivity)
  let D := Fintype.card (Entry J)
  filter_upwards [eventually_ge_atTop (q+2*r*D*q)] with n hn
  obtain ⟨m,b,eq,short⟩ := rounding hq n
  have nm : n ≤ m*q := by omega
  have use := batch lift ht (batch_precision hq hz nm tight)
  have bd := batch_price hc he m
  rw [← eq] at use bd
  refine ⟨k*m,shorten (b := b) ht use ?_⟩
  apply (Nat.mul_le_mul_left _ (pad_size J b)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (final_price hr bd short hn)

end
end Eto.Lift
