import PoolGram

/-! One common modulus excludes all accidental memberships at once.
The count uses least common multiples, without a primality assumption. -/
namespace Eto.Lift
open Finset
open scoped Classical
noncomputable section
variable {X W D : Type} [Fintype X] [Fintype W] [Fintype D] {N a d k : ℕ}

theorem avoid_products (m : ℕ) (g : D → ℕ) (cap : ∀ i, g i ≤ 2^m)
    (bound : (N+1)*2^(m*Fintype.card D) < 2^N) :
    ∃ R : ℕ, 0 < R ∧ R ≤ N ∧ ∀ i, R ∣ g i → g i = 0 := by
  let h (i : D) := if g i = 0 then 1 else g i
  have pos : 0 < ∏ i, h i := prod_pos fun i _ => by
    unfold h
    split <;> omega
  have upper : ∏ i, h i ≤ 2^(m*Fintype.card D) := by
    have b (i : D) : h i ≤ 2^m := by
      unfold h
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact cap i
    apply (Finset.prod_le_prod (fun i _ => b i)).trans
    rw [prod_const,card_univ,← pow_mul]
  by_contra! bad
  have div : N.lcmUpto ∣ ∏ i, h i := by
    apply Finset.lcm_dvd
    intro R hR
    obtain ⟨lp,up⟩ := mem_Icc.mp hR
    obtain ⟨i,di,ne⟩ := bad R lp up
    exact dvd_trans (by simpa [h,ne] using di : R ∣ h i)
      (dvd_prod_of_mem h (mem_univ i))
  have mle := (Nat.le_of_dvd pos div).trans upper
  exact (not_lt.mpr ((Chebyshev.two_pow_le_mul_lcmUpto N).trans
    (Nat.mul_le_mul_left _ mle))) bound

theorem good_modulus (A : W → X → ℤ) (V : D → X → ℤ)
    (ac : Fintype.card W + 1 ≤ 2^a) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (hv : ∀ i x, |V i x| ≤ 2^k)
    (bound : (N+1)*2^((a+(d+(k+k)))*2^a*Fintype.card D) < 2^N) :
    ∃ R : ℕ, 0 < R ∧ R ≤ N ∧ ∀ j, SmallMod A (V j) R → rat (V j) ∈ hull A := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  have ac' := (Nat.add_le_add_right (Fintype.card_le_of_injective _ inj) 1).trans ac
  obtain ⟨R,pos,up,avoid⟩ := avoid_products _ (fun j => (gram L (V j)).natAbs)
    (fun j => gram_bound L (V j) ac' dc (fun i x => ha (f i) x) (hv j)) bound
  refine ⟨R,pos,up,fun j h => ?_⟩
  rw [← e]
  by_contra outside
  have ne := (gram_iff (A := L) li (V j)).mpr outside
  have zero := avoid j (gram_divisor (A := L) li e h.2)
  exact ne (Int.natAbs_eq_zero.mp zero)

theorem pool_budget {s q b c : ℕ}
    (hq : 4 + b + c + c ≤ q) (card : Fintype.card D ≤ 2^(s*q)) :
    (2^((s+5)*q)+1)*2^(((q+1)+(b*q+(c*q+c*q)))*2^(q+1)*Fintype.card D) <
      2^(2^((s+5)*q)) := by
  have hq' : 2 ≤ q := by omega
  have sz : q+1+(b*q+(c*q+c*q)) ≤ 2^(2*q) := by
    have le : q+1+(b*q+(c*q+c*q)) ≤ q*q := by nlinarith
    rw [two_mul,pow_add]
    exact le.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  have count : (q+1+(b*q+(c*q+c*q)))*2^(q+1)*Fintype.card D ≤ 2^((s+4)*q) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ sz) card).trans
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul]
    omega
  have pad : 2^((s+5)*q) + 1 ≤ 2^((s+5)*q+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^((s+5)*q) := by positivity
    omega
  apply (Nat.mul_le_mul_right _ pad).trans_lt
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have ht : (s+4)*q < 2^((s+4)*q) := Nat.lt_two_pow_self
  have p : 4*2^((s+4)*q) ≤ 2^((s+5)*q) := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have r : q ≤ (s+4)*q := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show (s+5)*q = (s+4)*q + q by ring] at p ⊢
  omega

end
end Eto.Lift
