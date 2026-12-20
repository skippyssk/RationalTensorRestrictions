import RowPivot

/-! Quantitative threshold for escaping a separating row. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section

def costBits (a b d k : ℕ) :=
  let s := smallBits a k
  s*2^s + denomBits b d k + s*2^s

theorem cost_bound {a b d k E N : ℕ} (pos : 0 < E) (bound : E ≤ 2^denomBits b d k)
    (cover : ∀ R : ℕ, 0 < R → R ≤ N →
      R ∣ (2^smallBits a k).factorial * E * (2^smallBits a k).factorial) :
    2^N ≤ (N+1)*2^costBits a b d k := by
  let D := (2^smallBits a k).factorial
  have dvd : N.lcmUpto ∣ D * E * D := by
    apply Finset.lcm_dvd
    intro i hi
    exact cover i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have h := Nat.le_of_dvd (show 0 < D * E * D by unfold D; positivity) dvd
  apply (Chebyshev.two_pow_le_mul_lcmUpto N).trans
  apply Nat.mul_le_mul_left
  apply h.trans
  simp only [costBits,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (factorial_bound _) bound) (factorial_bound _)

theorem square_limit {q : ℕ} (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [pow_succ]
    nlinarith

theorem beyond {a j d k L : ℕ} (h1 : 1+j < L) (h2 : k*2^a < L) (r : ℕ) :
    ∀ᶠ q : ℕ in atTop, (2^(L*q)+1)*2^costBits a (q/r+j*q+1+2) (d*q) (k*q) <
      2^(2^(L*q)) := by
  let H := max (1+j) (k*2^a)
  let e := a*2^a + 3
  let G := 3*(H+e)+d+k+k
  let C := (L+1) + G*2^e
  filter_upwards [eventually_ge_atTop 4,eventually_gt_atTop C] with q hq large
  have pq : 1 ≤ q := by omega
  have hH : H+1 ≤ L := max_lt h1 h2
  let b := q/r+j*q+1+2
  let D := smallBits a (k*q)
  have hb : b ≤ H*q+e := by
    have m := Nat.mul_le_mul_right q (show 1+j ≤ H from le_max_left _ _)
    rw [add_mul,one_mul] at m
    unfold b e
    have := Nat.div_le_self q r
    omega
  have hd : D ≤ H*q+e := by
    have m := Nat.mul_le_mul_right q (show k*2^a ≤ H from le_max_right _ _)
    unfold D smallBits e
    nlinarith
  have hw : H*q+e ≤ (H+e)*q := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right e pq) _
  have hb' := hb.trans hw
  have hd' := hd.trans hw
  have main : costBits a b (d*q) (k*q) ≤ G*q*2^(H*q+e) := by
    have one := Nat.mul_le_mul hd' (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    have two := Nat.mul_le_mul (Nat.add_le_add_right hb' (d*q+(k*q+k*q)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    refine (Nat.add_le_add (Nat.add_le_add one two) one).trans_eq ?_
    unfold G
    ring
  have cap : L*q+1+costBits a b (d*q) (k*q) ≤ C*q*2^(H*q) := by
    have lo : L*q+1 ≤ (L+1)*q*2^(H*q) := by
      apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
      rw [add_mul,one_mul]
      omega
    refine (Nat.add_le_add lo main).trans_eq ?_
    unfold C
    rw [pow_add]
    ring
  have strict : C*q < 2^q :=
    (Nat.mul_lt_mul_of_pos_right large pq).trans_le (square_limit hq)
  have hlt : L*q+1+costBits a b (d*q) (k*q) < 2^(L*q) := by
    apply lt_of_le_of_lt cap
    apply (Nat.mul_lt_mul_of_pos_right strict (by positivity : 0 < 2^(H*q))).trans_le
    rw [← pow_add,show q + H*q = (H+1)*q by ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q hH)
  have plus : 2^(L*q)+1 ≤ 2^(L*q+1) := by
    rw [pow_succ]
    have : 0 < 2^(L*q) := by positivity
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ plus)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) hlt

end
end Eto.Rows
