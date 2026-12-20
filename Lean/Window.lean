import Transport

namespace Eto.PermTest
open Filter Trains

variable {P : Type} [Fintype P] [DecidableEq P]

theorem window (I : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ q d b : ℕ, N ≤ q ∧ 0 < q ∧ degree I q ≤ d ∧
      d ≤ 2^((letters I+2)*q) ∧ b < q ∧ n = d*q + b := by
  have card (q : ℕ) : degree I q = (letters I)^q := by
    unfold degree Words letters
    rw [Fintype.card_fun, Fintype.card_fin]
  have one (q : ℕ) : q ≤ degree I q * q := by
    have pos : 0 < degree I q := Fintype.card_pos
    exact Nat.le_mul_of_pos_left _ pos
  let Q := N + letters I + 1
  filter_upwards [eventually_ge_atTop (degree I Q * Q)] with n hn
  let good := fun q => degree I q * q ≤ n
  let q := Nat.findGreatest good n
  have large : Q ≤ q := Nat.le_findGreatest (P := good) ((one Q).trans hn) hn
  have hq : 0 < q := by unfold Q at large; omega
  have fit : degree I q * q ≤ n := Nat.findGreatest_spec (P := good) ((one Q).trans hn) hn
  have upper : n < degree I (q+1) * (q+1) := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P := good) (Nat.lt_succ_self q)
      ((one (q+1)).trans bad) bad
  refine ⟨q,n/q,n%q,by unfold Q at large; omega,hq,(Nat.le_div_iff_mul_le hq).mpr fit,?_,
    Nat.mod_lt _ hq, ?_⟩
  · have succ : q+1 ≤ 2^q := Nat.lt_two_pow_self
    have bound : letters I ≤ 2^q := by unfold Q at large; omega
    calc
      n / q ≤ n := Nat.div_le_self _ _
      _ ≤ degree I (q+1) * (q+1) := upper.le
      _ = degree I q * letters I * (q+1) := by rw [card,card,pow_succ]
      _ ≤ 2^(letters I*q) * 2^q * 2^q :=
        Nat.mul_le_mul (Nat.mul_le_mul (degree_le I q) bound) succ
      _ = 2^((letters I+2)*q) := by rw [← pow_add,← pow_add]; congr 1; ring
  · rw [Nat.mul_comm,Nat.div_add_mod]

end Eto.PermTest

#print axioms Eto.PermTest.window
