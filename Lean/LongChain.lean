import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A family with no short separating relation

Collect the coefficients of a relation by color. The neighboring rows
force the resulting sums into a geometric progression. A nonzero last
sum costs at least 2^(r*k) in the first color. With one representative of
every color, the progression ending in 1 gives an odd total.
-/

namespace Eto.Chain

variable (r : ℕ) {k : ℕ} {A : Type} [Fintype A]

def row (j : Fin k) (i : Fin (k+1)) : ℤ :=
  (if i = j.castSucc then 1 else 0) + (if i = j.succ then 2^r else 0)

private def fiber (color : A → Fin (k+1)) (e : A → ℤ) (i : Fin (k+1)) : ℤ :=
  ∑ a, if color a = i then e a else 0

private theorem total (color : A → Fin (k+1)) (e : A → ℤ) :
    ∑ a, e a = ∑ i, fiber color e i := by
  unfold fiber
  rw [Finset.sum_comm]
  simp

private theorem relation (color : A → Fin (k+1)) (e : A → ℤ) (j : Fin k) :
    (∑ a, e a * row r j (color a)) = 0 ↔
      fiber color e j.castSucc = -(2^r) * fiber color e j.succ := by
  have eq : (∑ a, e a * row r j (color a)) =
      fiber color e j.castSucc + fiber color e j.succ * 2^r := by
    simp only [fiber,row,mul_add,Finset.sum_add_distrib,Finset.sum_mul,
      mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  rw [eq,add_eq_zero_iff_eq_neg,neg_mul,mul_comm (2^r)]

private theorem progression (s : Fin (k+1) → ℤ)
    (h : ∀ j : Fin k, s j.castSucc = -(2^r) * s j.succ) (i : Fin (k+1)) :
    s i = (-(2^r))^(k-i.val) * s (Fin.last k) := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    have eq : k - j.castSucc.val = k - j.succ.val + 1 := by
      rw [Fin.val_succ,Fin.val_castSucc]
      omega
    rw [h,ih,eq,pow_succ',mul_assoc]

theorem short (color : A → Fin (k+1)) {l : ℕ} (small : Fintype.card A * 2^l < 2^(r*k))
    (e : A → ℤ) (he : ∀ a, |e a| ≤ 2^l)
    (hz : ∀ j : Fin k, ∑ a, e a * row r j (color a) = 0) : ∑ a, e a = 0 := by
  have recn := progression r (fiber color e) (fun j => (relation r color e j).mp (hz j))
  have bound : |fiber color e 0| < (2^r)^k := by
    calc
      _ ≤ ∑ _ : A, (2:ℤ)^l := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        split
        · exact he a
        · exact (show |(0:ℤ)| ≤ |e a| by simp).trans (he a)
      _ < _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [← pow_mul]
        exact_mod_cast small
  have last : fiber color e (Fin.last k) = 0 := by
    rw [recn 0,Fin.val_zero,Nat.sub_zero,abs_mul,abs_pow,abs_neg,
      abs_of_nonneg (show (0:ℤ) ≤ 2^r by positivity)] at bound
    by_contra ne
    have pos : 1 ≤ |fiber color e (Fin.last k)| := by
      have ha := abs_pos.mpr ne
      omega
    exact (not_le.mpr bound) (le_mul_of_one_le_right (by positivity) pos)
  rw [total color e]
  exact Finset.sum_eq_zero fun i _ => by rw [recn i,last,mul_zero]

theorem long (hr : 0 < r) (color : A → Fin (k+1)) (h : Function.Surjective color) :
    ∃ e : A → ℤ, (∀ j : Fin k, ∑ a, e a * row r j (color a) = 0) ∧ ∑ a, e a ≠ 0 := by
  classical
  choose pick hp using h
  let e (a : A) := if pick (color a) = a then (-((2:ℤ)^r))^(k-(color a).val) else 0
  have val (i : Fin (k+1)) : fiber color e i = (-(2^r))^(k-i.val) := by
    unfold fiber
    rw [Finset.sum_eq_single (pick i)]
    · simp [e,hp]
    · intro a _ ha
      by_cases eq : color a = i
      · simp [eq,e,Ne.symm ha]
      · simp [eq]
    · simp
  have recn (j : Fin k) : fiber color e j.castSucc = -(2^r) * fiber color e j.succ := by
    have eq : k - j.castSucc.val = k - j.succ.val + 1 := by
      rw [Fin.val_succ,Fin.val_castSucc]
      omega
    rw [val,val,eq,pow_succ']
  refine ⟨e,fun j => (relation r color e j).mpr (recn j),?_⟩
  rw [total color e,Fin.sum_univ_castSucc]
  simp only [recn,← Finset.mul_sum,val (Fin.last k),Fin.val_last,Nat.sub_self,pow_zero]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ,neg_mul, mul_assoc, mul_left_comm]
  omega

end Eto.Chain

#print axioms Eto.Chain.short
#print axioms Eto.Chain.long
