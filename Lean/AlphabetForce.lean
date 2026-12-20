import AlphabetBase
import Mathlib.Tactic

/-! # Height forced by independent chain recurrences -/
namespace Eto.Alphabet
open Finset Function

variable {m B : ℕ}

private theorem single (f : Fin (m+1) → ℤ)
    (step : ∀ j : Fin m, f j.castSucc = -(B : ℤ) * f j.succ)
    (i : Fin (m+1)) : f i = (-(B : ℤ))^(m-i.val) * f (Fin.last m) := by
  suffices aux : ∀ k : ℕ, ∀ j : Fin (m+1), m-j.val = k →
      f j = (-(B : ℤ))^k * f (Fin.last m) from aux _ i rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    have eq : j = Fin.last m := by ext; simp; omega
    rw [eq,pow_zero,one_mul]
  | succ k ih =>
    intro j hj
    let t : Fin m := ⟨j.val,by omega⟩
    have ht : j = t.castSucc := rfl
    have tail : m-t.succ.val = k := by simp only [t,Fin.val_succ]; omega
    rw [ht,step,ih _ tail,pow_succ',mul_assoc]

variable {A : Type} [DecidableEq A]

private theorem many (f : (A → Fin (m+1)) → ℤ) (s : Finset A)
    (step : ∀ i ∈ s, ∀ x : A → Fin (m+1), ∀ j : Fin m,
      f (update x i j.castSucc) = -(B : ℤ) * f (update x i j.succ))
    (x : A → Fin (m+1)) :
    f x = (∏ i ∈ s, (-(B : ℤ))^(m-(x i).val)) *
      f (fun i => if i ∈ s then Fin.last m else x i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    have h := single (fun a => f (update x i a)) (step i (mem_insert_self i s) x) (x i)
    simp only [update_eq_self] at h
    have e := ih (fun j hj => step j (mem_insert_of_mem hj)) (update x i (Fin.last m))
    rw [h,e,prod_insert hi,mul_assoc]
    have p :
        (∏ j ∈ s, (-(B : ℤ))^(m-(update x i (Fin.last m) j).val)) =
        (∏ j ∈ s, (-(B : ℤ))^(m-(x j).val)) := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [p]
    congr 3
    funext j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]

/-- For each choice of the fixed slots, the remaining tensor is a multiple
of the tensor product of primitive chain duals. Evaluating where all free
slots have label zero makes its large coordinate visible. -/
theorem force_zero (f : (A → Fin (m+1)) → ℤ) (s : Finset A)
    (step : ∀ i ∈ s, ∀ x : A → Fin (m+1), ∀ j : Fin m,
      f (update x i j.castSucc) = -(B : ℤ) * f (update x i j.succ))
    (small : ∀ x, |f x| < (B : ℤ)^(m*s.card)) : ∀ x, f x = 0 := by
  intro x
  let z : A → Fin (m+1) := fun i => if i ∈ s then 0 else x i
  let v : A → Fin (m+1) := fun i => if i ∈ s then Fin.last m else x i
  have arg : (fun i => if i ∈ s then Fin.last m else z i) = v := by
    funext i
    by_cases h : i ∈ s <;> simp [v,z,h]
  have prod : (∏ i ∈ s, (-(B : ℤ))^(m-(z i).val)) = (-(B : ℤ))^(m*s.card) := by
    rw [pow_mul, ← prod_const]
    exact prod_congr rfl fun i hi => by simp [z,hi]
  have h := small z
  rw [many f s step z,arg,prod,abs_mul,abs_pow,abs_neg,Int.abs_natCast] at h
  have hz : f v = 0 := by
    by_contra ne
    have lo : 1 ≤ |f v| := abs_pos.mpr ne
    exact h.not_ge (le_mul_of_one_le_right (by positivity) lo)
  rw [many f s step x]
  exact mul_eq_zero_of_right _ hz

end Eto.Alphabet

#print axioms Eto.Alphabet.force_zero
