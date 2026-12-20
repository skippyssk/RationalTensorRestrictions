import FullReverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Recovering a full span from bounded column relations

Each column has a short integral relation with the selected columns.
The nonzero coefficient multiplying the column may depend on it. No
bound on the sizes of the row family or the entries of R is needed.
-/
namespace Eto.Pivot
open Finset

variable {A B W : Type} [Fintype B]

structure Coordinates (R : W → A → ℤ) (b : B → A) (l : ℕ) : Prop where
  injective : Function.Injective b
  independent : ∀ z : B → ℤ, (∀ w, ∑ i, z i * R w (b i) = 0) → z = 0
  represent : ∀ a, ∃ (d : ℤ) (u : B → ℤ), d ≠ 0 ∧ |d| ≤ (2:ℤ)^l ∧
    (∀ i, |u i| ≤ (2:ℤ)^l) ∧ ∀ w, d * R w a = ∑ i, u i * R w (b i)

variable {R : W → A → ℤ} {b : B → A} {l : ℕ}

/-- Even unbounded row scalings are harmless if the unscaled matrix
contains a copy of the identity. With binary unscaled entries, take l=0
regardless of the number of rows or the size of their scaling factors. -/
theorem of_scaled [Fintype W] [DecidableEq W] (b : W → A) (s : W → ℤ)
    (U : W → A → ℤ) (hs : ∀ i, s i ≠ 0)
    (eq : ∀ i a, R i a = s i * U i a)
    (unit : ∀ i j, U i (b j) = if i = j then 1 else 0)
    (small : ∀ i a, |U i a| ≤ (2:ℤ)^l) : Coordinates R b l := by
  constructor
  · intro i j hij
    by_contra ne
    have same := congrArg (U i) hij
    simp [unit,ne] at same
  · intro z hz
    funext w
    have h := hz w
    simp only [eq,unit,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq] at h
    exact (mul_eq_zero.mp h).resolve_right (hs w)
  · intro a
    refine ⟨1,fun i => U i a,one_ne_zero,?_,fun i => small i a,fun w => ?_⟩
    · rw [abs_one]
      exact one_le_pow₀ (by norm_num)
    · simp only [eq,unit,mul_ite,mul_one,mul_zero,one_mul,Fintype.sum_ite_eq]
      exact mul_comm _ _

/-- Cramer's rule. The entries on pivot columns include the determinant.
The empty square matrix has determinant one. -/
theorem of_adjugate [Fintype W] [DecidableEq W] {b : W → A}
    (hb : Function.Injective b)
    (hn : (Matrix.of fun i j => R i (b j)).det ≠ 0)
    (small : ∀ i a, |((Matrix.of fun w j => R w (b j)).adjugate *
      Matrix.of R) i a| ≤ (2:ℤ)^l) : Coordinates R b l := by
  let D := Matrix.of fun i j => R i (b j)
  let U := D.adjugate * Matrix.of R
  refine ⟨hb,?_,fun a => ⟨D.det,fun j => U j a,hn,?_,fun j => small j a,?_⟩⟩
  · intro z hz
    apply Matrix.eq_zero_of_mulVec_eq_zero hn
    funext w
    simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,mul_comm] using hz w
  · cases isEmpty_or_nonempty W with
    | inl h =>
      rw [Matrix.det_isEmpty,abs_one]
      exact one_le_pow₀ (by norm_num)
    | inr h =>
      obtain ⟨j⟩ := h
      have diag : U j (b j) = D.det := by
        change (D.adjugate * D) j j = _
        simp [Matrix.adjugate_mul]
      rw [← diag]
      exact small _ _
  · intro w
    have eq : D * U = D.det • Matrix.of R := by
      unfold U
      rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
    have act : (D * U) w a = D.det * R w a := congrArg (fun T => T w a) eq
    rw [← act,Matrix.mul_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _

/-- A row subfamily spanning all rows suffices. In particular the chosen
square minor may be smaller than the total number of available rows. -/
theorem Coordinates.add_rows {V : Type} [Fintype V] (r : V → W)
    (h : Coordinates (fun i => R (r i)) b l)
    (rows : ∀ w, ∃ z : V → ℚ, ∀ a, (R w a : ℚ) = ∑ i, z i * (R (r i) a : ℚ)) :
    Coordinates R b l := by
  refine ⟨h.injective,fun e he => h.independent e (fun i => he (r i)),fun a => ?_⟩
  obtain ⟨d,u,hd,size,hu,rel⟩ := h.represent a
  refine ⟨d,u,hd,size,hu,fun w => ?_⟩
  obtain ⟨z,eq⟩ := rows w
  have cast : (d : ℚ) * R w a = ∑ j, (u j : ℚ) * R w (b j) := by
    simp only [eq,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have row : (d : ℚ) * R (r i) a = ∑ j, (u j : ℚ) * R (r i) (b j) := by
      exact_mod_cast rel i
    rw [mul_left_comm,row,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  exact_mod_cast cast

variable [Fintype A] {v : A → ℤ}

def Short (R : W → A → ℤ) (v : A → ℤ) (h : ℕ) : Prop :=
  ∀ e : A → ℤ, (∀ x, |e x| ≤ (2:ℤ)^h) →
    (∀ w, ∑ x, e x * R w x = 0) → ∑ x, e x * v x = 0

private theorem transfer (hb : Function.Injective b) (test : Short R v l)
    (a : A) (ha : ¬ ∃ i, b i = a) (d : ℤ) (u : B → ℤ) (hd : |d| ≤ (2:ℤ)^l)
    (hu : ∀ i, |u i| ≤ (2:ℤ)^l)
    (rel : ∀ w, d * R w a = ∑ i, u i * R w (b i)) :
    d * v a = ∑ i, u i * v (b i) := by
  classical
  let f (x : A) := ∑ i, if b i = x then u i else 0
  let e (x : A) := (if a = x then d else 0) - f x
  have mag (x : A) : |f x| ≤ (2:ℤ)^l := by
    by_cases h : ∃ i, b i = x
    · obtain ⟨i,rfl⟩ := h
      simpa only [f,hb.eq_iff,Fintype.sum_ite_eq'] using hu i
    · push Not at h
      simp [f,h]
  have he (x : A) : |e x| ≤ (2:ℤ)^l := by
    by_cases h : a = x
    · subst x
      push Not at ha
      simpa [e,f,ha] using hd
    simpa [e,h] using mag x
  have act (g : A → ℤ) : ∑ x, e x * g x = d * g a - ∑ i, u i * g (b i) := by
    simp only [e,f,sub_mul,sum_sub_distrib,sum_mul,ite_mul,zero_mul,Fintype.sum_ite_eq]
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq]
  have eq := test e he fun w => by rw [act,rel w,sub_self]
  exact sub_eq_zero.mp ((act v).symm.trans eq)

omit [Fintype A] in
private theorem extend [Fintype W] (f : A → ℤ) (z : W → ℚ)
    (matchOn : ∀ i, (f (b i) : ℚ) = ∑ w, z w * (R w (b i) : ℚ))
    (a : A) (d : ℤ) (u : B → ℤ) (hd : d ≠ 0)
    (rel : ∀ w, d * R w a = ∑ i, u i * R w (b i))
    (hf : d * f a = ∑ i, u i * f (b i)) :
    (f a : ℚ) = ∑ w, z w * (R w a : ℚ) := by
  have eq (w : W) : (d : ℚ) * R w a = ∑ i, (u i : ℚ) * R w (b i) := by
    exact_mod_cast rel w
  apply mul_left_cancel₀ (show (d : ℚ) ≠ 0 by exact_mod_cast hd)
  calc
    _ = ∑ i, (u i : ℚ) * f (b i) := by exact_mod_cast hf
    _ = ∑ w, z w * ((d : ℚ) * R w a) := by
      simp only [matchOn,eq,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- No extra bit is needed. A nonpivot column and the pivot columns have
disjoint positions, and interpolation supplies all pivot values first. -/
theorem Coordinates.span_tight [Fintype W] (h : Coordinates R b l) (test : Short R v l) :
    ∃ z : W → ℚ, ∀ a, (v a : ℚ) = ∑ w, z w * (R w a : ℚ) := by
  have piv := integral_span_iff (fun i => v (b i)) (fun w i => R w (b i))
  obtain ⟨z,hz⟩ := piv.mp (fun e he => by rw [h.independent e he]; simp)
  refine ⟨z,fun a => ?_⟩
  by_cases ha : ∃ i, b i = a
  · obtain ⟨i,rfl⟩ := ha
    exact hz i
  obtain ⟨d,u,hd,size,hu,rel⟩ := h.represent a
  exact extend v z hz a d u hd rel (transfer h.injective test a ha d u size hu rel)

theorem Coordinates.full_tight [Fintype W] (h : Coordinates R b l) (test : Short R v l) :
    ∀ e : A → ℤ, (∀ w, ∑ a, e a * R w a = 0) → ∑ a, e a * v a = 0 :=
  (integral_span_iff v R).mpr (h.span_tight test)

theorem Coordinates.span [Fintype W] (h : Coordinates R b l) (test : Short R v (l+1)) :
    ∃ z : W → ℚ, ∀ a, (v a : ℚ) = ∑ w, z w * (R w a : ℚ) :=
  h.span_tight fun e he => test e fun a =>
    (he a).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ l))

theorem Coordinates.full [Fintype W] (h : Coordinates R b l) (test : Short R v (l+1)) :
    ∀ e : A → ℤ, (∀ w, ∑ a, e a * R w a = 0) → ∑ a, e a * v a = 0 :=
  (integral_span_iff v R).mpr (h.span test)

end Eto.Pivot

#print axioms Eto.Pivot.of_scaled
#print axioms Eto.Pivot.of_adjugate
#print axioms Eto.Pivot.Coordinates.add_rows
#print axioms Eto.Pivot.Coordinates.span_tight
#print axioms Eto.Pivot.Coordinates.full_tight
#print axioms Eto.Pivot.Coordinates.span
#print axioms Eto.Pivot.Coordinates.full
