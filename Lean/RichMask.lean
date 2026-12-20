import ChainPower
import Pivot
import ExactOne
import Mathlib.Tactic.FinCases

/-!
# Two-site color tables in masks of a fixed three-site supply

The two active sites share the same pair of input words. The first
site matches the first word to its output. The second site reads that
word together with its own output, and tests the spare word against
the resulting color. Thus the table itself is unrestricted.
-/

namespace Eto.Hidden
open Eto.Chain
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

abbrev Source (_ : Fin 3) := Fin 2 × Fin 2

def y (s : ∀ p, Source p) : ℤ :=
  if s 0 = s 1 ∧ s 2 = (0,0) then 1 else 0

variable {n k l : ℕ}

def masks (C : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin (k+1)) (j : Fin k) :
    SiteMatrices Bits Source n := fun p a s =>
  if p = 0 then
    if (fun i => (s i).1) = a then 1 else 0
  else if p = 1 then
    gate (C (fun i => (s i).1)) j 0 a (fun i => (s i).2)
  else 1

theorem masks_binary (C : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin (k+1)) (j : Fin k)
    (p : Fin 3) (a : Fin n → Bits p) (s : Fin n → Source p) :
    masks C j p a s = 0 ∨ masks C j p a s = 1 := by
  unfold masks
  split
  · split <;> simp
  split
  · exact gate_binary _ _ _ _ _
  · simp

private def share (u v : Fin n → Fin 2) : Words Source n :=
  fun i p => if p = 2 then (0,0) else (u i,v i)

theorem masks_row (C : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin (k+1)) (j : Fin k)
    (a : Words Bits n) :
    contract y (masks C j) a = row n j (C (fun i => a i 0) (fun i => a i 1)) := by
  let u (i : Fin n) := a i 0
  let T (s : Words Source n) :=
    (∏ i, y (s i)) * ∏ p, masks C j p (fun i => a i p) (fun i => s i p)
  have inj : Function.Injective (share u) := by
    intro v w h
    funext i
    exact congrArg Prod.snd (congrFun (congrFun h i) 0)
  have supp (s : Words Source n) (hs : s ∉ Set.range (share u)) : T s = 0 := by
    by_contra ne
    have src (i) : s i 0 = s i 1 ∧ s i 2 = (0,0) := by
      by_contra h
      apply ne
      unfold T
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show y (s i) = 0 by simp [y,h]),zero_mul]
    have first : (fun i => (s i 0).1) = u := by
      by_contra h
      apply ne
      unfold T
      rw [Finset.prod_eq_zero (Finset.mem_univ (0:Fin 3)) (show
        masks C j 0 (fun i => a i 0) (fun i => s i 0) = 0 by
          change masks C j 0 u _ = 0
          simp [masks,h]),mul_zero]
    refine hs ⟨fun i => (s i 0).2,?_⟩
    funext i p
    have hp : (u i,(s i 0).2) = s i 0 := Prod.ext (congrFun first i).symm rfl
    fin_cases p
    · exact hp
    · exact hp.trans (src i).1
    · exact (src i).2.symm
  have eq : contract y (masks C j) a = ∑ v, T (share u v) :=
    (Fintype.sum_of_injective _ inj _ T supp (fun _ => rfl)).symm
  have term (v : Fin n → Fin 2) : T (share u v) = gate (C u) j 0 (fun i => a i 1) v := by
    simp [T,share,u,y,Fin.prod_univ_three,masks]
  rw [eq]
  simp only [term]
  change _ = row n j (C u (fun i => a i 1))
  have diff : j.castSucc ≠ j.succ := by
    intro h
    have e := congrArg Fin.val h
    simp at e
  by_cases h : C u (fun i => a i 1) = j.castSucc
  · simp [row,gate,h,diff]
  by_cases h' : C u (fun i => a i 1) = j.succ
  · simp [row,gate,h',Ne.symm diff]
  simp [row,gate,h,h']

theorem masks_short (C : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin (k+1))
    (small : 2^(3*n) * 2^l < 2^(n*k)) :
    Pivot.Short (fun j => contract y (masks C j)) (tpow ones n) l := by
  have size : Fintype.card (Words Bits n) * 2^l < 2^(n*k) := by
    change Fintype.card (Fin n → Fin 3 → Fin 2) * 2^l < _
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,← pow_mul]
    exact small
  intro e he hz
  have one (a : Words Bits n) : tpow ones n a = 1 := by simp [ones]
  simp only [one,mul_one]
  exact short n (fun a => C (fun i => a i 0) (fun i => a i 1)) size e he
    (by simpa only [masks_row] using hz)

/-- A separate single exact restriction selects one supported input.
The behavior of a designated mask family is not a global obstruction. -/
theorem one : OneStep (I := Bits) (J := Source)
    (fun a => (ones a : ℚ)) (fun s => (y s : ℚ)) := by
  refine ⟨fun _ _ s => if s = (0,0) then 1 else 0,fun a => ?_⟩
  rw [Finset.sum_eq_single (fun _ => (0,0))]
  · simp [ones,y]
  · intro s _ ne
    have diff : ∃ p, s p ≠ (0,0) := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨p,hp⟩ := diff
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp),mul_zero]
  · simp

end Eto.Hidden

#print axioms Eto.Hidden.masks_binary
#print axioms Eto.Hidden.masks_row
#print axioms Eto.Hidden.masks_short
#print axioms Eto.Hidden.one
