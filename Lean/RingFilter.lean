import RichMask
import NearTrace

/-!
# Realizing the hidden shared labels on a triangle of binary wires

The second site reverses its two ports. The last site checks equality
of its own ports and reads the original mask at the zero input word.
This identifies the surviving wire positions with the shared labels
bijectively, so the contractions agree over the integers.
-/

namespace Eto.Hidden
open Eto.Chain Eto.RingNet
variable {n : ℕ}

def ringMask (M : SiteMatrices Bits Source n) :
    SiteMatrices Bits (fun _ : Fin 3 => Fin 2 × Fin 2) n :=
  fun p a s =>
    if p = 0 then M p a s
    else if p = 1 then M p a (fun i => (s i).swap)
    else if ∀ i, (s i).1 = (s i).2 then M p a (fun _ => (0,0))
    else 0

theorem ring_binary (M : SiteMatrices Bits Source n) (h : ∀ p i j, M p i j = 0 ∨ M p i j = 1) :
    ∀ p i j, ringMask M p i j = 0 ∨ ringMask M p i j = 1 := by
  intro p i j
  unfold ringMask
  split
  · exact h ..
  split
  · exact h ..
  split
  · exact h ..
  · simp

private def shared (s : Fin n → Fin 2 × Fin 2) : Words Source n :=
  fun i p => if p = 2 then (0,0) else s i

private def loop (s : Fin n → Fin 2 × Fin 2) : Words Source n :=
  fun i p => if p = 0 then s i else if p = 1 then (s i).swap else ((s i).1,(s i).1)

private theorem loop_live (s : Fin n → Fin 2 × Fin 2) (i : Fin n) :
    iwire 2 (Fin 2) (loop s i) = 1 := by
  apply ite_eq_left
  intro p
  fin_cases p <;> rfl

theorem ring_contract (M : SiteMatrices Bits Source n) :
    ∀ a, contract (iwire 2 (Fin 2)) (ringMask M) a = contract y M a := by
  intro a
  let L (x : Words Source n) := (∏ i, iwire 2 (Fin 2) (x i)) *
    ∏ p, ringMask M p (fun i => a i p) (fun i => x i p)
  let R (x : Words Source n) := (∏ i, y (x i)) *
    ∏ p, M p (fun i => a i p) (fun i => x i p)
  have li : Function.Injective (loop (n := n)) := fun _ _ he =>
    funext fun i => congrFun (congrFun he i) 0
  have ri : Function.Injective (shared (n := n)) := fun _ _ he =>
    funext fun i => congrFun (congrFun he i) 0
  have ls (x : Words Source n) (hx : x ∉ Set.range (loop (n := n))) : L x = 0 := by
    by_contra ne
    have wire (i : Fin n) : ∀ p, (x i p).2 = (x i (finRotate 3 p)).1 := by
      by_contra h
      apply ne
      unfold L
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (show iwire 2 (Fin 2) (x i) = 0 from ite_eq_right h),zero_mul]
    have guard : ∀ i, (x i 2).1 = (x i 2).2 := by
      by_contra h
      apply ne
      unfold L
      rw [Finset.prod_eq_zero (Finset.mem_univ (2:Fin 3))
        (show ringMask M 2 (fun i => a i 2) (fun i => x i 2) = 0 by
          simp [ringMask,h]),mul_zero]
    refine hx ⟨fun i => x i 0,?_⟩
    funext i p
    have first : (x i 0).2 = (x i 1).1 := wire i 0
    have next : (x i 1).2 = (x i 2).1 := wire i 1
    have last : (x i 2).2 = (x i 0).1 := wire i 2
    have same := (guard i).trans last
    fin_cases p
    · rfl
    · exact Prod.ext first (next.trans same).symm
    · exact Prod.ext same.symm last.symm
  have rs (x : Words Source n) (hx : x ∉ Set.range (shared (n := n))) : R x = 0 := by
    by_contra ne
    have live (i : Fin n) : x i 0 = x i 1 ∧ x i 2 = (0,0) := by
      by_contra h
      apply ne
      unfold R
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show y (x i) = 0 by simp [y,h]),zero_mul]
    refine hx ⟨fun i => x i 0,?_⟩
    funext i p
    fin_cases p
    · rfl
    · exact (live i).1
    · exact (live i).2.symm
  have terms (s : Fin n → Fin 2 × Fin 2) : L (loop s) = R (shared s) := by
    simp only [L,R,loop_live,Finset.prod_const_one,one_mul]
    simp [Fin.prod_univ_three,loop,shared,y,ringMask]
  calc
    _ = ∑ s, L (loop s) := (Fintype.sum_of_injective _ li _ L ls (fun _ => rfl)).symm
    _ = ∑ s, R (shared s) := Finset.sum_congr rfl fun s _ => terms s
    _ = _ := Fintype.sum_of_injective _ ri _ R rs (fun _ => rfl)

end Eto.Hidden

#print axioms Eto.Hidden.ring_binary
#print axioms Eto.Hidden.ring_contract
