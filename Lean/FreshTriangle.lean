import RingHard

/-!
# The hidden triangle permits genuine local replacements

All coordinates at site zero keep their former map. With the map at
site two also held fixed, changing only site one solves the original
demand. With two replacements we can produce any integer table,
including tables with no product decomposition given in advance.
-/
namespace Eto.Hidden
open Chain (Bits ones)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

variable {n : ℕ}

/-- A binary edit at one site. -/
def freshOne (j : Fin n) : SiteMatrices Bits Source n :=
  ringMask (masks (fun _ _ => j.castSucc) j)

theorem editOne (C : X n → X n → Fin (n+1)) (j : Fin n) :
    (∀ p a b, freshOne j p a b = 0 ∨ freshOne j p a b = 1) ∧
    (∀ p, p ≠ 1 → freshOne j p = ringMask (masks C j) p) ∧
    ∀ a, contract tri (freshOne j) a = tpow ones n a := by
  refine ⟨ring_binary _ (masks_binary _ _),?_,?_⟩
  · intro p hp
    funext a b
    fin_cases p <;> simp_all [freshOne,ringMask,masks]
  · intro a
    have ne : j.castSucc ≠ j.succ := by
      intro e
      have := congrArg Fin.val e
      simp at this
    rw [freshOne,ring_contract,masks_row]
    simp [Chain.row,ne,ones]

def pack (s : Fin n → Fin 2 × Fin 2) (x : X n) : Words Bits n :=
  fun i p => if p = 0 then (s i).2 else if p = 1 then (s i).1 else x i

def freshTwo (F : Words Bits n → ℤ) : SiteMatrices Bits Source n := fun p a s =>
  if p = 0 then if (fun i => (s i).1) = a then 1 else 0
  else if p = 1 then if s = (fun i => (0,a i)) then 1 else 0
  else F (pack s a)

private def path (a : Words Bits n) : Words Source n := fun i p =>
  if p = 0 then (a i 0,0) else if p = 1 then (0,a i 1) else (a i 1,a i 0)

private theorem path_live (a : Words Bits n) (i : Fin n) : tri (path a i) = 1 := by
  apply ite_eq_left
  intro p
  fin_cases p <;> rfl

/-- Exact evaluation on the original triangle. The surviving wire
assignment is unique and its third factor reads the desired table. -/
theorem freshTwo_eq (F : Words Bits n → ℤ) (a : Words Bits n) :
    contract tri (freshTwo F) a = F a := by
  unfold contract
  rw [Fintype.sum_eq_single (path a)]
  · have e : pack (fun i => path a i 2) (fun i => a i 2) = a := by
      funext i p
      fin_cases p <;> rfl
    simp only [path_live,Finset.prod_const_one,one_mul]
    refine (Fin.prod_univ_three (fun p => freshTwo F p (fun i => a i p) (fun i => path a i p))).trans ?_
    change (if (fun i => (path a i 0).1) = (fun i => a i 0) then (1:ℤ) else 0) *
      (if (fun i => path a i 1) = (fun i => (0,a i 1)) then 1 else 0) *
        F (pack (fun i => path a i 2) (fun i => a i 2)) = _
    rw [e]
    simp [path]
  · intro b ne
    by_contra nz
    have wire (i : Fin n) : ∀ p, (b i p).2 = (b i (finRotate 3 p)).1 := by
      by_contra bad
      apply nz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show tri (b i) = 0 from ite_eq_right bad),
        zero_mul]
    have h0 : (fun i => (b i 0).1) = (fun i => a i 0) := by
      by_contra bad
      apply nz
      rw [Finset.prod_eq_zero (Finset.mem_univ (0:Fin 3)) (show
        freshTwo F 0 (fun i => a i 0) (fun i => b i 0) = 0 by simp [freshTwo,bad]),mul_zero]
    have h1 : (fun i => b i 1) = (fun i => (0,a i 1)) := by
      by_contra bad
      apply nz
      rw [Finset.prod_eq_zero (Finset.mem_univ (1:Fin 3)) (show
        freshTwo F 1 (fun i => a i 1) (fun i => b i 1) = 0 by simp [freshTwo,bad]),mul_zero]
    apply ne
    funext i p
    have first : (b i 0).2 = (b i 1).1 := wire i 0
    have next : (b i 1).2 = (b i 2).1 := wire i 1
    have last : (b i 2).2 = (b i 0).1 := wire i 2
    have h : b i 1 = (0,a i 1) := congrFun h1 i
    rw [h] at first next
    fin_cases p
    · exact Prod.ext (congrFun h0 i) first
    · exact h
    · exact Prod.ext next.symm (last.trans (congrFun h0 i))

theorem same_first (C : X n → X n → Fin (n+1)) (j : Fin n) (F : Words Bits n → ℤ) :
    freshTwo F 0 = ringMask (masks C j) 0 := by
  funext a b
  simp [freshTwo,ringMask,masks]

/-- One and the same resistant family witnesses the difference. -/
theorem hard_but_editable (hn : 16 ≤ n) :
    ∃ M : Fin n → SiteMatrices Bits Source n,
      (∀ j p a b, M j p a b = 0 ∨ M j p a b = 1) ∧
      Pivot.Short (fun j => contract tri (M j)) (tpow ones n) (n*n-3*n-1) ∧
      (∀ α : Fin n → ℚ, NoFilters (Eto.Support.approximate tri α M)) ∧
      (∀ j, (∀ p, p ≠ 1 → freshOne j p = M j p) ∧
        ∀ a, contract tri (freshOne j) a = tpow ones n a) ∧
      (∀ j F, freshTwo F 0 = M j 0 ∧ ∀ a, contract tri (freshTwo F) a = F a) := by
  obtain ⟨C,bit,test,hard⟩ := obstruction n hn
  refine ⟨fun j => ringMask (masks C j),fun j => ring_binary _ (bit j),?_,
    no_filters hard bit,fun j => (editOne C j).2,fun j F => ⟨same_first C j F,freshTwo_eq F⟩⟩
  have eq : (fun j => contract tri (ringMask (masks C j))) = (fun j => contract y (masks C j)) :=
    funext fun j => funext fun a => ring_contract _ a
  rw [eq]
  exact test

end Eto.Hidden

#print axioms Eto.Hidden.editOne
#print axioms Eto.Hidden.freshTwo_eq
#print axioms Eto.Hidden.hard_but_editable
