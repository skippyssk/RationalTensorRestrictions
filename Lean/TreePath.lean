import TreeBase

/-! A concrete chain of n edges, including the one-vertex tree for n = 0. -/

namespace Eto.WireTree

/-- The path 0,1,…,n, rooted at its first vertex. Its subtrees are suffixes. -/
def path (n : ℕ) : Scheme (Fin (n+1)) where
  root := 0
  below p := Finset.univ.filter fun i => p ≤ i
  kids p := Finset.univ.filter fun i => i.val = p.val + 1
  top := by ext i; simp
  self := by intro p; simp
  sub := by
    intro p q h i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  avoid := by
    intro p q h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  cover := by
    intro p i h ne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    refine ⟨⟨p.val+1,by omega⟩,rfl,?_⟩
    change p.val + 1 ≤ i.val
    omega
  apart := by
    intro p q r hq hr ne
    exact (ne (Fin.ext ((Finset.mem_filter.mp hq).2.trans
      (Finset.mem_filter.mp hr).2.symm))).elim
  incoming := by
    intro p i j h hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  parent := by
    intro p q r h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega

@[simp] theorem path_root (n : ℕ) : (path n).root = 0 := rfl

theorem path_below {n : ℕ} (p : Fin (n+1)) :
    (path n).below p = Finset.univ.filter (fun i => p ≤ i) := rfl

@[simp] theorem mem_path_below {n : ℕ} (p i : Fin (n+1)) :
    i ∈ (path n).below p ↔ p ≤ i := by simp [path_below]

@[simp] theorem mem_path_kids {n : ℕ} (p i : Fin (n+1)) :
    i ∈ (path n).kids p ↔ i.val = p.val + 1 := by simp [path]

@[simp] theorem path_kids_last (n : ℕ) : (path n).kids (Fin.last n) = ∅ := by
  ext i
  simp only [mem_path_kids, Fin.val_last, Finset.notMem_empty, iff_false]
  omega

theorem path_kids_succ {n : ℕ} (p : Fin n) :
    (path n).kids p.castSucc = {p.succ} := by
  ext i
  simp [Fin.ext_iff]

end Eto.WireTree

#print axioms Eto.WireTree.path
#print axioms Eto.WireTree.path_root
#print axioms Eto.WireTree.path_below
#print axioms Eto.WireTree.mem_path_below
#print axioms Eto.WireTree.mem_path_kids
#print axioms Eto.WireTree.path_kids_last
#print axioms Eto.WireTree.path_kids_succ
