import TreeBase

/-! # The entries of a tree of identity wires

Nonzero entries are in bijection with independent choices of one label
on each edge and the extra label at the root.
-/
namespace Eto.WireTree
open scoped Classical
open Eto.Incidence
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] (R : Scheme P)
    {K I : P → Type} [∀ p,Fintype (K p)]

theorem sum_net (g : (∀ p,Port R K p) → ℚ) :
    (∑ b, net R K b * g b) = ∑ z : ∀ p,K p, g (plug R z) := by
  let s := Finset.univ.filter fun b => net R K b ≠ 0
  have hv (z : ∀ p,K p) : net R K (plug R z) = 1 := by
    simp [plug,net]
  have hi : Function.Injective (plug R (K := K)) := by
    intro z w h
    funext p
    exact congrArg Prod.fst (congrFun h p)
  have hs (b) (hb : b ∈ s) : plug R (fun p => (b p).1) = b := by
    have h := (Finset.mem_filter.mp hb).2
    unfold net at h
    split at h
    · rename_i he
      funext p
      exact Prod.ext rfl (funext fun j => (he p j).symm)
    exact (h rfl).elim
  have eq : s = Finset.univ.image (plug R (K := K)) := by
    ext b
    constructor
    · exact fun hb => Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hs b hb⟩
    intro hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
    simp [s,hv]
  have trunc : (∑ b ∈ s, net R K b * g b) = ∑ b, net R K b * g b := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hs' => ?_
    have zero : net R K b = 0 := by
      by_contra h
      exact hs' (Finset.mem_filter.mpr ⟨hb,h⟩)
    rw [zero,zero_mul]
  rw [← trunc,eq, Finset.sum_image hi.injOn]
  simp [hv]

theorem exact_net (x : (∀ p,I p) → ℚ) (M : ∀ p,I p → Port R K p → ℚ)
    (h : ∀ a, x a = ∑ z : ∀ p,K p, ∏ p, M p (a p) (plug R z p)) :
    OneStep x (net R K) :=
  ⟨M, fun a => (h a).trans (sum_net R (fun b => ∏ p, M p (a p) (b p))).symm⟩

end
end Eto.WireTree
