import JointKill

/-! # Annihilation on fibers of the boundary of each region -/
namespace Eto.Incidence
noncomputable section
open scoped Classical
open Eto.Overlap

variable {X D E M : Type} [Fintype X] [Fintype D] [Fintype E] [Fintype M]

/-- Suppose the contribution inside a group is F, and the other tests
only see this group through its boundary. A single tagged row then kills
all outside slices, including overlapping tests. -/
theorem fiber_zero (s : D × E ≃ X) (f : X → D) (π : X → E)
    (hf : ∀ d y, f (s (d,y)) = d) (hp : ∀ d y, π (s (d,y)) = y)
    (tag : D → M) (v : D → ℤ) (m : X → ℤ)
    (u : X → ℂ) (F : D → ℂ)
    (aux : ∀ y : E, ∃ a : ℂ, ∀ d : D, u (s (d,y)) = a * F d)
    (locality : ∀ d e y, tag d = tag e → m (s (d,y)) = m (s (e,y)))
    (vanish : ∀ z, ∑ d with tag d = z, (v d : ℂ) * F d = 0) :
    Slices f π v m u := by
  refine slices_of_split s hf hp fun y => ?_
  obtain ⟨a,ha⟩ := aux y
  rw [← Finset.sum_fiberwise Finset.univ tag]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases he : ∃ e, tag e = z
  · obtain ⟨e,he⟩ := he
    calc
      _ = (m (s (e,y)) : ℂ) * a * ∑ d with tag d = z, (v d : ℂ) * F d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [ha,locality d e y ((Finset.mem_filter.mp hd).2.trans he.symm)]
        ring
      _ = 0 := by rw [vanish,mul_zero]
  · exact Finset.sum_eq_zero (fun d hd => (he ⟨d,(Finset.mem_filter.mp hd).2⟩).elim)

variable {P G : Type} [DecidableEq P] [DecidableEq G] [Fintype G]
def boundary (S : G → Finset P) (g : G) : Finset P :=
  (S g).filter fun p => ∃ h : G, h ≠ g ∧ p ∈ S h

theorem boundary_mem (S : G → Finset P) (g : G) :
    boundary S g ⊆ S g := Finset.filter_subset _ _

theorem overlaps (S : G → Finset P) {g h : G} (hne : h ≠ g) {p : P}
    (pg : p ∈ S g) (ph : p ∈ S h) : p ∈ boundary S g :=
  Finset.mem_filter.mpr ⟨pg,h,hne,ph⟩

end
end Eto.Incidence
