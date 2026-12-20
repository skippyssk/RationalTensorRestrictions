import Tucker
import ExactOne

/-! A one-site flattening of a restricted tensor factors through the
local map. Its rank is therefore bounded by the rank of that map. -/

namespace Eto.OneStep
open Eto.Incidence

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]

theorem rank_map (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    (M : ∀ p,I p → J p → ℚ)
    (h : ∀ a, x a = ∑ b, y b * ∏ p, M p (a p) (b p)) (p : P) :
    (flatten {p} x).rank ≤ (Matrix.of (M p)).rank := by
  let L := (Matrix.of (M p)).submatrix
    (fun r : Label I {p} => r ⟨p,Finset.mem_singleton_self _⟩) (fun b : ∀ q,J q => b p)
  let R : Matrix (∀ q,J q) (Label I ({p} : Finset P)ᶜ) ℚ :=
    Matrix.of fun b c => y b * ∏ q : ↥({p} : Finset P)ᶜ, M q.val (c q) (b q.val)
  have eq : flatten {p} x = L * R := by
    ext r c
    let e := ((pairIndex (sides I {p})).trans (joinSites I {p})).symm
    obtain ⟨a,ha⟩ := e.surjective (r,c)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    change flatten {p} x (fun q => a q.val) (fun q => a q.val) = _
    rw [flatten_entry,h,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    change y b * _ = M p (a p) (b p) *
      (y b * ∏ q : ↥({p} : Finset P)ᶜ, M q.val (a q.val) (b q.val))
    rw [Finset.prod_coe_sort ({p} : Finset P)ᶜ (fun q => M q (a q) (b q)),
      ← Finset.prod_mul_prod_compl ({p} : Finset P),Finset.prod_singleton,mul_left_comm]
  rw [eq]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_submatrix_le _ _ _)

end Eto.OneStep

#print axioms Eto.OneStep.rank_map
