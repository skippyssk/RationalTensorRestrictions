import RingBase
import Tucker

/-! # The one-site cut upper bound on a cycle -/
namespace Eto.RingNet
open Eto.Incidence

/-- The constant label on each side of the cut selects an identity matrix. -/
theorem diag_rank_at {m : ℕ} (hm : 0 < m) (D : Type) [Fintype D] [DecidableEq D]
    (u : Fin (m+1)) :
    (flatten (I := fun _ : Fin (m+1) => D) {u} (diag m D)).rank = Fintype.card D := by
  let S : Finset (Fin (m+1)) := {u}
  let A := flatten (I := fun _ : Fin (m+1) => D) S (diag m D)
  let row (d : D) : Label (fun _ => D) S := fun _ => d
  let col (d : D) : Label (fun _ => D) Sᶜ := fun _ => d
  have minor : A.submatrix row col = (1 : Matrix D D ℚ) := by
    ext i j
    let a (p : Fin (m+1)) := if p = u then i else j
    have left : row i = fun p : ↥S => a p.val := by
      funext p
      exact (ite_eq_left (Finset.mem_singleton.mp p.property)).symm
    have right : col j = fun p : ↥(Sᶜ) => a p.val := by
      funext p
      exact (ite_eq_right (Finset.notMem_singleton.mp (Finset.mem_compl.mp p.property))).symm
    have test : (∀ p, a p = a 0) ↔ i = j := by
      constructor
      · intro h
        by_cases he : u = 0
        · have nz : Fin.last m ≠ 0 := fun e => hm.ne' (congrArg Fin.val e)
          simpa [a,he,nz] using (h (Fin.last m)).symm
        · simpa [a,Ne.symm he] using h u
      · rintro rfl p
        simp [a]
    rw [Matrix.submatrix_apply, Matrix.one_apply, left, right]
    unfold A
    rw [flatten_entry,diag]
    simp only [test]
  have bound := Matrix.rank_submatrix_le A row col
  rw [minor,Matrix.rank_one] at bound
  exact le_antisymm (singleton_rank_bound (I := fun _ => D) (diag m D) u) bound

theorem diag_rank {m : ℕ} (hm : 0 < m) (D : Type) [Fintype D] [DecidableEq D] :
    (flatten (I := fun _ : Fin (m+1) => D) {0} (diag m D)).rank = Fintype.card D :=
  diag_rank_at hm D 0

/-- Each vertex has two ports, so a diagonal obtainable in the dyadic
order has at most the square of the number of edge labels. -/
theorem upper {m : ℕ} (hm : 0 < m) (D E : Type) [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E]
    (h : Dyadic (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E)
      (diag m D) (wire m E)) :
    Fintype.card D ≤ (Fintype.card E)^2 := by
  have le := (flatten_rank_le {0} h).trans
    (singleton_rank_bound (I := fun _ => E × E) (wire m E) 0)
  rwa [diag_rank hm, Fintype.card_prod, ← sq] at le

end Eto.RingNet
