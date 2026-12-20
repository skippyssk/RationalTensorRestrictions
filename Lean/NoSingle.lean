import RingBase
import RingUpper
import SiteRank
import TriCompare
import TriSlice

/-!
# A triangle cannot yield the saturated diagonal in one restriction

The one-site ranks would force each local matrix to be invertible.
Every middle slice would then have rank at least the edge dimension,
whereas fixing one coordinate of the diagonal leaves rank at most one.
-/

namespace Eto.RingNet
open Eto.Incidence

variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] in
private theorem wire_tri (x : Fin 3 → E × E) :
    wire 2 E x = Triangle.tri E x := by
  unfold wire Triangle.tri
  refine ite_congr (propext ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩) (fun _ => rfl) (fun _ => rfl)
  intro h i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem small_slice (b : E × E) :
    (Matrix.of fun a c => diag 2 (E × E) ![a,b,c]).rank ≤ 1 := by
  let f (a : E × E) : ℚ := if a = b then 1 else 0
  have eq : (Matrix.of fun a c => diag 2 (E × E) ![a,b,c]) = Matrix.vecMulVec f f := by
    ext a c
    have cond : (∀ i : Fin (2+1), (![a,b,c] : Fin 3 → E × E) i = ![a,b,c] 0) ↔
        a = b ∧ c = b := by
      constructor
      · intro h
        exact ⟨(h 1).symm,(h 2).trans (h 1).symm⟩
      · rintro ⟨rfl,rfl⟩ i
        fin_cases i <;> rfl
    rw [Matrix.of_apply,diag,Matrix.vecMulVec_apply]
    simp only [cond]
    by_cases h : a = b <;> simp [h,f]
  rw [eq]
  exact Matrix.rank_vecMulVec_le f f

private theorem restriction_change (M : Fin 3 → (E × E) → (E × E) → ℚ)
    (eq : ∀ a : Fin 3 → E × E, diag 2 (E × E) a =
      ∑ x : Fin 3 → E × E, wire 2 E x * ∏ p, M p (a p) (x p))
    (a b c : E × E) :
    Triangle.change (Matrix.of (M 0)) (Matrix.of (M 1)) (Matrix.of (M 2)) a b c =
      diag 2 (E × E) ![a,b,c] := by
  rw [Triangle.change_tri,eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wire_tri]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl)

theorem no_single (E : Type) [Fintype E] [DecidableEq E] (hq : 2 ≤ Fintype.card E) :
    ¬ OneStep (I := fun _ : Fin 3 => E × E) (J := fun _ => E × E)
      (diag 2 (E × E)) (wire 2 E) := by
  rintro ⟨M,h⟩
  have full (p : Fin 3) : (Matrix.of (M p)).rank = Fintype.card (E × E) := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    exact (diag_rank_at (m := 2) (by decide) (E × E) p).symm.le.trans
      (OneStep.rank_map (I := fun _ : Fin 3 => E × E) (J := fun _ => E × E)
        _ _ M h p)
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by omega)
  have lo := Triangle.slice_rank _ _ _ (full 0) (full 1) (full 2) (d,d)
  simp only [restriction_change M h] at lo
  exact (by decide : ¬ (2:ℕ) ≤ 1) (hq.trans (lo.trans (small_slice (d,d))))

end Eto.RingNet

#print axioms Eto.RingNet.no_single
