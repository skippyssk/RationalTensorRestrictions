import CycleTransfer
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Rigidity for cyclically glued arithmetic progressions -/
namespace Eto.RingNet

/-- Two successive progressions meet at the successor's index. The wrap
from the final index back to zero gives a mean identity for the steps. -/
theorem rigid {m h : ℕ} (hm : 0 < m) (a y : Fin (m+1) → Fin h → ℤ)
    (same : ∀ i, ∑ j, (y i j)^2 = ∑ j, (y 0 j)^2)
    (glue : ∀ i, let k := finRotate (m+1) i
                  ∀ j, a i j + (k.val:ℤ)*y i j = a k j + (k.val:ℤ)*y k j) :
    ∀ i, a i = a 0 ∧ y i = y 0 := by
  have next (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have avg : (∑ i : Fin m, y i.castSucc) = Fintype.card (Fin m) • y (Fin.last m) := by
    funext j
    let z (i : Fin (m+1)) := a i j + (i.val:ℤ)*y i j
    have diff (i : Fin (m+1)) :
        z (finRotate (m+1) i) - z i =
          (((finRotate (m+1) i).val:ℤ) - (i.val:ℤ))*y i j := by
      unfold z
      rw [← glue i j]
      ring
    have total : ∑ i, (z (finRotate (m+1) i) - z i) = 0 := by
      rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self]
    simp_rw [diff] at total
    rw [Fin.sum_univ_castSucc] at total
    simp only [next,finRotate_last,Fin.val_succ,Fin.val_castSucc,Fin.val_last,
      Fin.val_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_sub_cancel_left,
      one_mul,zero_sub,neg_mul,← sub_eq_add_neg] at total
    rw [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul,Fintype.card_fin]
    exact sub_eq_zero.mp total
  have equal := Eto.Cycle.mean_rigid_ring (fun i : Fin m => y i.castSucc) (y (Fin.last m))
    (fun i => (same i.castSucc).trans (same (Fin.last m)).symm) avg
  have step (i : Fin (m+1)) : y i = y 0 := by
    have first : y 0 = y (Fin.last m) := equal ⟨0,hm⟩
    exact (Fin.lastCases (motive := fun k => y k = y (Fin.last m)) rfl equal i).trans first.symm
  have start (i : Fin (m+1)) : a i = a 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      funext j
      have e := glue i.castSucc j
      rw [next,step i.castSucc,step i.succ,ih] at e
      exact (add_right_cancel e).symm
  exact fun i => ⟨start i,step i⟩

end Eto.RingNet
