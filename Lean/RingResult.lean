import RingCode
import RingMap
import RingUpper
import Envelope
import ExactChain
import NoSingle

/-! # Exact deletion at the diagonal capacity of every uniform cycle -/
namespace Eto.RingNet
open Eto.Incidence
variable {m : ℕ} {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

/-- One edge label suffices for a singleton demand on a unit cycle. -/
theorem tiny (m : ℕ) (hd : Fintype.card D ≤ 1) (e : E) :
    OneStep (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E) (diag m D) (wire m E) := by
  let : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hd
  refine ⟨fun _ _ v => if (e,e) = v then 1 else 0, ?_⟩
  intro a
  have eq : ∀ i, a i = a 0 := fun i => Subsingleton.elim _ _
  rw [diag,ite_eq_left eq]
  simp only [Fintype.prod_ite_zero,Finset.prod_const_one,← funext_iff]
  simp [wire]

theorem capacity (hm : 0 < m) (hd : Fintype.card D ≤ (Fintype.card E)^2) [Nonempty E] :
    ExactRestriction (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E)
      (diag m D) (wire m E) := by
  by_cases hq : 2 ≤ Fintype.card E
  · exact distill (codes hm D E hq hd)
  have small : Fintype.card E ≤ 1 := by omega
  exact (tiny m (hd.trans (by simpa using Nat.pow_le_pow_left small 2)) (Classical.arbitrary E)).exact_restriction

variable [Nonempty D] [Nonempty E]

theorem iff_capacity (hm : 0 < m) :
    Dyadic (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E)
      (diag m D) (wire m E) ↔ Fintype.card D ≤ (Fintype.card E)^2 :=
  ⟨upper hm D E,fun le => (capacity hm le).dyadic⟩

theorem iff_exact (hm : 0 < m) :
    Dyadic (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E) (diag m D) (wire m E) ↔
    ExactRestriction (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E)
      (diag m D) (wire m E) :=
  ⟨fun h => capacity hm (upper hm D E h),ExactRestriction.dyadic⟩

theorem triangle_strict (hq : 2 ≤ Fintype.card E) :
    Dyadic (I := fun _ : Fin 3 => E × E) (J := fun _ => E × E) (diag 2 (E × E)) (wire 2 E) ∧
    ExactRestriction (I := fun _ : Fin 3 => E × E) (J := fun _ => E × E)
      (diag 2 (E × E)) (wire 2 E) ∧
    ¬ OneStep (I := fun _ : Fin 3 => E × E) (J := fun _ => E × E)
      (diag 2 (E × E)) (wire 2 E) := by
  have he := capacity (D := E × E) (E := E) (m := 2) (by decide)
    (by rw [Fintype.card_prod,sq])
  exact ⟨he.dyadic,he,no_single E hq⟩

variable {I : Fin (m+1) → Type} [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]
    {x : (∀ p,I p) → ℚ}

omit [Nonempty D] in
/-- If the target's ordinary asymptotic rank is achieved on a
singleton, the diagonal capacity decides comparison. -/
theorem efficient (hm : 0 < m) (p : Fin (m+1))
    (rank : Fintype.card D ≤ (flatten {p} x).rank)
    (cost : ExactRestriction (J := fun _ => D) x (diag m D)) :
    Dyadic (J := fun _ => E × E) x (wire m E) ↔
    ExactRestriction (J := fun _ => E × E) x (wire m E) := by
  refine ⟨fun h => cost.trans (capacity hm ?_),ExactRestriction.dyadic⟩
  have b := rank.trans ((flatten_rank_le {p} h).trans
    (singleton_rank_bound (I := fun _ => E × E) (wire m E) p))
  rwa [Fintype.card_prod, ← sq] at b

end Eto.RingNet
