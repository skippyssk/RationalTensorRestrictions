import Assemble
import Supply
import Converse
import OAI.NumberTheory.RankCircuits.Modular.Calculus

/-!
# The seed-respecting comparison
Over rational tensors after clearing denominators, one common partition,
integral local maps, and a common dyadic denominator suffice.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
namespace Eto
variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
variable {t : X → ℤ} {u : Y → ℤ}

private def nilPalette (L : Layout S X) (M : Layout S Y) (u : Y → ℤ) (q : ℕ) :
    Palette L M u q :=
  ⟨Empty, Empty.elim, fun i => i.elim⟩

theorem zero_blocked (L : Layout S X) (M : Layout S Y) (u : Y → ℤ) :
    Blocked L 0 M u := by
  intro c R b _ _ _
  obtain ⟨q,hq,hd⟩ := EtoB2.exists_common b 0
  refine ⟨q,0,hq,nilPalette L M u q,nilPalette L M u,fun i => (show Empty from i).elim,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro σ hσ
  obtain ⟨N,r,e,hr,he,hs⟩ := EtoB2.regroup hq hd σ hσ
  refine ⟨N,r,e,hr,he,hs,Empty,inferInstance,Empty.elim,Empty.elim,0,Empty.elim,
    by simp,by simp,fun i => i.elim,fun x => ?_⟩
  have heq : tpow (fun _ : X => (0:ℚ)) n x = 0 := by
    change (∏ _ : Fin n, (0:ℚ)) = 0
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow hn.ne']
  simp only [Pi.zero_apply,Int.cast_zero,heq,Fintype.sum_empty,sub_zero]
  exact Error.zero

variable [Finite X] [Finite Y] [Finite S] [Nonempty S]

omit [Nonempty S] in
theorem comparison_blocked
    (h : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ))) :
    Blocked L t M u := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  by_cases ht : t = 0
  · subst t
    exact zero_blocked L M u
  exact of_nonzero (supply_ne_zero h ht) h

theorem comparison_iff_blocked :
    Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)) ↔ Blocked L t M u :=
  ⟨comparison_blocked,Blocked.comparison⟩

/-- Any fixed integral representatives obtained by independent nonzero
rational scalings give the same blocked test. -/
theorem cleared_iff {x : X → ℚ} {y : Y → ℚ} {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j) :
    Comparison L x M y ↔ Blocked L t M u := by
  rw [← comparison_iff_blocked, ← funext hx, ← funext hy]
  exact ⟨fun h => (Comparison.scalar L x a).trans (h.trans (Comparison.unscale M y hb)),
    fun h => (Comparison.unscale L x ha).trans (h.trans (Comparison.scalar M y b))⟩

def RationalBlocked (L : Layout S X) (x : X → ℚ) (M : Layout S Y) (y : Y → ℚ) : Prop :=
  ∃ (a b : ℕ) (t : X → ℤ) (u : Y → ℤ), 0 < a ∧ 0 < b ∧
    (∀ i, x i * a = t i) ∧ (∀ j, y j * b = u j) ∧ Blocked L t M u

theorem rational_iff (L : Layout S X) (x : X → ℚ) (M : Layout S Y) (y : Y → ℚ) :
    Comparison L x M y ↔ RationalBlocked L x M y := by
  constructor
  · intro h
    obtain ⟨a,ha,f⟩ := Whole.clear x
    obtain ⟨b,hb,g⟩ := Whole.clear y
    choose t ht using f
    choose u hu using g
    exact ⟨a,b,t,u,ha,hb,ht,hu,(cleared_iff (by positivity) (by positivity) ht hu).mp h⟩
  · rintro ⟨a,b,t,u,ha,hb,hx,hy,h⟩
    exact (cleared_iff (by positivity) (by positivity) hx hy).mpr h

end Eto
