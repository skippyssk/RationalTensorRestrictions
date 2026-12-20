import HubRead
import NativePair
import FullColumns
import Tucker

/-!
# A full column flattening gives exact deletion for arbitrary targets

A demand may have correlations involving every site. The supply has a
central site whose rows span the entire space of all other sites.
-/
namespace Eto.Hub
open Eto.Incidence
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}

def Full (c : P) (y : (∀ p,J p) → ℚ) :=
  (flatten {c} y).rank = Fintype.card (Leaves c J)

def Fits (c : P) (x : (∀ p,I p) → ℚ) (J : P → Type) [∀ p,Fintype (J p)] :=
  ∀ p, p ≠ c → (flatten {p} x).rank ≤ Fintype.card (J p)

abbrev Frame (c : P) (I J : P → Type) (p : P) := if p = c then I p else J p

instance frameFinite (c : P) (p : P) : Fintype (Frame c I J p) := by
  unfold Frame
  split <;> infer_instance

theorem build (c : P) (full : Full c y) (fit : Fits c x J) : OneStep x y := by
  have e (p : P) (h : p ≠ c) : Frame c I J p ≃ J p :=
    Equiv.cast (ite_eq_right h)
  have bound (p : P) : (flatten {p} x).rank ≤ Fintype.card (Frame c I J p) := by
    by_cases hp : p = c
    · let e' : Frame c I J p ≃ I p := Equiv.cast (ite_eq_left hp)
      exact (singleton_rank_bound x p).trans_eq (Fintype.card_congr e').symm
    exact (fit p hp).trans_eq (Fintype.card_congr (e p hp)).symm
  obtain ⟨A,d,hx⟩ := tucker (K := Frame c I J) x bound
  obtain ⟨L,hy⟩ := full_columns (flatten {c} y) full
  exact realize c x y e L hy A d hx

theorem necessary (c : P) (h : Dyadic x y) : Fits c x J :=
  fun p _ => (flatten_rank_le {p} h).trans (singleton_rank_bound y p)

theorem one (c : P) (full : Full c y) (h : Dyadic x y) : OneStep x y :=
  build c full (necessary c h)

theorem iff_fits (c : P) (full : Full c y) : Dyadic x y ↔ Fits c x J := by
  let : Nonempty P := ⟨c⟩
  exact ⟨necessary c,fun h => (build c full h).dyadic⟩

theorem iff_one (c : P) (full : Full c y) : Dyadic x y ↔ OneStep x y := by
  let : Nonempty P := ⟨c⟩
  exact ⟨one c full,OneStep.dyadic⟩

theorem exact_of_full (c : P) (full : Full c y) (h : Dyadic x y) :
    ExactRestriction x y := (one c full h).exact_restriction

/-- Every tensor with a central site which can label the other sites
bijectively in the indicated coordinates has the full-column property. -/
theorem canonical (c : P) (y : (∀ p,J p) → ℚ)
    (e : Leaves c J ≃ J c)
    (hy : ∀ b, y b = if e (rest c b) = b c then 1 else 0) : Full c y := by
  let L : Matrix (Leaves c J) (Label J {c}) ℚ :=
    Matrix.of fun a r => if row c J r = e a then 1 else 0
  have prod : L * flatten {c} y = 1 := by
    ext a b
    rw [Matrix.mul_apply, ← Equiv.sum_comp (row c J).symm]
    simp only [L, Matrix.of_apply,Equiv.apply_symm_apply,ite_mul,one_mul,zero_mul,
      Fintype.sum_ite_eq',Matrix.one_apply]
    let x := (split c J).symm ((row c J).symm (e a),b)
    have eq : split c J x = ((row c J).symm (e a),b) := Equiv.apply_symm_apply _ _
    have er : rest c x = b := congrArg Prod.snd eq
    have el : (fun p : ↥({c} : Finset P) => x p.val) = (row c J).symm (e a) := congrArg Prod.fst eq
    have ec : x c = e a := (congrArg (row c J) el).trans (Equiv.apply_symm_apply _ _)
    rw [← el,← er]
    change flatten {c} y (fun p => x p.val) (fun p => x p.val) = _
    rw [flatten_entry,hy x,ec]
    simp [eq_comm]
  unfold Full
  apply le_antisymm (Matrix.rank_le_card_width _)
  have le := Matrix.rank_mul_le_right L (flatten {c} y)
  rwa [prod,Matrix.rank_one] at le

end
end Eto.Hub

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

theorem hub_iff {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] (c : P)
    (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) (full : Eto.Hub.Full c (ι ∘ Y)) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} := by
  refine ⟨fun h => ?_,fun a => a.mono (Set.subset_insert _ _)⟩
  have d := Eto.dyadic_iff_comparison.mpr
    (compareQ_iff_comparison.mp ((rational_order _ _).mp ((seed_order X Y).mpr h)))
  exact from_one X Y (Eto.Hub.one c full d)

end Tensor.Arrays
