/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualHome

/-!
Evaluation of an arbitrary-site price on the released raw layouts.
The finite support of the layout is the only finiteness needed on sites.
-/

open NumberField Real
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout)
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P X : Type}

theorem layout_support [Finite X] (L : Layout P X) :
    Partitions.HasFiniteSupport L.setoid := by
  refine ⟨Filter.eventually_cofinite.mpr (L.finite_supp.subset ?_)⟩
  intro p hp
  by_contra h
  exact hp (fun x y => L.rel_of_notMem h x y)

attribute [local instance] layout_support

private theorem push_class {Q : Type} [Fintype X]
    (f : Q → P) (M : Layout Q X) (t : X → ℚ) :
    TensorClass.push f (classOf M.setoid t) = classOf (M.map f).setoid t := by
  rw [TensorClass.push_classOf_eq]
  refine classOf_congr (Equiv.refl _) (fun _ => rfl) ?_
  intro p x y
  rw [map_setoid]
  rfl

private theorem nonempty_raw [Nonempty P] {F : Functional Z P}
    {p : Obj ℚ P → ℝ} (hp : Compatible F p)
    [Fintype X] (L : Layout P X) (t : X → ℚ) :
    p (Raw.of L t).obj = logb 2 (Scaling.extend F (classOf L.setoid t)) := by
  classical
  let a := Classical.arbitrary P
  let s := insert a L.supp
  have hs : s.Nonempty := Set.insert_nonempty ..
  let _ : Nonempty s := hs.to_subtype
  let _ : Fintype s := (L.finite_supp.insert a).fintype
  obtain ⟨M,e⟩ := layout_on L s hs (Set.subset_insert _ _)
  have ho : (Raw.of L t).obj = Obj.map (Subtype.val : s → P) (Raw.of M t).obj := by
    rw [← Raw.map_obj,e]
  rw [ho,← hp,scaleEquiv_raw,extend_comap,push_class]
  exact congrArg (fun L => logb 2 (Scaling.extend F (classOf L.setoid t))) e.symm

private theorem empty_raw [IsEmpty P] (F : Functional Z P)
    (p : Price ℚ P) [Fintype X] (L : Layout P X) (t : X → ℚ) :
    p (Raw.of L t).obj = logb 2 (Scaling.extend F (classOf L.setoid t)) := by
  classical
  obtain ⟨d,u,hd,hu⟩ := Scaling.clear_weights t
  have ne : ι d ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hd
  rw [p.empty_sites,Scaling.extend_of_clearing F L.setoid t u ne hu,empty_value]
  split <;> simp

attribute [local instance] siteTopology

/-- The price of any rational tensor in its native layout is the base-two
logarithm of the extended functional on its sample partitions. -/
theorem price_raw (F : Functional Z P) [Fintype X] (L : Layout P X) (t : X → ℚ) :
    (priceHomeomorph P F) (Raw.of L t).obj =
      logb 2 (Scaling.extend F (classOf L.setoid t)) := by
  cases isEmpty_or_nonempty P
  · exact empty_raw F (priceHomeomorph P F) L t
  · exact nonempty_raw (F := F) (p := priceHomeomorph P F)
      (fun f x => (price_test F f x).symm) L t

/-- All integral layouts, with arbitrary ambient sites. -/
theorem price_integral (F : Functional Z P) [Fintype X] (L : Layout P X) (t : X → Z) :
    (priceHomeomorph P F) (Raw.of L (ι ∘ t)).obj = logb 2 (F (classOf L.setoid t)) := by
  rw [price_raw]
  exact congrArg (logb 2) (Scaling.extend_map F (classOf L.setoid t))

/-- All changes of sites commute with the price homeomorphism. -/
theorem price_natural {Q : Type} (F : Functional Z P) (f : Q → P) (x : Obj ℚ Q) :
    (priceHomeomorph Q (F.comap f)) x = (priceHomeomorph P F) (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let _ := Fintype.ofFinite r.X
  rw [← Raw.map_obj]
  change (priceHomeomorph Q (F.comap f)) (Raw.of r.lay r.val).obj =
    (priceHomeomorph P F) (Raw.of (r.lay.map f) r.val).obj
  rw [price_raw,price_raw,
    extend_comap,push_class]

theorem price_pull {Q : Type} (F : Functional Z P) (f : Q → P) :
    priceHomeomorph Q (F.comap f) = (priceHomeomorph P F).pull f :=
  Price.ext fun x => price_natural F f x

end
end Tensor.Actual
