/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualSystem
import ActualEmpty
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
A price is determined by its restrictions to finite sets of sites.
We use the closedness of the full price predicate, including its transaction
axiom. Approximation by finite retractions is eventually exact at each object.
-/

open Filter Topology
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {P : Type}

private theorem finite_prices {K : Type} [Field K] [Nonempty P]
    (p : Obj K P → ℝ)
    (hp : ∀ (s : Finset P) [Nonempty s],
      IsPrice (fun x => p (Obj.map (Subtype.val : s → P) x))) :
    IsPrice p := by
  classical
  have approximation (s : Finset P) :
      ∃ q : Price K P, ∀ x, x.supp ⊆ (s : Set P) → q x = p x := by
    let a := Classical.arbitrary P
    let t := insert a s
    let _ : Nonempty t := ⟨⟨a,by simp [t]⟩⟩
    let i : t → P := Subtype.val
    let r := Function.invFun i
    let q : Price K t := ⟨_,hp t⟩
    refine ⟨q.pull r,?_⟩
    intro x hx
    change p (Obj.map i (Obj.map r x)) = p x
    rw [Obj.map_map]
    have he : Set.EqOn (i ∘ r) id x.supp :=
      fun b hb => Function.invFun_eq ⟨⟨b,Finset.mem_insert_of_mem (hx hb)⟩,rfl⟩
    rw [Obj.map_congr he,Obj.map_id]
  choose q hq using approximation
  have ht : Tendsto (fun s => (q s : Obj K P → ℝ)) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop x.finite_supp.toFinset] with s hs
    exact hq s x fun _ hb => hs (by simpa using hb)
  exact Price.closed.mem_of_tendsto ht (Eventually.of_forall fun s => (q s).property)

/-- The finite-site equivalence suffices for arbitrary sets of sites.
The empty system is handled by the zero price. -/
theorem price_iff_system
    (h : ∀ {Q : Type} [Finite Q] [Nonempty Q] (q : Obj ℚ Q → ℝ),
      IsPrice q ↔ ModScale q)
    (p : Obj ℚ P → ℝ) : IsPrice p ↔ IsModRates p := by
  constructor
  · intro hp s
    let q : Price ℚ P := ⟨p,hp⟩
    let r := q.pull (Subtype.val : s → P)
    cases isEmpty_or_nonempty s
    · exact Or.inl (fun x => r.empty_sites x)
    · exact (h _).mp r.property
  · intro hp
    cases isEmpty_or_nonempty P
    · rw [(empty_rates_iff p).mp hp]
      exact (0 : Price ℚ P).property
    · exact finite_prices p (fun s _ => (h _).mpr (hp s))

end
end Tensor.Actual
