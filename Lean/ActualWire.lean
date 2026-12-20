/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualRaw
import WireExample
import OAI.NumberTheory.Transcendence.TensorRate.Space

/-!
Wire evaluations on the released objects. The native two-index
identity matrix and the shared sample on the two sites are mutually
simulated, including coincident sites and empty alphabets.
-/

open NumberField Real
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout wire)
noncomputable section
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

theorem normalEquiv_edge (F : Paper.Normal P) (p q : P) (A : Type) [Fintype A] :
    (normalEquiv P F).val (Raw.edge ℚ p q A).obj =
      F.val (TensorClass.wire Z p q A) := by
  classical
  have e : wire A ℚ = ι ∘ wire A Z := by
    funext i
    simp [wire]
  rw [Raw.edge,e,normalEquiv_integral,TensorClass.wire,TensorClass.ghz,
    TensorClass.push_classOf_eq]
  have sim := IsSimulatedBy.and_of_injective
    (κ := (⊥ : Partitions (Fin 2) A).push ![p,q])
    (κ' := (Layout.wire p q A).setoid)
    (μ := (1 : A → Z)) (ν := wire A Z) (f := fun a => (a,a))
    (fun _ _ h => (Prod.mk.inj h).1) (by
      rintro ⟨i,j⟩ h
      by_cases he : i = j
      · exact ⟨i,by rw [he]⟩
      · simp [wire,he] at h)
    (fun _ => by simp [wire]) (by
      intro r i j _ _
      rw [Partitions.push_apply]
      change ((r = p → i = j) ∧ (r = q → i = j)) ↔ _
      constructor
      · rintro ⟨hp,hq⟩ k hk
        fin_cases k
        · exact hp hk.symm
        · exact hq hk.symm
      · exact fun h => ⟨fun e => h 0 e.symm,fun e => h 1 e.symm⟩)
  exact le_antisymm (F.val.isAsympMonotone.monotone sim.2.classOf_le)
    (F.val.isAsympMonotone.monotone sim.1.classOf_le)

/-- The native point distance equals the upstream wire distance. -/
theorem normalEquiv_dist (F : Paper.Normal P) (p q : P) :
    (normalEquiv P F).val.d p q = F.val.dist p q := by
  rw [Point.d, Raw.edge_equiv ℚ p q finTwoEquiv, normalEquiv_edge]
  rfl

omit [DecidableEq P] in
/-- For every native modular point, the distance on the two-symbol
wire determines the value on every finite nonempty alphabet. -/
theorem modular_edge (φ : Point ℚ P) (hm : φ.Modular) (p q : P)
    (A : Type) [Fintype A] [Nonempty A] :
    φ (Raw.edge ℚ p q A).obj = exp (φ.d p q * log (Fintype.card A)) := by
  classical
  obtain ⟨F,hF⟩ := (normalEquiv P).surjective ⟨φ,hm⟩
  have eq : (normalEquiv P F).val = φ := congrArg Subtype.val hF
  rw [← eq,normalEquiv_edge,normalEquiv_dist,F.val.apply_wire]

/-- The transferred example fails the four-point condition for tree metrics. -/
theorem non_tree_native_point :
    ∃ φ : Point ℚ (Fin 4), φ.Modular ∧
      max (φ.d 0 1 + φ.d 2 3) (φ.d 0 3 + φ.d 1 2) <
        φ.d 0 2 + φ.d 1 3 := by
  obtain ⟨w,hw,h⟩ := Arrays.non_tree_modular_point
  obtain ⟨F,hF⟩ := (Paper.fullEquiv (Fin 4)).surjective ⟨w,hw⟩
  have e : Arrays.evaluate F.val = w := congrArg Subtype.val hF
  rw [← e] at h
  refine ⟨(normalEquiv _ F).val,(normalEquiv _ F).property,?_⟩
  simpa only [Arrays.price_eq,normalEquiv_dist] using h

end
end Tensor.Actual
