import FullBase
import PairExact

/-!
# Exact rational restrictions give common binary masks

The box indicators adapt Tensor.Bridge.maps_of_image in Envelope.lean.
The canonical power and the passage to local rows follow
Tensor.Arrays.exactQ_of_singleton in ExactForward.lean. Here we retain
the literal zero and one entries and push an arbitrary integral test
onto the canonical representative before applying the detector.
-/
namespace Eto
open Filter Real NumberField Finset
open Tensor Tensor.Arrays Tensor.TensorClass Tensor.Partitions
open OAI.NumberTheory.Transcendence.Tensor (tpow tpow_apply)
open scoped Classical
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P]

private theorem box_masks {Θ U : Type} [Fintype Θ] (σ : Partitions P Θ) (ν : Θ → Z)
    (V : (P → U) → Z) (mem : V ∈ (classOf σ ν).images (Forward.proj P U)) :
    ∃ M : P → U → Θ → ℤ, (∀ p i s, M p i s = 0 ∨ M p i s = 1) ∧
      (∀ p i s t, σ p s t → M p i s = M p i t) ∧
      ∀ a, V a = ∑ s, (∏ p, (M p (a p) s : Z)) * ν s := by
  obtain ⟨E,box,rfl⟩ := mem
  let F (p : P) (i : U) (s : Θ) := ∃ x ∈ E, i = x.1 p ∧ σ p s x.2
  refine ⟨fun p i s => if F p i s then 1 else 0,?_,?_,?_⟩
  · intro p i s
    by_cases h : F p i s <;> simp [h]
  · intro p i s t hst
    have heq : F p i s ↔ F p i t :=
      exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨(σ p).trans ((σ p).symm hst), (σ p).trans hst⟩
    simp only [heq]
  · intro a
    simp only [fibreSum_apply,sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : (a,s) ∈ E ↔ ∀ p, F p (a p) s := Forward.boxTest_iff box _
    by_cases m : (a,s) ∈ E
    · simp [m,e.mp m]
    · obtain ⟨p,hp⟩ := not_forall.mp (mt e.mpr m)
      rw [ite_eq_right m, prod_eq_zero (mem_univ p) (by simp [hp]),zero_mul]

variable [DecidableEq P] [Nonempty P] {I J : P → Type}
    [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem fullMasks_of_exact {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : ExactRestriction (fun a => (t a : ℚ)) (fun b => (u b : ℚ))) :
    FullMasks t u := by
  let X := fun a => (t a : Z)
  let Y := fun b => (u b : Z)
  have hs : (tensor X,(0:ℝ)) ≼ {(tensor Y,0)} := by
    rw [singleton_iff_exact,exact_iff_ordinary]
    have ex : ι ∘ X = fun a => (t a : ℚ) := funext fun _ => map_intCast _ _
    have ey : ι ∘ Y = fun b => (u b : ℚ) := funext fun _ => map_intCast _ _
    rw [ex,ey]
    exact h
  intro ε he
  obtain ⟨D,_,H⟩ := (Actual.seed_singleton_iff _ _).mp hs (ε/2) (by positivity)
  have large : ∀ᶠ n : ℕ in atTop, D < ε/2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε/2)).eventually
      (eventually_gt_atTop _)
  filter_upwards [large] with n hn
  let V := Forward.canonical (layout I n) (fun s => ∏ i, X (s i))
  obtain ⟨W,inst,R,cnt,mem,det⟩ := H n id (Forward.proj P (Words I n)) V (by
    unfold tensor
    rw [TensorClass.push_id, ← classOf_pow]
    exact Forward.canonical_mem ..)
  have row (w : W) := box_masks (layout J n) (fun s => ∏ i, Y (s i)) (R w) (by
    have hw := mem w
    unfold tensor at hw
    rw [TensorClass.push_id, ← classOf_pow] at hw
    exact hw)
  choose M bit vis eq using row
  let A (w : W) : SiteMatrices I J n := fun p r s =>
    M w p (Forward.repr (layout I n) (fillRow p r) p) (fillRow p s)
  refine ⟨W,inst,A,cnt.trans (exp_le_exp.mpr (by linarith)),fun _ _ _ _ => bit _ _ _ _,?_⟩
  have img (w : W) (a : Words I n) :
      R w (Forward.repr (layout I n) a) = (contract u (A w) a : Z) := by
    rw [eq,contract,Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Int.cast_mul,Int.cast_prod,Int.cast_prod,mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold A
    rw [Forward.repr_eq (fill_eq p a)]
    exact congrArg (fun z : ℤ => (z : Z)) (vis _ _ _ _ _ (fill_eq p s)).symm
  have target (a : Words I n) :
      V (Forward.repr (layout I n) a) = ((tpow t n a : ℤ) : Z) := by
    rw [tpow_apply,Int.cast_prod]
    exact exact_entry X a
  intro e zero
  let φ (z : P → Words I n) := ∑ a, if Forward.repr (layout I n) a = z then (e a : Z) else 0
  have pull (f : (P → Words I n) → Z) :
      φ ⬝ᵥ f = ∑ a, (e a : Z) * f (Forward.repr (layout I n) a) := by
    simp only [dotProduct,φ,sum_mul]
    rw [Finset.sum_comm]
    simp
  have van (w : W) : φ ⬝ᵥ R w = 0 := by
    rw [pull]
    simp only [img]
    exact_mod_cast zero w
  have res := det φ van
  rw [pull] at res
  simp only [target] at res
  simpa only [map_sum,map_mul,map_intCast,map_zero,Int.cast_id] using
    congrArg Rat.ringOfIntegersEquiv res

end
end Eto
