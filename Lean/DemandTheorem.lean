import SelectCompression
import Amplify
import Concise
import ExactChain

/-!
# Removing the log-cost-one alternative for demands with a full central site

The supply is arbitrary. A single compression is used at each exponent.
All central matrices can be discarded and the leaf maps recombined.
-/
namespace Eto.Rebuild
open Filter Eto.FreeLeg Eto.Incidence Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
variable {P : Type} [Fintype P] [DecidableEq P]
    {I J K : P → Type} [∀ q,Fintype (I q)] [∀ q,Fintype (J q)] [∀ q,Fintype (K q)]
    {x : (∀ q,I q) → ℚ} {y : (∀ q,J q) → ℚ}
    [∀ q, Nonempty (I q)]

/-- The free central matrix may be replaced even if the original
compression mapped every output at that site to zero. -/
theorem rebuild (p : P) (x : (∀ q,I q) → ℚ) (y : (∀ q,J q) → ℚ)
    {n L h : ℕ} (M : SiteMatrices I J n)
    (size : Fintype.card (Rest p (Grid I n)) ≤ 2^h)
    (rank : Fintype.card (Rest p (Grid I n)) ≤ L * leafRank p y M) :
    ∃ N : Fin (L*(h+1)) × Unit → KMatrix ℚ I J n,
      ∀ a : Words I n, (∏ i, x (a i)) =
        ∑ w, ∑ b : Words J n,
          (∏ q, N w q (fun i => a i q) (fun i => b i q)) * ∏ i, y (b i) := by
  let A := castMasks (fun _ : Unit => M)
  exact rebuild_power p x y A _ (amplify (freeRows p y A) size rank)

theorem DenseCompression.exact {p : P} (h : DenseCompression p I y)
    (x : (∀ q,I q) → ℚ) : ExactRestriction x y := by
  apply exact_scaled p
  intro ε he
  let d := Fintype.card (Rest p I)
  filter_upwards [h (ε/2) (half_pos he),power_budget he d 0 0 0] with n hn budget
  obtain ⟨M,L,_,cost,rank⟩ := hn
  let A := castMasks (fun _ : Unit => M)
  refine ⟨Unit,inferInstance,A,L*(d*n+1),?_,amplify (freeRows p y A) (rest_size p I n) rank⟩
  simp only [Nat.add_zero,pow_zero,Nat.mul_one] at budget
  rw [Fintype.card_unit,Nat.mul_one]
  exact le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left L
    (Nat.add_le_add_left (by decide : 1 ≤ 2) _))) (budget L cost)

variable [∀ q, Nonempty (J q)]

theorem dense_iff (p : P) (full : Hub.Full p x) :
    Dyadic x y ↔ DenseCompression p I y := by
  let : Nonempty P := ⟨p⟩
  exact ⟨compression p full,fun h => (h.exact x).dyadic⟩

theorem demand_iff (p : P) (full : Hub.Full p x) :
    Dyadic x y ↔ ExactRestriction x y := by
  let : Nonempty P := ⟨p⟩
  exact ⟨fun h => (compression p full h).exact x, ExactRestriction.dyadic⟩

omit [∀ q, Nonempty (I q)] [∀ q, Nonempty (J q)] in
theorem restrict_left [Nonempty P] {z : (∀ q,K q) → ℚ}
    (hx : OneStep z x) (h : Dyadic x y) : Dyadic z y := by
  have below := (rational_order x y).mpr
    (compareQ_iff_comparison.mpr (dyadic_iff_comparison.mp h))
  exact dyadic_iff_comparison.mpr (compareQ_iff_comparison.mp
    ((rational_order z y).mp (below_res below hx.obj_res (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.refl _))))

/-- Intrinsic version independent of the local alphabets. -/
theorem intrinsic (p : P)
    (full : (flatten {p} x).rank = ∏ q : {i // i ≠ p}, (flatten {q.val} x).rank) :
    Dyadic x y ↔ ExactRestriction x y := by
  let : Nonempty P := ⟨p⟩
  refine ⟨fun h => ?_,ExactRestriction.dyadic⟩
  by_cases nz : ∃ a, x a ≠ 0
  · let : ∀ q, Nonempty (Core x q) := core_nonempty x nz
    obtain ⟨d,xd,dx,fd⟩ := concise_full x p full
    exact xd.exact_restriction.trans ((demand_iff p fd).mp (restrict_left dx h))
  · push Not at nz
    have o : OneStep x y := by
      refine ⟨fun _ _ _ => 0,fun a => ?_⟩
      rw [nz]
      symm
      exact Finset.sum_eq_zero fun b _ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ p) rfl,mul_zero]
    exact o.exact_restriction

end Eto.Rebuild
#print axioms Eto.Rebuild.rebuild
#print axioms Eto.Rebuild.dense_iff
#print axioms Eto.Rebuild.intrinsic

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto Eto.Incidence
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

theorem full_demand_iff {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ q,Fintype (I q)] [∀ q,Fintype (J q)]
    [∀ q,Nonempty (I q)] [∀ q,Nonempty (J q)] (p : P)
    (X : (∀ q,I q) → Z) (Y : (∀ q,J q) → Z)
    (full : (flatten {p} (ι ∘ X)).rank =
      ∏ q : {i // i ≠ p}, (flatten {q.val} (ι ∘ X)).rank) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} := by
  refine ⟨fun h => ?_,fun h => h.mono (Set.subset_insert _ _)⟩
  have d : Dyadic (ι ∘ X) (ι ∘ Y) := dyadic_iff_comparison.mpr
    (compareQ_iff_comparison.mp ((rational_order _ _).mp ((seed_order X Y).mpr h)))
  rw [singleton_iff_exact,exact_iff_ordinary]
  exact (Rebuild.intrinsic p full).mp d
end Tensor.Arrays
#print axioms Tensor.Arrays.full_demand_iff
