import ExactDef

open Filter NumberField Real Finset Discrete MulAction
open scoped Pointwise
namespace Tensor.Bare
open TensorClass Partitions Scaling Arrays
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P Ω α : Type}
local notation "T" => TensorClass Z P

private lemma compose {X Y U : T} (h : (X,0) ≼ {(Y,0)}) (g : (Y,0) ≼ {(U,0)}) :
    (X,0) ≼ {(U,0)} := h.trans (by simpa)

private lemma lower {X Y : T} (h : X ≤ Y) :
    (X,0) ≼ {(Y,0)} := isAsympRestriction_of_le h le_rfl

private lemma add_right {X Y : T} (h : (X,0) ≼ {(Y,0)}) (U : T) :
    (X+U,0) ≼ {(Y+U,0)} := by simpa using h.add_right (U,0)

variable [Fintype P] [Fintype Ω] [Fintype α]

/-- Split the tensor power by histograms of the labels on a single leg.
Each histogram contributes one mask, times one integral coefficient.
The count is polynomial for a fixed local alphabet. -/
theorem diagonal (p : P) (κ : Partitions P Ω) (μ : Ω → Z) (a : Ω → α) (f : α → Z)
    (knows : ∀ s t, κ p s t → a s = a t) :
    (classOf κ (fun s => f (a s) * μ s),0) ≼ {(classOf κ μ,0)} := by
  classical
  refine .of_polynomial (by simp) (Fintype.card α) fun k => ?_
  let types := univ.image (rearrangements : (Fin k → α) → _)
  let E (n : Set (Fin k → α)) (s : Fin k → Ω) := rearrangements (a ∘ s) = n
  let ν (s : Fin k → Ω) := ∏ l, μ (s l)
  let mask (n : Set (Fin k → α)) (s : Fin k → Ω) := if E n s then ν s else 0
  let parts := Partitions.pi fun _ : Fin k => κ
  have few : #types ≤ (k + 1) ^ Fintype.card α := card_image_le_of_smul orbit_smul
  have repr (n : ↥types) : ∃ ω : Fin k → α, rearrangements ω = n.val := by
    obtain ⟨ω,_,hω⟩ := mem_image.mp n.property
    exact ⟨ω,hω⟩
  choose ω hω using repr
  let c (n : ↥types) := ∏ l, f (ω n l)
  let part (n : Set (Fin k → α)) (s : Fin k → Ω) :=
    if E n s then ∏ l, f (a (s l)) * μ (s l) else 0
  have split : (fun s : Fin k → Ω => ∏ l, f (a (s l)) * μ (s l)) =
      ∑ n : ↥types, c n • mask n.val := by
    have heq (n : ↥types) : c n • mask n.val = part n.val := by
      funext s
      simp only [part, mask, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      by_cases he : E n.val s
      · rw [ite_eq_left he, ite_eq_left he]
        have he' : rearrangements (a ∘ s) = rearrangements (ω n) := he.trans (hω n).symm
        have hp : ∏ l, f (a (s l)) = c n :=
          rearrangements.prod_comp (w₀ := ω n) ⟨a ∘ s, orbit_eq_iff.mp he'⟩ f
        rw [hp]
      rw [ite_eq_right he, ite_eq_right he, mul_zero]
    simp only [heq]
    rw [← sum_subtype types (fun _ => Iff.rfl) part]
    funext s
    simp [part, E, types]
  rw [Set.nsmul_singleton, Prod.smul_mk, Prod.smul_mk, smul_zero, ← classOf_pow,
    ← classOf_pow, split]
  refine ImagesInHull.sum_smul (c := c) (ν := fun n => mask n.val) ?_ ?_
  · rw [card_univ, Fintype.card_coe]
    grw [few, ← le_exp_log]
  intro n _
  have known : parts p ≤ Setoid.ker (E n.val) := by
    intro s t hst
    have e : a ∘ s = a ∘ t := funext fun l => knows _ _ (hst l)
    exact congrArg (fun z => rearrangements z = n.val) e
  refine ⟨_,rfl,(IsSimulatedBy.ite (v := p) (μ := ν) known).classOf_le,?_⟩
  simp only [zero_add, sub_zero]
  refine le_trans ?_ (Real.one_le_exp (log_natCast_nonneg _))
  exact_mod_cast (Valuation.one_apply_le_one (Γ₀ := NNReal) (c n))

omit [Fintype P] in
private lemma product_unit {X : α → T} (h : ∀ i, (X i,0) ≼ {0}) :
    (∑ i, X i,0) ≼ {0} := by
  classical
  suffices ∀ s : Finset α, (∑ i ∈ s, X i,0) ≼ {0} from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact isAsympRestriction_of_le le_rfl le_rfl
  | @insert i s hi ih =>
    rw [sum_insert hi]
    simpa using (h i).add ih

variable [DecidableEq P]

private theorem all_ones (I : P → Type) [∀ p, Fintype (I p)] :
    (classOf (legs I) (1 : (∀ p, I p) → Z),0) ≼ {0} := by
  let κ (p : P) : Partitions P (I p) := Partitions.single (I p) p
  let ν (p : P) : I p → Z := 1
  have finer : Partitions.pi κ ≤ legs I := by
    intro p s t h
    exact push_apply.mp (h p) () rfl
  apply isAsympRestriction_mono _ (IsSimulatedBy.of_le (μ := 1) finer).classOf_le
    (le_refl (0:ℝ)) (q := (classOf (Partitions.pi κ) (1 : (∀ p, I p) → Z),0))
  have e : (1 : (∀ p, I p) → Z) = fun s => ∏ p, ν p (s p) := by simp [ν, Pi.one_def]
  rw [e, classOf_pi]
  exact product_unit fun p => single_isAsympRestriction_scalar_one (by simp [ν]) p

variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

theorem restrict_integral {n : ℕ} {u : Words I n → Z} {v : Words J n → Z}
    (M : ∀ p, (Fin n → I p) → (Fin n → J p) → Z)
    (eq : ∀ a, u a = ∑ s : Words J n,
      (∏ p, M p (fun i => a i p) (fun i => s i p)) * v s) :
    (classOf (layout I n) u,0) ≼ {(classOf (layout J n) v,0)} := by
  classical
  let κ := (layout I n).prod (layout J n)
  let ν (S : Finset P) (s : Words I n × Words J n) :=
    (∏ p ∈ S, M p (fun i => s.1 i p) (fun i => s.2 i p)) * v s.2
  have bound (S : Finset P) :
      (classOf κ (ν S),0) ≼ {(classOf (layout J n) v,0)} := by
    induction S using Finset.induction_on with
    | empty =>
      have e : ν ∅ = kron (1 : Words I n → Z) v := by
        funext s
        simp [ν,kron]
      rw [e, classOf_prod]
      have h : (classOf (layout I n) (1 : Words I n → Z),0) ≼ {(0,0)} := by
        have h' := product_unit (fun _ : Fin n => all_ones I)
        rw [← classOf_pi] at h'
        have ones : (1 : Words I n → Z) =
            (fun s => ∏ i, (1 : (∀ p, I p) → Z) (s i)) := by simp [Pi.one_def]
        rw [ones]
        exact h'
      simpa using add_right h (classOf (layout J n) v)
    | @insert p S hp ih =>
      have e : ν (insert p S) =
          fun s => M p (fun i => s.1 i p) (fun i => s.2 i p) * ν S s := by
        funext s
        simp only [ν, prod_insert hp, mul_assoc]
      rw [e]
      exact compose (diagonal p κ (ν S)
        (fun s => ((fun i => s.1 i p), (fun i => s.2 i p)))
        (fun x => M p x.1 x.2) (fun _ _ h => Prod.ext (funext h.1) (funext h.2))) ih
  refine compose (lower ?_) (bound univ)
  refine (IsSimulatedBy.of_sum_fiber (κ := layout I n) (κ' := κ) (μ := u) (ν := ν univ)
    Prod.fst ?_ (fun _ _ _ _ _ h => h.1)).classOf_le
  intro i
  simp [eq, sum_filter, Fintype.sum_prod_type, ν]

omit [Fintype P] [DecidableEq P] in
theorem unscale {c : Z} (hc : c ≠ 0) :
    ((0:T),0) ≼ {(scalar c,0)} := by
  apply (Actual.seed_singleton_iff _ _).mpr
  intro ε he
  refine ⟨0,le_rfl,?_⟩
  intro k W A _ g τ S hS
  refine ⟨Unit,inferInstance,fun _ => (c^k) • S,?_,fun _ => ?_,?_⟩
  · simp; positivity
  · rw [scalar_pow, ← add_zero (scalar _)]
    simp only [smul_zero] at hS
    exact scale_image hS _
  · intro u hv
    simpa [dotProduct_smul,hc] using hv ()

omit [DecidableEq P] in
theorem multiple {b : Z} (p : P) (κ : Partitions P Ω) (μ : Ω → Z) :
    (classOf κ (b • μ),0) ≼ {(classOf κ μ,0)} := by
  exact diagonal p κ μ (fun _ => ()) (fun _ => b) (fun _ _ _ => rfl)

variable [Nonempty P]

/-- For a single block the denominators can be arbitrarily large.
Clear them before tensor powers of that same block are formed. -/
theorem block {n : ℕ} {K : Type} [Fintype K]
    {u : Words I n → Z} {v : Words J n → Z}
    (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℚ)
    (b : K → ℚ)
    (eq : ∀ a, ι (u a) = ∑ j, b j * ∑ s : Words J n,
      (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ι (v s)) :
    (classOf (layout I n) u,0) ≼ {(classOf (layout J n) v + ghz K,0)} := by
  classical
  obtain ⟨e,c,he,hc⟩ := clear_weights b
  obtain ⟨d,A,hd,hA⟩ := clear_weights
    (fun s : K × (Σ p, (Fin n → I p) × (Fin n → J p)) =>
      M s.1 s.2.1 s.2.2.1 s.2.2.2)
  let N (j : K) (p : P) (r : Fin n → I p) (s : Fin n → J p) := A (j,⟨p,r,s⟩)
  have hN (j : K) (p : P) (r : Fin n → I p) (s : Fin n → J p) :
      ι (N j p r s) = ι d * M j p r s := hA (j,⟨p,r,s⟩)
  let term (j : K) (a : Words I n) := ∑ s : Words J n,
      (∏ p, N j p (fun i => a i p) (fun i => s i p)) * v s
  let mult := e * d ^ Fintype.card P
  have scaled : mult • u = ∑ j, c j • term j := by
    funext a
    apply RingOfIntegers.coe_injective
    rw [Finset.sum_apply]
    simp only [mult, term, Pi.smul_apply, smul_eq_mul, map_mul, map_sum,
      map_prod, map_pow, eq, hc, hN, prod_mul_distrib, prod_const, card_univ, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro s _
    ring
  have nod : mult ≠ 0 := mul_ne_zero he (pow_ne_zero _ hd)
  have sub (j : K) : (classOf (layout I n) (c j • term j),0) ≼
      {(classOf (layout J n) v,0)} :=
    compose (multiple (Classical.arbitrary P) _ _) (restrict_integral (N j) (fun _ => rfl))
  have remove : (classOf (layout I n) u,0) ≼ {(classOf (layout I n) (mult • u),0)} := by
    rw [classOf_smul]
    simpa using add_right (unscale nod) (classOf (layout I n) u)
  refine compose remove ?_
  rw [scaled]
  refine (classOf_sum_isAsympRestriction (κ := layout I n)
    (μ := fun j => c j • term j) 0).trans (Set.forall_mem_range.2 fun j => ?_)
  exact add_right (sub j) (ghz K)

end
end Tensor.Bare

namespace Tensor.Arrays
open TensorClass
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

/-- The family of exact rational decompositions supplies fixed blocks
with only a subexponential GHZ cost. -/
theorem ExactQ.blocks {X : (∀ p, I p) → Z} {Y : (∀ p, J p) → Z}
    (h : ExactQ X Y) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K),
      (Fintype.card K : ℝ) ≤ exp (ε * n) ∧
      (n • tensor X,0) ≼ {(n • tensor Y + ghz K,0)} := by
  filter_upwards [h ε he] with n hn
  obtain ⟨K,inst,M,b,cnt,eq⟩ := hn
  refine ⟨K,inst,cnt,?_⟩
  unfold tensor
  rw [← classOf_pow, ← classOf_pow]
  exact Bare.block (u := fun a => ∏ i, X (a i)) (v := fun s => ∏ i, Y (s i))
    M b (by simpa only [map_prod] using eq)

end
end Tensor.Arrays

#print axioms Tensor.Arrays.ExactQ.blocks

