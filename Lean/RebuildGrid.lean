import FreeLeg
import PairExact

/-!
# Reconstructing any demand with one free site

A diagonal scaling and permutation of the output at each of the other
sites can be composed into its local matrix. A single copy gives one
free row at the distinguished site for each of its input letters.
Thus a spanning family indexed by L copies of the original W maps
and all free input letters costs only L times the size of W.
-/

noncomputable section

namespace Eto.FreeLeg
open Filter

variable {P W : Type} [Fintype P] [DecidableEq P] {I J : P → Type}

/-- Tensor power written with a word at each site. -/
def powGrid (y : (∀ q, J q) → ℚ) (n : ℕ) (a : ∀ q, Fin n → J q) : ℚ :=
  ∏ i, y (fun q => a q i)

variable [∀ q, Fintype (J q)] [Fintype W]

/-- The scaled and permuted partial rows span all functions on the complementary grid. -/
def ScaledFull (p : P) (y : (∀ q, J q) → ℚ) (M : W → ∀ q, I q → J q → ℚ)
    (L : ℕ) : Prop :=
  ∃ (d : Fin L → ∀ q : {i // i ≠ p}, I q.val → ℚ)
    (σ : Fin L → ∀ q : {i // i ≠ p}, Equiv.Perm (I q.val)),
    ∀ v : Rest p I → ℚ, ∃ c : Fin L × W × J p → ℚ, ∀ a,
      v a = ∑ s : Fin L × W × J p,
        c s * ((∏ q, d s.1 q (a q)) * partialRow p y M s.2.1 s.2.2 (fun q => σ s.1 q (a q)))

/-- Scale and permute each output before entry evaluation, ignoring the p-site. -/
def scaledMaps (p : P) (M : W → ∀ q, I q → J q → ℚ) {L : ℕ}
    (d : Fin L → ∀ q : {i // i ≠ p}, I q.val → ℚ)
    (σ : Fin L → ∀ q : {i // i ≠ p}, Equiv.Perm (I q.val))
    (s : Fin L × W) (q : P) (i : I q) (j : J q) : ℚ :=
  if h : q ≠ p then
    d s.1 ⟨q,h⟩ i * M s.2 q (σ s.1 ⟨q,h⟩ i) j
  else M s.2 q i j

omit [Fintype W] in
theorem partial_scaled (p : P) (y : (∀ q, J q) → ℚ) (M : W → ∀ q, I q → J q → ℚ)
    {L : ℕ} (d : Fin L → ∀ q : {i // i ≠ p}, I q.val → ℚ)
    (σ : Fin L → ∀ q : {i // i ≠ p}, Equiv.Perm (I q.val))
    (s : Fin L × W) (j : J p) (a : Rest p I) :
    partialRow p y (scaledMaps p M d σ) s j a =
      (∏ q, d s.1 q (a q)) * partialRow p y M s.2 j (fun q => σ s.1 q (a q)) := by
  unfold partialRow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm (∏ q, d s.1 q (a q)), ← Finset.prod_mul_distrib]
  exact congrArg (slice p y j b * ·) (Finset.prod_congr rfl fun q _ => by
    rw [scaledMaps, dite_eq_left q.property])

theorem rebuild_scaled (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (M : W → ∀ q, I q → J q → ℚ) (L : ℕ) (h : ScaledFull p y M L) :
    ∃ N : Fin L × W → ∀ q, I q → J q → ℚ,
      ∀ a, x a = ∑ w, ∑ b, y b * ∏ q, N w q (a q) (b q) := by
  obtain ⟨d,σ,span⟩ := h
  have rebuild : Rebuild p x y (scaledMaps p M d σ) := by
    apply (iff_span p x y _).mpr
    intro i
    obtain ⟨c,hc⟩ := span (slice p x i)
    let e := Equiv.prodAssoc (Fin L) W (J p)
    refine ⟨c ∘ e, fun a => ?_⟩
    rw [hc]
    symm
    refine Fintype.sum_equiv e _ _ fun s => ?_
    rw [partial_scaled]
    rfl
  obtain ⟨F,hF⟩ := rebuild
  exact ⟨fun w => Function.update (scaledMaps p M d σ w) p (F w), hF⟩

/-- Express the same reconstruction at a fixed power in word coordinates. -/
theorem rebuild_power (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    {n : ℕ} (M : W → KMatrix ℚ I J n) (L : ℕ) (h : ScaledFull p (powGrid y n) M L) :
    ∃ N : Fin L × W → KMatrix ℚ I J n,
      ∀ a : Words I n, (∏ i, x (a i)) =
        ∑ w, ∑ b : Words J n,
          (∏ q, N w q (fun i => a i q) (fun i => b i q)) * ∏ i, y (b i) := by
  obtain ⟨N,hN⟩ := rebuild_scaled p (powGrid x n) (powGrid y n) M L h
  refine ⟨N, fun a => (hN (fun q i => a i q)).trans ?_⟩
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Fintype.sum_equiv (Equiv.piComm (fun (q : P) (_ : Fin n) => J q)) _ _ fun b => ?_
  rw [mul_comm]
  rfl

/-- Subexponential cost of spanning all slices gives exact restriction for every demand. -/
theorem exact_scaled (p : P) (x : (∀ q, I q) → ℚ) (y : (∀ q, J q) → ℚ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (W : Type) (_ : Fintype W) (M : W → KMatrix ℚ I J n) (L : ℕ),
        ((L * Fintype.card W : ℕ) : ℝ) ≤ Real.exp (ε*n) ∧ ScaledFull p (powGrid y n) M L) :
    ExactRestriction x y := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨W,fw,M,L,bound,sp⟩ := hn
  obtain ⟨N,eq⟩ := rebuild_power p x y M L sp
  refine ⟨Fin L × W,inferInstance,N,?_,eq⟩
  rwa [Fintype.card_prod, Fintype.card_fin]

end Eto.FreeLeg

#print axioms Eto.FreeLeg.partial_scaled
#print axioms Eto.FreeLeg.rebuild_scaled
#print axioms Eto.FreeLeg.rebuild_power
#print axioms Eto.FreeLeg.exact_scaled
