import SupportPower

/-!
# Signed rows with explicit cost for a family of boundary tests

The approximation can use subexponentially many summands. Each summand
can have any finite number of boundary profiles. The latter number is
retained as a separate factor in the exponential weight bound.
-/

namespace Eto.Overlap
open Filter Eto.Support
open scoped Classical
noncomputable section

variable {D U S : Type} [Fintype D] [Fintype U] [Fintype S]

theorem boundary_rows (H : ℕ) (V : U → S → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], (Fintype.card W : ℝ) ≤ Real.exp ((ε/2)*n) →
      ∀ (M : Type) [Fintype M] (N : W × M → (Fin n → D) → (Fin n → S) → ℤ),
      (∀ j x s, |N j x s| ≤ (2:ℤ)^(H*n)) → ∀ (T : ℕ) (r : (Fin n → U) → ℕ),
      (∑ w, Real.exp (-(δ * r w))) ≤ 1 →
      ∃ (b : (Fin n → D) → (Fin n → D) → ℤ) (l : (Fin n → D) → ℕ),
        (∀ i x, |b i x| ≤ 1) ∧ LinearIndependent ℚ (fun i x => (b i x : ℚ)) ∧
        (∀ i j w, r w < l i → ∑ x, (b i x : ℂ) * imageWord (N j) V w x = 0) ∧
        (∑ i, if l i < T then Real.exp (-(δ * l i)) else 0) ≤
          (Fintype.card M : ℝ) * Real.exp (ε*n) := by
  filter_upwards [power_budget he (Fintype.card D) (Fintype.card S) H
    (Fintype.card U * Fintype.card S)] with n hb W _ hW M _ N hN T r hr
  have bits := count_bits (Fintype.card S) (Fintype.card D) H n
  have hL : 2 * Fintype.card (Fin n → D) * (Fintype.card S^n * 2^(H*n)) + 1 ≤
      2^((Fintype.card D + Fintype.card S + H)*n+2) := by simpa using bits
  obtain ⟨b,l,sg,li,hz,hc⟩ := site_rows N (B := 2^(H*n))
    (fun j x s => by exact_mod_cast hN j x s) V r T hL
  refine ⟨b,l,sg,li,hz,?_⟩
  apply (Kraft.cumulative _ _ _ T hc δ hδ).trans
  apply (mul_le_of_le_one_right (by positivity) hr).trans
  rw [Fintype.card_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb _ hW) (Nat.cast_nonneg (Fintype.card M)))
  exact le_of_eq (by push_cast; ring)

/-- Multiplying each output row of the local map by a sign mask does
not change the required height. All masks are tested by the same basis. -/
theorem masked_rows (H : ℕ) (V : U → S → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], (Fintype.card W : ℝ) ≤ Real.exp ((ε/2)*n) →
      ∀ (M : Type) [Fintype M] (N : W → (Fin n → D) → (Fin n → S) → ℤ),
      (∀ j x s, |N j x s| ≤ (2:ℤ)^(H*n)) →
      ∀ m : M → (Fin n → D) → ℤ, (∀ a x, |m a x| ≤ 1) →
      ∀ (T : ℕ) (r : (Fin n → U) → ℕ), (∑ w, Real.exp (-(δ * r w))) ≤ 1 →
      ∃ (b : (Fin n → D) → (Fin n → D) → ℤ) (l : (Fin n → D) → ℕ),
        (∀ i x, |b i x| ≤ 1) ∧ LinearIndependent ℚ (fun i x => (b i x : ℚ)) ∧
        (∀ i j a w, r w < l i →
          ∑ x, (b i x : ℂ) * (m a x : ℂ) * imageWord (N j) V w x = 0) ∧
        (∑ i, if l i < T then Real.exp (-(δ * l i)) else 0) ≤
          (Fintype.card M : ℝ) * Real.exp (ε*n) := by
  filter_upwards [boundary_rows (D := D) H V δ hδ he] with n h W _ hW M _ N hN m hm T r hr
  let J (p : W × M) (x : Fin n → D) (s : Fin n → S) := m p.2 x * N p.1 x s
  have hj (p x s) : |J p x s| ≤ (2:ℤ)^(H*n) := by
    unfold J
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm _ _)).trans (hN _ _ _)
  obtain ⟨b,l,sg,li,hz,hc⟩ := h W hW M J hj T r hr
  refine ⟨b,l,sg,li,?_,hc⟩
  intro i j a w hw
  simpa only [imageWord,J,Int.cast_mul,mul_assoc,Finset.mul_sum] using hz i (j,a) w hw

/-- An arbitrary boundary label partitions the output words. The same row
annihilates each level set separately, at a cost of one factor per label. -/
theorem tagged_rows (H : ℕ) (V : U → S → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], (Fintype.card W : ℝ) ≤ Real.exp ((ε/2)*n) →
      ∀ (M : Type) [Fintype M] (N : W → (Fin n → D) → (Fin n → S) → ℤ),
      (∀ j x s, |N j x s| ≤ (2:ℤ)^(H*n)) →
      ∀ (tag : (Fin n → D) → M) (T : ℕ) (r : (Fin n → U) → ℕ),
      (∑ w, Real.exp (-(δ * r w))) ≤ 1 →
      ∃ (b : (Fin n → D) → (Fin n → D) → ℤ) (l : (Fin n → D) → ℕ),
        (∀ i x, |b i x| ≤ 1) ∧ LinearIndependent ℚ (fun i x => (b i x : ℚ)) ∧
        (∀ i j a w, r w < l i →
          ∑ x with tag x = a, (b i x : ℂ) * imageWord (N j) V w x = 0) ∧
        (∑ i, if l i < T then Real.exp (-(δ * l i)) else 0) ≤
          (Fintype.card M : ℝ) * Real.exp (ε*n) := by
  filter_upwards [masked_rows (D := D) H V δ hδ he] with n h W _ hW M _ N hN tag T r hr
  let m (a : M) (x : Fin n → D) : ℤ := if tag x = a then 1 else 0
  have hm (a x) : |m a x| ≤ 1 := by unfold m; split <;> simp
  obtain ⟨b,l,sg,li,hz,hc⟩ := h W hW M N hN m hm T r hr
  refine ⟨b,l,sg,li,?_,hc⟩
  intro i j a w hw
  simpa only [m,apply_ite Int.cast,Int.cast_one,Int.cast_zero,mul_ite,mul_zero,
    mul_one,ite_mul,zero_mul,Finset.sum_filter] using hz i j a w hw

end
end Eto.Overlap
