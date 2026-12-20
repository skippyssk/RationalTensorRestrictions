import PatchCost
import RankTransfer

/-! # Signed tests pay the rank budget for missing slices

For a fixed three-site array, testing only signs bounds the rank of
every target slice by the maximum contracted supply rank times the list
length and a logarithmic factor. All missing directions can therefore be
rebuilt without making a separate asymptotic choice for each slice.
-/

namespace Eto.Rebuild
noncomputable section

variable {D E F X Y Z W : Type} [Fintype D] [Fintype E] [Fintype F]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

theorem stack_rank (R : W → Matrix D E ℚ) {b : ℕ} (h : ∀ w, (R w).rank ≤ b) :
    (Matrix.of fun i : W × D => R i.1 i.2).rank ≤ Fintype.card W * b := by
  classical
  have fits (w : W) : (R w).rank ≤ (1 : Matrix (Fin b) (Fin b) ℚ).rank := by
    rw [Matrix.rank_one,Fintype.card_fin]
    exact h w
  choose A B hAB using fun w => factor (R w) 1 (fits w)
  let L : Matrix (W × D) (W × Fin b) ℚ :=
    Matrix.of fun i j => if j.1 = i.1 then A i.1 i.2 j.2 else 0
  let H : Matrix (W × Fin b) E ℚ := Matrix.of fun j => B j.1 j.2
  have eq : (Matrix.of fun i : W × D => R i.1 i.2) = L * H := by
    ext i e
    have hw := hAB i.1
    rw [Matrix.mul_one] at hw
    simp only [Matrix.of_apply, ← hw, L,H,Matrix.mul_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul]
    rw [Fintype.sum_eq_single i.1]
    · simp
    · intro w hw'
      simp [hw']
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans_eq
    (by rw [Fintype.card_prod,Fintype.card_fin]))

omit [Fintype F] [Fintype D] in
theorem image_rank (u : X → Y → Z → ℚ) (A : D → X → ℚ) (B : E → Y → ℚ)
    (C : F → Z → ℚ) (f : F) :
    (Matrix.of fun d e => image u A B C d e f).rank ≤ (slice u (C f)).rank := by
  have eq : (Matrix.of fun d e => image u A B C d e f) =
      Matrix.of A * slice u (C f) * (Matrix.of B).transpose := by
    ext d e
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, slice,
      image, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The signed test of one list can be used for every target slice.
We require only that the original rational images have the displayed
integral values. The result is independent of the sizes of the new maps. -/
theorem rank_payment (u : X → Y → Z → ℚ)
    (A : W → D → X → ℚ) (B : W → E → Y → ℚ) (C : W → F → Z → ℚ)
    (t : F → Matrix D E ℚ) (R : W → F → D → E → ℤ)
    (val : ∀ w f d e, (R w f d e : ℚ) = image u (A w) (B w) (C w) d e f)
    {H L : ℕ} (bound : ∀ w f d e, |R w f d e| ≤ (H : ℤ))
    (bits : 2 * Fintype.card E * H + 1 ≤ 2^L)
    (tests : ∀ x : F → D → E → ℤ, (∀ f d e, |x f d e| ≤ 1) →
      (∀ w, ∑ f, ∑ d, ∑ e, x f d e * R w f d e = 0) →
      ∑ f, ∑ d, ∑ e, (x f d e : ℚ) * t f d e = 0) :
    ∃ a : F → Z → ℚ, ∀ f, (t f).rank ≤ (L * Fintype.card W) * (slice u (a f)).rank := by
  classical
  let cost (f : F) (j : Option W) := (slice u (j.elim 0 (fun w => C w f))).rank
  choose idx _ maxrank using fun f => Finset.exists_max_image Finset.univ (cost f)
    Finset.univ_nonempty
  refine ⟨fun f => (idx f).elim 0 (fun w => C w f), fun f => ?_⟩
  let out (w : W) : Matrix D E ℚ := Matrix.of fun d e => (R w f d e : ℚ)
  have r (w : W) : (out w).rank ≤ cost f (idx f) := by
    apply le_trans _ (maxrank f (some w) (Finset.mem_univ _))
    simp only [out, val]
    exact image_rank u (A w) (B w) (C w) f
  rw [Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left L (stack_rank out r))
  apply rankTransfer (fun i : W × D => R i.1 f i.2) (t f)
    (fun i => bound i.1 f i.2) bits
  intro x hx hz d
  let z (f' : F) (d' : D) (e : E) := if f' = f then if d' = d then x e else 0 else 0
  have small (f' d' e) : |z f' d' e| ≤ 1 := by
    unfold z
    split_ifs <;> simp [hx]
  have kill (w : W) : ∑ f', ∑ d', ∑ e, z f' d' e * R w f' d' e = 0 := by
    rw [Fintype.sum_eq_single f]
    · rw [Fintype.sum_eq_single d]
      · simpa [z] using hz (w,d)
      · intro d' ne
        simp [z,ne]
    · intro f' ne
      simp [z,ne]
  have ht := tests z small kill
  rw [Fintype.sum_eq_single f] at ht
  · rw [Fintype.sum_eq_single d] at ht
    · simpa [z] using ht
    · intro d' ne
      simp [z,ne]
  · intro f' ne
    simp [z,ne]

/-- The number of extra images is L times the original count times
the dimension defect. Only one signed-test family is used. -/
theorem repair_signed (u : X → Y → Z → ℚ)
    (A : W → D → X → ℚ) (B : W → E → Y → ℚ) (C : W → F → Z → ℚ)
    (t : F → Matrix D E ℚ) (R : W → F → D → E → ℤ)
    (val : ∀ w f d e, (R w f d e : ℚ) = image u (A w) (B w) (C w) d e f)
    {H L : ℕ} (bound : ∀ w f d e, |R w f d e| ≤ (H : ℤ))
    (bits : 2 * Fintype.card E * H + 1 ≤ 2^L)
    (tests : ∀ x : F → D → E → ℤ, (∀ f d e, |x f d e| ≤ 1) →
      (∀ w, ∑ f, ∑ d, ∑ e, x f d e * R w f d e = 0) →
      ∑ f, ∑ d, ∑ e, (x f d e : ℚ) * t f d e = 0) :
    ∃ (T : Type) (_ : Fintype T) (A' : T → D → X → ℚ) (B' : T → E → Y → ℚ)
      (C' : T → F → Z → ℚ),
      Fintype.card T = Fintype.card W + defect (columns u A B) t * (L * Fintype.card W) ∧
      ∀ d e f, t f d e = ∑ w, image u (A' w) (B' w) (C' w) d e f := by
  obtain ⟨a,ha⟩ := rank_payment u A B C t R val bound bits tests
  exact repair u A B t a ha

end
end Eto.Rebuild

#print axioms Eto.Rebuild.stack_rank
#print axioms Eto.Rebuild.image_rank
#print axioms Eto.Rebuild.rank_payment
#print axioms Eto.Rebuild.repair_signed
