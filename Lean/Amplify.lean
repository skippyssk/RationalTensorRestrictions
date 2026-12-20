import Echelon
import GridCover
import FreeLeg

/-! # Amplify a large slice space using local permutations and scalings

A space of dimension ≥ N/L on an N-point finite grid spans every row
after L(h+1) product transformations, provided N ≤ 2^h. Each product
uses a permutation followed by nonzero rational diagonal scalings.
-/

namespace Eto.Rebuild
open Finset

variable {A W T : Type} [Fintype A] [Fintype W]

private theorem kill_span (R : W → A → ℚ) (x : A → ℚ) (g : Equiv.Perm A)
    (kill : ∀ j, ∑ b, x b * R j (g b) = 0)
    (v : A → ℚ) (hv : v ∈ Submodule.span ℚ (Set.range R)) :
    ∑ b, x b * v (g b) = 0 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  rw [← hc]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [mul_left_comm _ (c j), ← Finset.mul_sum, kill j, mul_zero]

/-- The same scale suffices for all permutations and all dual test vectors. -/
theorem span_of_cover [Fintype T] (R : W → A → ℚ) (w : A → ℕ) (S : Finset A)
    (lead : ∀ a ∈ S, Leads (Submodule.span ℚ (Set.range R)) w a)
    (g : T → Equiv.Perm A) (cover : ∀ a, ∃ i, g i a ∈ S) :
    ∃ z : ℚ, 0 < z ∧ ∀ v : A → ℚ, ∃ c : T × W → ℚ, ∀ a,
      v a = ∑ s : T × W, c s * (z^(w (g s.1 a)) * R s.2 (g s.1 a)) := by
  classical
  choose y hy using fun s : S => lead s.val s.property
  let z : ℚ := 1 + ∑ s : S, ∑ b, |y s b|
  have bound (s : S) : 1 + ∑ b, |y s b| ≤ z :=
    add_le_add_right (single_le_sum (f := fun i => ∑ b, |y i b|)
      (fun _ _ => by positivity) (mem_univ s)) _
  refine ⟨z, by unfold z; positivity, fun v => ?_⟩
  apply (FreeLeg.integral_test_iff v
    (fun s : T × W => fun a => z^(w (g s.1 a)) * R s.2 (g s.1 a))).mp
  intro e he
  let x : A → ℚ := fun a => e a
  suffices x = 0 by change ∑ a, x a * v a = 0; simp [this]
  by_contra h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => |x i|) ⟨b,mem_univ _⟩
  have nz : x a ≠ 0 :=
    abs_pos.mp ((abs_pos.mpr hb).trans_le (ha b (mem_univ _)))
  obtain ⟨i,hi⟩ := cover a
  let s : S := ⟨g i a, hi⟩
  have large : 1 + ∑ b, |y s (g i b)| ≤ z := by
    rw [Equiv.sum_comp (g i) (fun b => |y s b|)]
    exact bound s
  apply leading_detect x (fun b => y s (g i b)) (fun b => w (g i b)) a z large
    (fun b => ha b (mem_univ b)) nz (hy s).2.1
    (fun b hb' hba => (hy s).2.2 (g i b) hb' ((g i).injective.ne hba))
  simp only [← mul_assoc]
  apply kill_span R (fun b => x b * z^(w (g i b))) (g i) _ (y s) (hy s).1
  intro j
  simpa only [x, mul_assoc] using he (i,j)

/-- The dimensions and number of sites are arbitrary. No change of basis
that mixes the sites is used. -/
theorem amplify {P : Type} [Fintype P] [DecidableEq P]
    {I : P → Type} [∀ q, Fintype (I q)] [∀ q, Nonempty (I q)]
    (R : W → (∀ q, I q) → ℚ) {L h : ℕ}
    (size : Fintype.card (∀ q, I q) ≤ 2^h)
    (rank : Fintype.card (∀ q, I q) ≤ L * (Matrix.of R).rank) :
    ∃ (d : Fin (L*(h+1)) → ∀ q, I q → ℚ)
      (σ : Fin (L*(h+1)) → ∀ q, Equiv.Perm (I q)),
    ∀ v : (∀ q, I q) → ℚ, ∃ c : Fin (L*(h+1)) × W → ℚ, ∀ a,
      v a = ∑ s : Fin (L*(h+1)) × W,
        c s * ((∏ q, d s.1 q (a q)) * R s.2 (fun q => σ s.1 q (a q))) := by
  obtain ⟨w,hw⟩ := product_weights I
  let weight := fun a : (∀ q, I q) => ∑ q, w q (a q)
  obtain ⟨S,hS,lead⟩ := lead_count R weight hw
  obtain ⟨σ,hσ⟩ := product_cover S size (rank.trans (Nat.mul_le_mul_left L hS))
  let g := fun i => Equiv.piCongrRight (σ i)
  obtain ⟨z,_,full⟩ := span_of_cover R weight S lead g hσ
  refine ⟨fun i q b => z^(w q (σ i q b)), σ, fun v => ?_⟩
  obtain ⟨c,hc⟩ := full v
  refine ⟨c,fun a => ?_⟩
  simp only [Finset.prod_pow_eq_pow_sum]
  exact hc a

end Eto.Rebuild

#print axioms Eto.Rebuild.span_of_cover
#print axioms Eto.Rebuild.amplify
