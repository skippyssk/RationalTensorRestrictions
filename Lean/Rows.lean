import Monomial
import Flag

/-!
# Applying a signed flag at one site

The same output basis works at every threshold. For each threshold its
number of low labels is controlled by the number of low input labels,
the number of maps and a polynomial factor.
-/
namespace Eto.Support
noncomputable section
open scoped Classical

variable {W D A U : Type} [Fintype W] [Fintype D] [Fintype A] [Fintype U] {n : ℕ}

theorem site_rows (N : W → D → (Fin n → A) → ℤ) {B : ℕ}
    (hN : ∀ j x s, |N j x s| ≤ (B : ℤ))
    (V : U → A → ℂ) (r : (Fin n → U) → ℕ) (T : ℕ)
    {L : ℕ} (hL : 2 * Fintype.card D * (Fintype.card A ^ n * B) + 1 ≤ 2 ^ L) :
    ∃ (b : D → D → ℤ) (l : D → ℕ),
      (∀ i x, |b i x| ≤ 1) ∧ LinearIndependent ℚ (fun i x => (b i x : ℚ)) ∧
      (∀ i j w, r w < l i →
        ∑ x, (b i x : ℂ) * imageWord (N j) V w x = 0) ∧
      ∀ t ≤ T, Fintype.card {i // l i < t} ≤
        (Fintype.card W * (n+1)^(Fintype.card U * Fintype.card A) * L) *
          Fintype.card {w // r w < t} := by
  classical
  let good := fun (t : ℕ) (v : D → ℤ) =>
    ∀ j w, r w < t → ∑ x, (v x : ℂ) * imageWord (N j) V w x = 0
  obtain ⟨b,l,hf⟩ := Cube.flag T good (fun _ _ _ h => False.elim ((Nat.not_lt_zero _) h))
    (fun _ _ le _ h j w hw => h j w (hw.trans_le le))
  refine ⟨b,l,hf.1,hf.2.1,fun i => (hf.2.2.1 i).2,?_⟩
  intro t ht
  choose f bound eq using fun j w => short_columns (N j) (hN j) V w
  let R := W × Hist U A n × {w // r w < t}
  let G : R → D → ℤ := fun z => f z.1 z.2.2.val z.2.1
  have forces (v : D → ℤ) (_ : ∀ i, |v i| ≤ 1) (h : ∀ z, ∑ i, G z i * v i = 0) :
      good t v := by
    intro j w hw
    simp only [eq j w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have aux : ∑ x, (f j w m x : ℂ) * (v x : ℂ) = 0 := by
      exact_mod_cast h (j,m,⟨w,hw⟩)
    simp_rw [mul_left_comm (v _ : ℂ) (monomial V m), mul_comm (v _ : ℂ)]
    rw [← Finset.mul_sum,aux,mul_zero]
  apply (Cube.flag_count hf ht G (fun z x => bound _ _ _ x) hL forces).trans
  simp only [R,Fintype.card_prod,card_hist]
  exact le_of_eq (by ring)

end
end Eto.Support
