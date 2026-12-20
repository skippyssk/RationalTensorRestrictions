import SmallLetters
import PacketSpan

/-! Choose at most four-to-the-degree-many packets before the test row
and keep only distinct orderings inside each packet. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {d q r k : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem value_move {X W : Type} (z : W → X → ℤ)
    (w : Fin d → W) (x : Fin d → X) (σ : Equiv.Perm (Fin d)) :
    value z w (x ∘ σ) = value z (w ∘ σ.symm) x := by
  simpa [Function.comp_def] using value_perm z (w ∘ σ.symm) x σ

theorem word_family {a b l : ℕ} (rpos : 0 < r) (qbig : (b+2)*2*r ≤ q)
    (dpos : 0 < d) (size : degree I q ≤ d) (sz : d ≤ 2^(b*q))
    (rate : l + b*q*d ≤ a*q*d)
    (pass : ∀ g : GroupAt P d → ℤ,
      Witness t u q (2^(q/((b+2)*2*r))) (d/((b+2)*2*r)) g →
        ∃ σ, (2 : ℤ)^(a*q*d) < |g σ|) :
    ∃ (V : Type) (_ : Fintype V) (w : V → Fin d → SiteMatrices I J q),
      Fintype.card V ≤ 4^d * 2^(q/r*d) ∧ (∀ i, Tiny (w i)) ∧
      ∀ f : (Fin d → Words I q) → ℤ, (∀ x, |f x| ≤ 2^l) →
        (∀ i, ∑ x, f x * value (contract u) (w i) x = 0) →
        ∑ x, f x * tpow (tpow t q) d x = 0 := by
  let s := (b+2)*2*r
  let R := {w : Fin d → SiteMatrices I J q //
    Sparse w (2^(q/s)) (d/s) ∧ Tiny w}
  let v (w : R) := value (contract u) w.val
  obtain ⟨B,count,go⟩ := compressed_perms v size
  let V := Σ w : ↥B, ↥(orbit w.val.val)
  let w (i : V) := i.2.val
  refine ⟨V,inferInstance,w,?_,?_,?_⟩
  · rw [Fintype.card_sigma]
    have card (z : ↥B) : Fintype.card ↥(orbit z.val.val) ≤ 2^(q/r*d) := by
      rw [Fintype.card_coe]
      obtain ⟨S,sc,ex⟩ := z.val.property.1
      exact (many_of_cover z.val.val (by positivity) dpos S sc ex).trans
        (many_budget rpos qbig sz)
    exact (sum_le_sum (s := univ) (fun z _ => card z)).trans (by
      rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
      exact Nat.mul_le_mul_right _ count)
  · exact fun i => tiny_orbit i.1.val.property.2 i.2.property
  · intro f hf kill
    have step : ∀ i, ∑ x, symmSum f x * v i x = 0 := by
      apply go
      intro i hi σ
      simp only [v,value_move]
      exact kill ⟨⟨i,hi⟩, ⟨i.val ∘ σ.symm, rotate (mem_orbit i.val) σ.symm⟩⟩
    have bd : ∀ x, |symmSum f x| ≤ 2^(a*q*d) :=
      fun x => (symmSum_bound f hf sz x).trans (pow_le_pow_right₀ (by norm_num) rate)
    refine symmSum_cancel f _ ?_ (tiny_detect pass (symmSum f) bd
      (fun z hz small => step ⟨z,hz,small⟩))
    intro x σ
    exact Equiv.prod_comp σ (fun i => tpow t q (x i))

end
end Eto.PermTest
#print axioms Eto.PermTest.word_family
