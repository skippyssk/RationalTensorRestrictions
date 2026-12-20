import WordFamily
import TailFamily
import Digits

/-! A bounded permutation criterion produces simultaneous binary witnesses
with explicit costs at an entire length, including any prescribed suffix. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {d q r k : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem perm_masks {a b l : ℕ} (rpos : 0 < r) (qbig : (b+2)*2*r ≤ q)
    (dpos : 0 < d) (size : degree I q ≤ d) (sz : d ≤ 2^(b*q))
    (rate : l + b*q*d ≤ a*q*d)
    (pass : ∀ g : GroupAt P d → ℤ,
      Witness t u q (2^(q/((b+2)*2*r))) (d/((b+2)*2*r)) g →
        ∃ σ, (2 : ℤ)^(a*q*d) < |g σ|) :
    Family t u (d*q) l (4^d * 2^(q/r*d) * (b*q*d+1)^Fintype.card P) := by
  obtain ⟨V,fV,w,count,tiny,det⟩ := word_family rpos qbig dpos size sz rate pass
  choose B binary exactB using
    (fun i => binary_expand u (paste (w i)) (paste_tiny _ (tiny i) sz))
  refine ⟨V × (P → Fin (b*q*d+1)),inferInstance,fun v => B v.1 v.2,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ count
  · intro v
    exact binary _ _
  · intro e he hz
    let g := group d q (∀ p,I p)
    let f (z : Fin d → Words I q) := e (g.symm z)
    have test (i : V) : ∑ z, f z * value (contract u) (w i) z = 0 := by
      rw [← Equiv.sum_comp g]
      have h (x : Words I (d*q)) : f (g x) = e x := by simp [f]
      simp only [h,show ∀ x, value (contract u) (w i) (g x) = contract u (paste (w i)) x
        from paste_eq u (w i)]
      exact exactB i e (fun j => hz (i,j))
    have good := det f (fun x => he _) test
    rw [← Equiv.sum_comp g] at good
    have tg (x : Words I (d*q)) : tpow (tpow t q) d (g x) = tpow t (d*q) x := grouped t x
    simpa only [f,Equiv.symm_apply_apply,tg] using good

end
end Eto.PermTest
#print axioms Eto.PermTest.perm_masks
