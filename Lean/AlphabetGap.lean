import AlphabetBound
import AlphabetPadded
import AlphabetWitness

/-! # Height separation for one fixed dictionary

The hypotheses for the lower bound on a separating form and the orbit
count are independent of symmetry. The failure at unrestricted height
uses a symmetric separator. This statement concerns the named alphabet
only and does not constrain fresh local maps from the underlying supply.
-/
namespace Eto.Alphabet
open Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section

variable (G : Type) [Fintype G] [DecidableEq G] [Nonempty G]
    {d m B k l bits r limit : ℕ}

omit [DecidableEq G] in
private theorem stable_words (d m k : ℕ) :
    ∃ U : Finset (Fin d → Fin m ⊕ (G × Fin (m+1))),
      U.card ≤ (2*m)^d * (Fintype.card G*(m+1))^k ∧
      (∀ (σ : Equiv.Perm (Fin d)) w, w ∘ σ ∈ U ↔ w ∈ U) ∧
      ∀ (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) (g : Fin d → G),
        s.card ≤ k → padded s j i g ∈ U := by
  obtain ⟨V,cnt,mv⟩ := count_padded G d m k
  let U := V.filter (fun w => ∀ σ : Equiv.Perm (Fin d), w ∘ σ ∈ V)
  have stable (σ : Equiv.Perm (Fin d)) (w) (hw : w ∈ U) : w ∘ σ ∈ U := by
    have h := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨h σ,fun τ => h (τ.trans σ)⟩
  refine ⟨U,(Finset.card_filter_le _ _).trans cnt,?_,?_⟩
  · intro σ w
    refine ⟨fun hw => ?_,stable σ w⟩
    simpa [Function.comp_def] using stable σ.symm _ hw
  intro s j i g hs
  refine Finset.mem_filter.mpr ⟨mv s j i g hs,fun σ => ?_⟩
  have eq : padded s j i g ∘ σ =
      padded (s.image σ.symm) (j ∘ σ) (i ∘ σ) (g ∘ σ) := by
    funext a
    simp [padded,Equiv.symm_apply_eq]
  rw [eq]
  exact mv _ _ _ _ (Finset.card_image_le.trans hs)

theorem bounded_forms (hm : 0 < m) (hb : 1 ≤ B)
    (ht : 2^l * (Fintype.card G * (m+1) * (B+1))^d < B^(m*(k+1)))
    (cost : (2*m)^d * (Fintype.card G*(m+1))^k ≤ 2^(bits*d)) :
    Forms (fun _ => (1:ℤ)) (letter G m B) bits l d := by
  obtain ⟨U,cnt,st,mem⟩ := stable_words G d m k
  refine ⟨U,cnt.trans cost,st,fun f hf hz => ?_⟩
  have h := transfer (G := G) hm hb ht f (by simpa using hf)
    (fun s hs j i g => hz _ (mem s j i g hs))
  simpa only [tpow_apply, Finset.prod_const_one, mul_one] using h

/-- The small-word orbit budget can even be increased for the negative
statement, provided it stays below the displayed obstruction threshold. -/
theorem gap {t : ℕ} (hm : 0 < m) (hb : 2 ≤ B)
    (ht : 2^l * (Fintype.card G * (m+1) * (B+1))^d < B^(m*(k+1)))
    (cost : (2*m)^d * (Fintype.card G*(m+1))^k ≤ 2^(bits*d))
    (hd : d = Fintype.card G * (m+1)) (bd : r*(m+1)+t < d)
    (lo : 2^(bits*d) ≤ limit) (hi : limit < (r+1)^(t+1)) :
    Forms (fun _ => (1:ℤ)) (letter G m B) bits l d ∧
    Detects (fun _ => (1:ℤ)) (letter G m B) d limit (short l) ∧
    ¬ Detects (fun _ => (1:ℤ)) (letter G m B) d limit (fun _ => True) := by
  have forms := bounded_forms G hm (by omega : 1 ≤ B) ht cost
  refine ⟨forms,?_,no_detects G hd hb bd hi⟩
  intro f inv small kill
  exact detects_of_forms (z := letter G m B) id forms f inv small
    (fun w hw => kill w (hw.trans lo))

end
end Eto.Alphabet

#print axioms Eto.Alphabet.bounded_forms
#print axioms Eto.Alphabet.gap
