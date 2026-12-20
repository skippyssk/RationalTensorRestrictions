import OrbitTest

/-!
# Orbit size from a small alphabet with exceptions

Encode each reordered word by the set of exceptional positions, one
ordinary letter code per position, and at most k source indices for the
exceptional letters. The ambient alphabet need not be finite.
-/

namespace Eto.Trains
open scoped Classical

theorem many_of_cover {W : Type} {d : ℕ} (w : Fin d → W) {r k : ℕ}
    (hr : 0 < r) (hd : 0 < d) (s : Finset W) (hs : s.card ≤ r)
    (ex : (Finset.univ.filter (fun i => w i ∉ s)).card ≤ k) :
    (orbit w).card ≤ 2^d * r^d * d^k := by
  obtain ⟨letter⟩ : Nonempty (↥s ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  have slots (B : Finset (Fin d)) (h : B.card ≤ k) : Nonempty (↥B ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let pos (B : Finset (Fin d)) (h : B.card ≤ k) := Classical.choice (slots B h)
  let read := Function.extend letter (fun x : ↥s => x.val) (fun _ => w ⟨0,hd⟩)
  let Code := Finset (Fin d) × (Fin d → Fin r) × (Fin k → Fin d)
  let decode (c : Code) (i : Fin d) : W :=
    if h : c.1.card ≤ k ∧ i ∈ c.1 then w (c.2.2 (pos c.1 h.1 ⟨i,h.2⟩))
    else read (c.2.1 i)
  have cover : orbit w ⊆ Finset.univ.image decode := by
    intro z hz
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    let B := Finset.univ.filter (fun i => w (σ i) ∉ s)
    have small : B.card ≤ k := by
      refine le_trans (Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn) ex
      exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    let a (i : Fin d) : Fin r :=
      if h : w (σ i) ∈ s then letter ⟨w (σ i),h⟩ else ⟨0,hr⟩
    let b := Function.extend (pos B small) (fun t : ↥B => σ t.val) (fun _ => ⟨0,hd⟩)
    refine Finset.mem_image.mpr ⟨(B,a,b),Finset.mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ B
    · simp only [decode,dite_eq_left (And.intro small hi),b,Function.comp_apply]
      rw [(pos B small).injective.extend_apply]
    · have good : w (σ i) ∈ s := by simpa [B] using hi
      simp only [decode,dite_eq_right (show ¬ (B.card ≤ k ∧ i ∈ B) from fun h => hi h.2),
        a,dite_eq_left good,read,Function.comp_apply]
      rw [letter.injective.extend_apply]
  apply (Finset.card_le_card cover).trans
  apply Finset.card_image_le.trans
  simp [Code,mul_assoc]

end Eto.Trains

#print axioms Eto.Trains.many_of_cover
