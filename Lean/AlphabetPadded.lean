import AlphabetBase
import OrbitTest

/-! Count words with up to k coordinate spikes by recording their
positions, a chain index at each position, and at most k spike labels. -/

namespace Eto.Alphabet
open Eto.Trains
open scoped Classical
variable {G : Type} {d m k : ℕ}

def padded (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) (g : Fin d → G) :
    Fin d → Fin m ⊕ (G × Fin (m+1)) :=
  fun a => if a ∈ s then .inr (g a,i a) else .inl (j a)

variable [Fintype G] [Nonempty G]

theorem count_padded (G : Type) [Fintype G] [Nonempty G] (d m k : ℕ) :
    ∃ U : Finset (Fin d → Fin m ⊕ (G × Fin (m+1))),
      U.card ≤ (2*m)^d * (Fintype.card G*(m+1))^k ∧
      ∀ (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) (g : Fin d → G),
        s.card ≤ k → padded s j i g ∈ U := by
  let pos (s : Finset (Fin d)) (h : s.card ≤ k) : ↥s ↪ Fin k :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))
  let Code := Finset (Fin d) × (Fin d → Fin m) × (Fin k → G × Fin (m+1))
  let decode (c : Code) (a : Fin d) : Fin m ⊕ (G × Fin (m+1)) :=
    if h : c.1.card ≤ k ∧ a ∈ c.1 then .inr (c.2.2 (pos c.1 h.1 ⟨a,h.2⟩))
    else .inl (c.2.1 a)
  refine ⟨Finset.univ.image decode,Finset.card_image_le.trans ?_,?_⟩
  · simp [Code,mul_pow,mul_assoc]
  intro s j i g hs
  let b := Function.extend (pos s hs) (fun a : ↥s => (g a.val,i a.val))
    (fun _ => (Classical.arbitrary G,0))
  refine Finset.mem_image.mpr ⟨(s,j,b),Finset.mem_univ _,?_⟩
  funext a
  by_cases h : a ∈ s
  · simp only [decode,dite_eq_left (And.intro hs h),b,padded]
    rw [(pos s hs).injective.extend_apply,ite_eq_left h]
  · simp only [decode,dite_eq_right (show ¬ (s.card ≤ k ∧ a ∈ s) from fun e => h e.2),
      padded, ite_eq_right h]

private theorem orbit_repr {A : Type} {w z : Fin d → A} (h : z ∈ orbit w) :
    ∃ σ : Equiv.Perm (Fin d), w ∘ σ = z := by
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨σ,rfl⟩

theorem orbit_padded (s : Finset (Fin d)) (j : Fin d → Fin m)
    (i : Fin d → Fin (m+1)) (g : Fin d → G) (hs : s.card ≤ k) :
    (orbit (padded s j i g)).card ≤ (2*m)^d * (Fintype.card G*(m+1))^k := by
  obtain ⟨U,sz,mem⟩ := count_padded G d m k
  apply le_trans _ sz
  apply Finset.card_le_card
  intro z hz
  obtain ⟨σ,rfl⟩ := orbit_repr hz
  have eq : padded s j i g ∘ σ =
      padded (s.image σ.symm) (j ∘ σ) (i ∘ σ) (g ∘ σ) := by
    funext a
    simp [padded,Equiv.symm_apply_eq]
  rw [eq]
  exact mem _ _ _ _ (Finset.card_image_le.trans hs)

end Eto.Alphabet

#print axioms Eto.Alphabet.count_padded
#print axioms Eto.Alphabet.orbit_padded
