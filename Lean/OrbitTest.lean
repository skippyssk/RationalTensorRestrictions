import TrainResult

/-!
# Symmetric tests allowing completely fresh local maps for each test

Only one word is requested after a test is given. Its price counts
distinct orderings. There is no common list in this condition.
-/
namespace Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section
open scoped Classical
variable {A X W : Type} {d : ℕ}

def orbit (w : Fin d → A) : Finset (Fin d → A) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin d) => w ∘ σ)

theorem mem_orbit (w : Fin d → A) : w ∈ orbit w :=
  Finset.mem_image.mpr ⟨Equiv.refl _, Finset.mem_univ _,rfl⟩

theorem rotate {w z : Fin d → A} (hz : z ∈ orbit w) (σ : Equiv.Perm (Fin d)) :
    z ∘ σ ∈ orbit w := by
  obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨σ.trans τ,Finset.mem_univ _,rfl⟩

theorem small_orbit (M : W → A) {U : Finset (Fin d → W)}
    (stable : ∀ (σ : Equiv.Perm (Fin d)) u, u ∘ σ ∈ U ↔ u ∈ U)
    {w : Fin d → W} (hw : w ∈ U) :
    (orbit (M ∘ w)).card ≤ U.card := by
  apply le_trans _ (Finset.card_image_le (s := U) (f := fun w => M ∘ w))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨w ∘ σ,(stable σ w).mpr hw,rfl⟩

def value (z : A → X → ℤ) (w : Fin d → A) :=
  sequence (fun i => z (w i))

def packet (z : A → X → ℤ) (w : Fin d → A) (x : Fin d → X) : ℚ :=
  ∑ u ∈ orbit w, (value z u x : ℚ)

theorem value_perm (z : A → X → ℤ) (w : Fin d → A) (x : Fin d → X)
    (σ : Equiv.Perm (Fin d)) :
    value z (w ∘ σ) (x ∘ σ) = value z w x :=
  Equiv.prod_comp σ (fun i => z (w i) (x i))

theorem packet_perm (z : A → X → ℤ) (w : Fin d → A) (x : Fin d → X)
    (σ : Equiv.Perm (Fin d)) :
    packet z w (x ∘ σ) = packet z w x := by
  symm
  refine Finset.sum_bij' (fun u _ => u ∘ σ) (fun u _ => u ∘ σ.symm)
    (fun _ h => rotate h σ) (fun _ h => rotate h σ.symm) ?_ ?_ ?_
  · intro u _
    funext i
    simp
  · intro u _
    funext i
    simp
  · intro u _
    rw [value_perm]

variable [Fintype X]
theorem packet_orthogonal (z : A → X → ℤ) (w : Fin d → A) (f : (Fin d → X) → ℤ)
    (inv : ∀ (σ : Equiv.Perm (Fin d)) x, f (x ∘ σ) = f x)
    (h : ∑ x, (f x : ℚ) * packet z w x = 0) :
    ∑ x, f x * value z w x = 0 := by
  have eq (u) (hu : u ∈ orbit w) :
      (∑ x, (f x : ℚ) * (value z u x : ℚ)) = ((∑ x, f x * value z w x : ℤ) : ℚ) := by
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hu
    rw [Int.cast_sum]
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl X)) _ _ fun x => ?_
    change _ = (f (x ∘ σ) : ℚ) * (value z (w ∘ σ) (x ∘ σ) : ℚ)
    rw [inv, value_perm,Int.cast_mul]
  simp only [packet,Finset.mul_sum] at h
  rw [Finset.sum_comm,Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at h
  have pos := Finset.card_pos.mpr (show (orbit w).Nonempty from ⟨w,mem_orbit w⟩)
  exact_mod_cast (mul_eq_zero.mp h).resolve_left (by positivity)

def Detects (v : X → ℤ) (z : A → X → ℤ) (d limit : ℕ)
    (allowed : ((Fin d → X) → ℤ) → Prop) : Prop :=
  ∀ f : (Fin d → X) → ℤ, (∀ (σ : Equiv.Perm (Fin d)) x, f (x ∘ σ) = f x) → allowed f →
    (∀ w : Fin d → A, (orbit w).card ≤ limit → ∑ x, f x * value z w x = 0) →
      ∑ x, f x * tpow v d x = 0

def short (l : ℕ) (f : (Fin d → X) → ℤ) : Prop := ∀ x, |f x| ≤ 2^l

theorem detects_of_forms {v : X → ℤ} {z : A → X → ℤ} {bits l : ℕ} (M : W → A)
    (h : Forms v (fun i => z (M i)) bits l d) :
    Detects v z d (2^(bits*d)) (short l) := by
  obtain ⟨U,sz,st,det⟩ := h
  intro f _ hf kill
  exact det f hf (fun w hw => kill (M ∘ w) ((small_orbit M st hw).trans sz))

theorem detects_all {v : X → ℤ} {z : A → X → ℤ} {bits : ℕ} (M : W → A)
    (h : ∀ l, Forms v (fun i => z (M i)) bits l d) :
    Detects v z d (2^(bits*d)) (fun _ => True) := by
  intro f inv _ kill
  obtain ⟨k,hk⟩ := OAI.NumberTheory.EllipticRank.Star.Pump.fit f |>.exists
  apply detects_of_forms M (h k) f inv _ kill
  intro x
  simpa using (hk 1).2 (fun _ => x)

end
end Eto.Trains

#print axioms Eto.Trains.packet_orthogonal
#print axioms Eto.Trains.detects_of_forms
#print axioms Eto.Trains.detects_all
