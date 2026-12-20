import RingSum

/-! # Reblocking powered cycle restrictions

The two words at a site encode exactly a word of consecutive edge pairs.
The rearrangement preserves the image and the number of summands.
-/
namespace Eto.RingNet
open Filter
noncomputable section
variable {m n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {I : Fin (m+1) → Type}

def image (M : ∀ p, (Fin n → I p) → (Fin n → E × E) → ℚ)
    (a : ∀ p, Fin n → I p) : ℚ :=
  ∑ s : Fin n → Fin (m+1) → E × E,
    (∏ p, M p (a p) (fun i => s i p)) * ∏ i, wire m E (s i)

private def reblock (m n : ℕ) (E : Type) :
    (Fin (m+1) → (Fin n → E) × (Fin n → E)) ≃ (Fin n → Fin (m+1) → E × E) where
  toFun b i p := ((b p).1 i, (b p).2 i)
  invFun s p := ((fun i => (s i p).1),fun i => (s i p).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem power_iff (X : (∀ p, Fin n → I p) → ℚ) :
    OneStep (I := fun p => Fin n → I p) (J := fun _ => (Fin n → E) × (Fin n → E))
      X (wire m (Fin n → E)) ↔
    ∃ M : ∀ p, (Fin n → I p) → (Fin n → E × E) → ℚ, ∀ a, X a = image M a := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨fun p d q => N p d ((fun i => (q i).1),fun i => (q i).2),fun a => ?_⟩
    rw [hN,image]
    refine Fintype.sum_equiv (reblock m n E) _ _ fun b => ?_
    rw [wire_power,mul_comm]
    rfl
  · rintro ⟨M,hM⟩
    refine ⟨fun p d q => M p d (fun i => (q.1 i,q.2 i)),fun a => ?_⟩
    rw [hM,image]
    symm
    refine Fintype.sum_equiv (reblock m n E) _ _ fun b => ?_
    rw [wire_power,mul_comm]
    rfl

def powered (n : ℕ) (x : (∀ p,I p) → ℚ) (a : ∀ p, Fin n → I p) : ℚ :=
  ∏ i, x (fun p => a p i)

theorem exact_images (x : (∀ p,I p) → ℚ) (E : Type) [Fintype E] [DecidableEq E] :
    ExactRestriction (J := fun _ => E × E) x (wire m E) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (W : Type) (_ : Fintype W) (X : W → (∀ p,Fin n → I p) → ℚ),
        (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
        (∀ w, OneStep (I := fun p => Fin n → I p) (J := fun _ => (Fin n → E) × (Fin n → E))
          (X w) (wire m (Fin n → E))) ∧
        ∀ a, powered n x a = ∑ w, X w a := by
  constructor <;> intro h ε hε
  · filter_upwards [h ε hε] with n hn
    obtain ⟨W,fW,M,hw,hM⟩ := hn
    refine ⟨W,fW,fun w => image (I := I) (M w),hw,?_,?_⟩
    · exact fun w => (power_iff (E := E) (I := I) _).mpr ⟨M w,fun _ => rfl⟩
    · exact fun a => hM (fun i p => a p i)
  · filter_upwards [h ε hε] with n hn
    obtain ⟨W,fW,X,hw,hX,eq⟩ := hn
    choose M hM using fun w => (power_iff (E := E) (I := I) (X w)).mp (hX w)
    refine ⟨W,fW,M,hw,fun a => ?_⟩
    have ha := eq (fun p i => a i p)
    simp only [hM] at ha
    exact ha

end
end Eto.RingNet

#print axioms Eto.RingNet.power_iff
#print axioms Eto.RingNet.exact_images
