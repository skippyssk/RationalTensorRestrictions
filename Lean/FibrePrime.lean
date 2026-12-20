import FibreLength

/-! Direct restrictions over the actual residue ring and reduction of a characteristic-zero solution. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable {p s a : ℕ}

abbrev Site (I J : P → Type) (q : ℕ) (A : Type) :=
  ∀ i, (Fin q → I i) → (Fin q → J i) → A

def Over (t : Entry I → ℤ) (u : Entry J → ℤ) (q r : ℕ) (A : Type) [CommRing A] : Prop :=
  ∃ (C : Type) (_ : Fintype C) (M : C → Site I J q A) (b : C → A),
    Fintype.card C ≤ r ∧ ∀ x : Words I q, ((tpow t q x : ℤ) : A) =
      ∑ w, b w * ∑ y : Words J q, (∏ i, (u (y i):A)) *
        ∏ i, M w i (fun j => x j i) (fun j => y j i)

theorem direct_of_residue (h : Over t u q r (ZMod p)) : Direct t u q r p := by
  obtain ⟨C,fC,M,b,hc,h⟩ := h
  let A : C → SiteMatrices I J q := fun w i x y => (M w i x y).cast
  let v : C → ℤ := fun w => (b w).cast
  have lift (x : Words I q) : (p:ℤ) ∣ tpow t q x - ∑ w, v w * contract u (A w) x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    simpa only [Int.cast_sum,Int.cast_mul,contract,Int.cast_prod,A,v,ZMod.intCast_zmod_cast]
      using h x
  refine ⟨C,fC,fun w => fromInt (A w),fun _ w => (v w:ℝ),hc,?_⟩
  intro _ x
  obtain ⟨z,eq⟩ := lift ((pack I q).symm x)
  refine ⟨z,?_⟩
  simp only [fromInt_apply,target]
  have e := congrArg (fun a : ℤ => (a:ℝ)) eq
  simpa using e

theorem clear [Fintype C] (b : C → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : C → ℤ, ∀ w, (d:ℚ)*b w = z w := by
  let d := ∏ i, (b i).den
  have all (w) : (b w).den ∣ d :=
    dvd_prod_of_mem (fun i => (b i).den) (mem_univ w)
  choose k hk using all
  refine ⟨d,prod_pos (fun i _ => (b i).den_pos),fun w => (k w:ℤ)*(b w).num,fun w => ?_⟩
  rw [hk w,Nat.cast_mul,mul_comm ((b w).den:ℚ),mul_assoc,Rat.den_mul_eq_num]
  push_cast
  rfl

theorem reduce_solution [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (eq : ∃ b : C → ℚ, ∀ x, ((tpow t q x : ℤ):ℚ) = ∑ i, b i*(contract u (M i) x:ℚ)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ, d.Coprime p → Over t u q r (ZMod p) := by
  obtain ⟨b,hb⟩ := eq
  obtain ⟨d,hd,z,hz⟩ := clear b
  have e (x) : (d:ℤ)*tpow t q x = ∑ i, z i * contract u (M i) x := by
    have he := congrArg ((d:ℚ) * ·) (hb x)
    simp only [mul_sum,← mul_assoc,hz] at he
    exact_mod_cast he
  refine ⟨d,hd,?_⟩
  intro p cp
  obtain ⟨a,ha⟩ := ((ZMod.isUnit_iff_coprime d p).mpr cp).exists_left_inv
  refine ⟨C,inferInstance,fun i j x y => (M i j x y:ZMod p),fun i => a*z i,hc,?_⟩
  intro x
  have g := congrArg (fun v : ℤ => a*(v:ZMod p)) (e x)
  simpa only [contract,Int.cast_mul,Int.cast_sum,Int.cast_prod,Int.cast_natCast,← mul_assoc,
    ha,one_mul,mul_sum] using g

end
end Eto.Fibres
