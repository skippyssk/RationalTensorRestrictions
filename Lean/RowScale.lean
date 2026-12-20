import RowCost

/-! Allow one common denominator per output row. The denominator is chosen before the modulus. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section

variable {X W D : Type} [Fintype X] [Fintype W] [Fintype D] {a d k b R : ℕ}

def Adjusted (A : W → X → ℤ) (t : X → ℤ) (k a R : ℕ) (s : ℤ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (V : D → X → ℤ),
    Fintype.card D ≤ 2^a ∧ (∀ j x, |V j x| ≤ 2^k) ∧
    (∀ j, MatchMod A (fun x => s*V j x) R) ∧ rat t ∈ hull V

omit [Fintype X] in
theorem adjust_one {A : W → X → ℤ} {t : X → ℤ} (h : Recover A t k a R) :
    Adjusted A t k a R 1 := by
  obtain ⟨D,fD,V,c,x,y,z⟩ := h
  exact ⟨D,fD,V,c,x,fun j => by simpa using y j,z⟩

theorem uniform_scale {A : W → X → ℤ} {t : X → ℤ}
    (wc : Fintype.card W + 1 ≤ 2^b) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (ht : ∀ x, |t x| ≤ 2^k) (inside : rat t ∈ hull A) :
    ∃ s : ℤ, s ≠ 0 ∧ s.natAbs ≤ 2^denomBits b d k ∧ ∀ R, Adjusted A t k 0 R s := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  obtain ⟨c,hc⟩ := vol_clear L (v := t) (by rwa [e])
  have ac : Fintype.card B ≤ 2^b :=
    (Fintype.card_le_of_injective _ inj).trans ((Nat.le_add_right _ _).trans wc)
  have bound : (vol L).natAbs ≤ 2^denomBits b d k := by
    rw [← Int.ofNat_le,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
    exact vol_bound L ac dc (fun i => ha (f i))
  refine ⟨vol L,vol_ne li,bound,fun R =>
    ⟨Unit,inferInstance,fun _ => t,by simp,fun _ => ht,fun _ => ?_,?_⟩⟩
  · simp_rw [hc]
    apply combine (V := L) _ c
    intro i
    refine ⟨fun j => if j = f i then 1 else 0,fun x => ?_⟩
    simp [L]
  exact Submodule.subset_span (Set.mem_range.mpr ⟨(),rfl⟩)

theorem weighted_forcing {A : W → X → ℤ} {t : X → ℤ} {s : ℤ}
    (h : Adjusted A t k a R s) :
    MatchMod A (fun x => (((2^smallBits a k).factorial:ℕ):ℤ) * s * t x) R := by
  obtain ⟨D,fD,V,ac,ha,modulo,inside⟩ := h
  obtain ⟨z,hz⟩ := small_clear V inside ac ha
  have key := combine modulo z
  convert key using 1
  funext x
  rw [mul_comm _ s,mul_assoc,hz,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)


theorem weighted_mass {A : W → X → ℤ} {t : X → ℤ} {s : ℤ} {N : ℕ}
    (wc : Fintype.card W + 1 ≤ 2^b) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (ht : ∀ x, |t x| ≤ 2^k) (bad : rat t ∉ hull A)
    (nz : s ≠ 0) (lim : s.natAbs ≤ 2^denomBits b d k)
    (ok : ∀ R : ℕ, 0 < R → R ≤ N → Adjusted A t k a R s) :
    2^N ≤ (N+1)*2^costBits a (b+2) d k := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  have ac := (Nat.add_le_add_right (Fintype.card_le_of_injective _ inj) 1).trans wc
  have ne : gram L t ≠ 0 := (gram_iff (A := L) li t).mpr (by rwa [e])
  have gp := Int.natAbs_pos.mpr ne
  have sp := Int.natAbs_pos.mpr nz
  let E := s.natAbs * (gram L t).natAbs * s.natAbs
  have le : E ≤ 2^denomBits (b+2) d k := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul lim
      (gram_bound L t ac dc (fun i => ha (f i)) ht)) lim).trans
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold denomBits
    rw [pow_add]
    nlinarith
  apply cost_bound (show 0 < E by unfold E; positivity) le
  intro R pos hi
  let z : ℤ := (((2^smallBits a k).factorial:ℕ):ℤ)
  have he := gram_divisor (A := L) li e (v := fun x => z * s * t x) (R := R)
    (weighted_forcing (ok R pos hi))
  simp only [z,gram_scale,Int.natAbs_mul,Int.natAbs_natCast] at he
  unfold E
  convert he using 1
  ring

end
end Eto.Rows
