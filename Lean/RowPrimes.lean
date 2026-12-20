import RowWindow

/-! The prime budget can be met by different primes on different output rows. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {X W D : Type} [Fintype X] [Fintype W] [Fintype D] {a d k b R : ℕ}

/-- No positive integer of the given size is divisible by all successful primes. -/
def Many (A : W → X → ℤ) (t : X → ℤ) (d k b : ℕ) : Prop :=
  ∀ E : ℕ, 0 < E → E ≤ 2^denomBits b d k →
    ∃ p a : ℕ, p.Prime ∧ ¬ p ∣ E ∧ 2^denomBits a d k < p ∧ Recover A t k a p

omit [Fintype X] in
theorem match_large {A : W → X → ℤ} {t : X → ℤ}
    (h : rat t ∈ hull A) (B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ MatchMod A t p := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  obtain ⟨n,hn,z,hz⟩ := Fibres.clear b
  have e (x) : (n:ℤ)*t x = ∑ i, z i * A i x := by
    have e := congrFun hb x
    simp [Finset.sum_apply,rat] at e
    have f := congrArg ((n:ℚ) * ·) e.symm
    simp only [mul_sum,← mul_assoc,hz] at f
    exact_mod_cast f
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+B+1)
  have ne : ¬ p ∣ n := fun dv => (show n < p by omega).not_ge (Nat.le_of_dvd hn dv)
  have cp := (prime.coprime_iff_not_dvd.mpr ne).symm
  obtain ⟨a,ha⟩ := ((ZMod.isUnit_iff_coprime n p).mpr cp).exists_left_inv
  refine ⟨p,prime,by omega,fun i => a.cast * z i,fun x => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  have g := congrArg (fun v : ℤ => a*(v:ZMod p)) (e x)
  simp only [Int.cast_mul,Int.cast_sum,Int.cast_natCast,← mul_assoc,ha,one_mul,mul_sum] at g
  simpa only [Int.cast_sum,Int.cast_mul,ZMod.intCast_zmod_cast] using g

omit [Fintype X] in
theorem many_of_exact {A : W → X → ℤ} {t : X → ℤ}
    (ht : ∀ x, |t x| ≤ 2^k) (h : rat t ∈ hull A) : Many A t d k b := by
  intro E pos _
  obtain ⟨p,hp,le,eq⟩ := match_large h (E+2^denomBits 0 d k)
  have lo : E < p := (Nat.le_add_right _ _).trans_lt le
  refine ⟨p,0,hp,fun dv => lo.not_ge (Nat.le_of_dvd pos dv),(Nat.le_add_left _ _).trans_lt le,
    Unit,inferInstance,fun _ => t,by simp,fun _ => ht,fun _ => eq,?_⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨(),rfl⟩)

theorem many_iff {A : W → X → ℤ} {t : X → ℤ}
    (wc : Fintype.card W + 1 ≤ 2^b) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (ht : ∀ x, |t x| ≤ 2^k) :
    Many A t d k b ↔ rat t ∈ hull A := by
  refine ⟨fun h => ?_,many_of_exact ht⟩
  by_contra bad
  obtain ⟨E,pos,le,covers⟩ := large_prime wc dc ha ht bad
  obtain ⟨p,a,prime,no,big,ok⟩ := h E pos le
  exact no (covers a p prime big ok)

end
end Eto.Rows
