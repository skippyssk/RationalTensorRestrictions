import OAI.NumberTheory.EllipticRank.Star.Power.Punch

namespace Eto

open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.EllipticRank.Star

/-- On integer data, sufficiently fine modular error excludes a nonzero
output from a zero source, including for an empty set of sites. -/
theorem supply_ne_zero {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
    {t : X → ℤ} {u : Y → ℤ} {L : Layout S X} {M : Layout S Y}
    (h : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)))
    (ht : t ≠ 0) : u ≠ 0 := by
  rintro rfl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  change t x ≠ 0 at hx
  obtain ⟨c,hc⟩ := (Pump.fit t).exists
  obtain ⟨_,ha⟩ := h (c + 1) (by omega)
  obtain ⟨n,hn,f,_,he⟩ := ((eventually_ge_atTop 1).and ha).exists
  have hn' : n ≠ 0 := by omega
  have hz (y : Fin n → Y) : tpow (0 : Y → ℤ) n y = 0 := by simp [hn']
  let a : ℤ := tpow t n (fun _ => x)
  have ha₀ : a ≠ 0 := by simp [a, hx]
  have ha₁ : |a| < 2 ^ ((c+1)*n) :=
    ((hc n).2 (fun _ => x)).trans_lt
      (pow_lt_pow_right₀ one_lt_two (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) hn))
  have he' : Error ((c+1)*n) (a : ℚ) := by
    simpa only [applyK_eq, hz, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      ← cast_tpow] using he (fun _ => x)
  obtain ⟨z,hz'⟩ := he'
  have hlt : |(a : ℚ) - 2 ^ ((c+1)*n) * z| < 1 := hz'.trans_lt
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by positivity)))
  have hi : |a - 2 ^ ((c+1)*n) * z| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hi
  have eq : a = 2 ^ ((c+1)*n) * z := by omega
  have hz₀ : z ≠ 0 := by intro h; simp [h, eq] at ha₀
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ ((c+1)*n))] at ha₁
  have hza : (1 : ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz₀)
  exact ha₁.not_ge (le_mul_of_one_le_right (by positivity) hza)

end Eto
