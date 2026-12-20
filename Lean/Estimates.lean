import EtoStatement

/-! Uniform budgets for the block argument. -/
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
namespace Eto

variable {I J : Type} {a b c R n N q r h : ℕ}

theorem bounded [Finite I] [Finite J] (d : I → ℚ) (z : I → J → ℤ) :
    ∀ᶠ h : ℕ in atTop, (∀ i, |d i| ≤ 2^h) ∧ (∀ i x, |z i x| ≤ (2:ℤ)^h) := by
  obtain ⟨k,hk⟩ := bound_exists d
  obtain ⟨l,hl⟩ := bound_exists (fun p : I × J => (z p.1 p.2 : ℚ))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop l] with h h₁ h₂
  refine ⟨fun i => (hk i).trans (pow_le_pow_right₀ one_le_two h₁), fun i x => ?_⟩
  have hx : |(z i x : ℚ)| ≤ 2^h := (hl (i,x)).trans (pow_le_pow_right₀ one_le_two h₂)
  exact_mod_cast hx

theorem all_tails {X : Type} [Fintype X] (B : ℕ)
    (f : ∀ r : ℕ, (Fin r → X) → ℚ)
    (g : ∀ r : ℕ, (Fin r → X) → (Fin r → X) → ℤ) :
    ∀ᶠ h : ℕ in atTop, ∀ r ≤ B,
      (∀ i, |f r i| ≤ 2^h) ∧ (∀ i x, |g r i x| ≤ (2:ℤ)^h) := by
  have e : ∀ᶠ h : ℕ in atTop, ∀ r : Fin (B+1),
      (∀ i, |f r i| ≤ 2^h) ∧ (∀ i x, |g r i x| ≤ (2:ℤ)^h) :=
    eventually_all.mpr fun r => bounded (f r) (g r)
  exact e.mono fun _ hn r hr => hn ⟨r, Nat.lt_succ_of_le hr⟩

theorem combined {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (hn : 0 < n) (hN : N ≤ n) (v : Fin N → K) (w : K)
    (hv : ∀ i, |v i| ≤ 2^h) (hw : |w| ≤ 2^h) :
    |(∏ i, v i) * w| ≤ 2^((2*h+1)*n) := by
  have hp : |∏ i, v i| ≤ (2:K)^(h*N) := by
    rw [Finset.abs_prod, pow_mul]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |v i|) (g := fun _ => (2:K)^h)
        (fun _ _ => abs_nonneg _) (fun i _ => hv i))
  rw [abs_mul]
  refine (mul_le_mul hp hw (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ one_le_two
  have e := Nat.mul_le_mul_left h hN
  have f := Nat.mul_le_mul_left h hn
  rw [add_mul, mul_assoc, one_mul]
  omega

theorem budgets {bits : ℕ} (hR : 0 < R) (hq : 0 < q)
    (hu : 2*R*bits ≤ q) (hr : r ≤ b*q) (eqn : n = N*q+r)
    (h₁ : 2*R*a*(b*q) ≤ n) (h₂ : (c+a+1)*(b*q)+1 ≤ n) :
    bits*N+a*r ≤ n/R ∧ c*n+1+a*r ≤ (c+1)*q*N ∧ N ≤ n := by
  have hqN := Nat.mul_le_mul_left N hq
  have hNr := Nat.mul_le_mul_left (2*R*a) hr
  have hNq := Nat.mul_le_mul_right N hu
  have hwr := Nat.mul_le_mul_left (c+a+1) hr
  have he : q*N+r = n := by rw [Nat.mul_comm q,eqn]
  refine ⟨(Nat.le_div_iff_mul_le hR).mpr ?_, ?_, by omega⟩
  · have hsum : 2 * ((bits*N + a*r) * R) = (2*R*bits)*N + 2*R*a*r := by ring
    omega
  · have hcost : (c+1)*q*N + (c+a+1)*r = c*n + n + a*r := by
      rw [← he]; ring
    omega

theorem word_card {X : Type} [Fintype X] {bits : ℕ} (U : Finset (Fin N → I))
    (hU : U.card ≤ 2^(bits*N)) (ht : Fintype.card (Fin r → X) ≤ 2^(a*r))
    (h : bits*N+a*r ≤ n/R) :
    Fintype.card (↥U × (Fin r → X)) ≤ 2^(n/R) := by
  rw [Fintype.card_prod, Fintype.card_coe]
  refine (Nat.mul_le_mul hU ht).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two h

end Eto
