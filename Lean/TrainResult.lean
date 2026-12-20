import TrainBound

/-! # Matrix and multilinear tests of arbitrary degree on a common catalogue

The block size q is chosen after the rates. The catalogue precedes the
choice of the degree d, all matrix tests and all integer linear forms.
The transfer of forms uses only a small permutation-stable word family.
The matrix bound uses arbitrary independent choices from the catalogue.
-/

namespace Eto.Trains
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.EllipticRank.Star.Pump

section
variable {X W : Type} [Fintype X] {a k l c bits d : ℕ}

theorem train_forms (v : X → ℤ) (z : W → X → ℤ) (w : W → X → ℚ)
    (α : W → ℚ) (eq : ∀ j x, w j x = α j * z j x)
    (Q : Train bits c (fun x => (v x : ℚ)) w)
    (size : Fintype.card X ≤ 2^a) (height : ∀ x, |v x| ≤ 2^k)
    (prec : a*d + k*d + l < c*d)
    (f : (Fin d → X) → ℤ) (hf : ∀ x, |f x| ≤ 2^l)
    (zero : ∀ u ∈ Q.use d, ∑ x, f x * sequence (fun i => z (u i)) x = 0) :
    ∑ x, f x * tpow v d x = 0 := by
  have size' : Fintype.card (Fin d → X) ≤ 2^(a*d) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left size _
  have err := Q.error d
  rw [← cast_tpow] at err
  refine short_detection _ _ size' (fun x => ?_) prec err f hf ?_
  · rw [tpow_apply,Finset.abs_prod,pow_mul]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |v (x i)|)
        (g := fun _ => (2:ℤ)^k) (fun _ _ => abs_nonneg _) (fun i _ => height (x i))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u hu
    have g : ∑ x, (f x : ℚ) * ∏ i, (z (u i) (x i) : ℚ) = 0 := by
      exact_mod_cast zero u hu
    simp only [message,eq,Finset.prod_mul_distrib]
    simp_rw [mul_left_comm _ (∏ i, α (u i)), ← Finset.mul_sum,g,mul_zero]

/-- Linear tests of any arity d with bounded coefficients. -/
def Forms (v : X → ℤ) (z : W → X → ℤ) (bits l d : ℕ) : Prop :=
  ∃ U : Finset (Fin d → W), U.card ≤ 2^(bits*d) ∧
    (∀ (σ : Equiv.Perm (Fin d)) u, u ∘ σ ∈ U ↔ u ∈ U) ∧
    ∀ f : (Fin d → X) → ℤ, (∀ x, |f x| ≤ 2^l) →
    (∀ u ∈ U, ∑ x, f x * sequence (fun i => z (u i)) x = 0) →
    ∑ x, f x * tpow v d x = 0

/-- The number of matrix rows is unrestricted. The columns and coefficients
of the matrix-valued test have the same bit budget l. -/
def Ranks (v : X → ℤ) (z : W → X → ℤ) (bits l d : ℕ) : Prop :=
  ∀ (B D : Type) [Fintype B] [Fintype D] (A : B → D → (Fin d → X) → ℤ),
    Fintype.card D ≤ 2^l → (∀ b j x, |A b j x| ≤ 2^l) →
    ∀ R : ℕ, (∀ u : Fin d → W, (out A (sequence (fun i => z (u i)))).rank ≤ R) →
    (out A (tpow v d)).rank ≤ 2^(bits*d)*R

end

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

/-- Uniform in every positive degree, with no growth restriction on d.
The same finite alphabet of actual transformations works for both tests. -/
theorem simultaneous
    (cmp : Dyadic (fun a => (t a : ℚ)) (fun b => (u b : ℚ)))
    (a rate : ℕ) (hr : 0 < rate) :
    ∀ᶠ q : ℕ in atTop, ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J q),
      ∀ d : ℕ, 0 < d →
      Forms (tpow t q) (fun i => contract u (M i)) (q/rate) (a*q*d) d ∧
      Ranks (tpow t q) (fun i => contract u (M i)) (q/rate) (a*q*d) d := by
  classical
  by_cases ht : t = 0
  · subst t
    filter_upwards [eventually_gt_atTop 0] with q hq
    refine ⟨Unit,inferInstance,fun _ _ _ _ => 0,fun d hd => ?_⟩
    have z (x : Fin d → Words I q) : tpow (tpow (0 : (∀ p,I p) → ℤ) q) d x = 0 := by
      simp [hq.ne', hd.ne']
    constructor
    · refine ⟨∅,by simp,by simp,fun f _ _ => by simp only [z,mul_zero,Finset.sum_const_zero]⟩
    · intro B D _ _ A _ _ R _
      have eq : out A (tpow (tpow (0 : (∀ p,I p) → ℤ) q) d) = 0 := by
        ext i j
        simp only [out,Matrix.of_apply,run,z,mul_zero,Finset.sum_const_zero,
          Int.cast_zero,Matrix.zero_apply]
      rw [eq,Matrix.rank_zero]
      exact Nat.zero_le _
  have h := dyadic_iff_comparison.mp cmp
  have hu := supply_ne_zero h ht
  obtain ⟨k,hk⟩ := (fit t).exists
  let c := k+k+a+a+1
  filter_upwards [eventually_gt_atTop 0, punch h c rate] with q hq train
  obtain ⟨Q,hQ⟩ := train
  choose α z hz eq using fun i => letter_res (supply_power hu q) (Q.valid i)
  let A : Palette (cart I) (cart J) u q := ⟨Q.I,z,hz⟩
  obtain ⟨M,em⟩ := A.matrices
  have same : (fun i => contract u (M i)) = z := funext fun i => funext (em i)
  have cap : Q.bits ≤ q/rate := (Nat.le_div_iff_mul_le hr).mpr (by rwa [Nat.mul_comm])
  have tr : Train Q.bits (c*q) (fun x => ((tpow t q x : ℤ) : ℚ)) Q.w := by
    rw [cast_tpow]
    exact Q.train
  refine ⟨Q.I, Q.fin, M, fun d hd => ?_⟩
  rw [same]
  have f : k*q*d+k*q*d+(a*q*d+a*q*d) < c*q*d := by
    simp only [c, add_mul, one_mul]
    have : 0 < q*d := Nat.mul_pos hq hd
    omega
  have gain := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right d cap)
  constructor
  · exact ⟨tr.use d, (tr.card d).trans gain, tr.perm d,
      train_forms (tpow t q) z Q.w α eq tr (hk q).1 (hk q).2 (by omega)⟩
  · intro B D _ _ L width coeff R rank
    exact (train_rank (tpow t q) z Q.w α eq tr (hk q).1 (hk q).2 L width coeff f rank).trans
      (Nat.mul_le_mul_right R gain)

end Eto.Trains

#print axioms Eto.Trains.train_forms
#print axioms Eto.Trains.simultaneous
