import SignedPatch
import Threshold

/-! # The three-site array convention and the signed rank budget at a power -/

namespace Eto.Rebuild.Triple
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

variable {I J : Fin 3 → Type} {n : ℕ}

abbrev Arm (I : Fin 3 → Type) (n : ℕ) (p : Fin 3) := Fin n → I p

def pack {I : Fin 3 → Type} (d : I 0) (e : I 1) (f : I 2) : ∀ p, I p :=
  Fin.cases d (Fin.cases e (Fin.cases f (fun j => Fin.elim0 j)))

def word (d : Arm I n 0) (e : Arm I n 1) (f : Arm I n 2) : Words I n :=
  fun k => pack (d k) (e k) (f k)

def input (I : Fin 3 → Type) (n : ℕ) :
    Words I n ≃ Arm I n 0 × Arm I n 1 × Arm I n 2 where
  toFun a := (fun k => a k 0,fun k => a k 1,fun k => a k 2)
  invFun s := word s.1 s.2.1 s.2.2
  left_inv a := by funext i p; fin_cases p <;> rfl
  right_inv _ := rfl

def output (I : Fin 3 → Type) (n : ℕ) :
    Words I n ≃ Arm I n 2 × Arm I n 0 × Arm I n 1 where
  toFun a := (fun k => a k 2,fun k => a k 0,fun k => a k 1)
  invFun s := word s.2.1 s.2.2 s.1
  left_inv a := by funext i p; fin_cases p <;> rfl
  right_inv _ := rfl

def power (u : (∀ p, I p) → ℚ) (n : ℕ) (d : Arm I n 0) (e : Arm I n 1) (f : Arm I n 2) :
    ℚ := ∏ k, u (word d e f k)

def rows (x : (∀ p, I p) → ℚ) (n : ℕ) (f : Arm I n 2) :
    Matrix (Arm I n 0) (Arm I n 1) ℚ :=
  Matrix.of fun d e => power x n d e f

abbrev rational (x : (∀ p, I p) → ℤ) := fun a => (x a : ℚ)

variable [∀ p, Fintype (J p)]

theorem image_eq (y : (∀ p, J p) → ℚ) (M : KMatrix ℚ I J n) (a : Words I n) :
    image (power y n) (M 0) (M 1) (M 2)
      (fun k => a k 0) (fun k => a k 1) (fun k => a k 2) =
    ∑ s : Words J n, (∏ p, M p (fun k => a k p) (fun k => s k p)) * ∏ k, y (s k) := by
  rw [← Equiv.sum_comp (input J n).symm]
  simp only [Fintype.sum_prod_type,Fin.prod_univ_three,image,power]
  rfl

theorem contraction (u : (∀ p, J p) → ℤ) (M : SiteMatrices I J n)
    (d : Arm I n 0) (e : Arm I n 1) (f : Arm I n 2) :
    (contract u M (word d e f) : ℚ) =
      image (power (rational u) n) (fun i j => M 0 i j) (fun i j => M 1 i j)
        (fun i j => M 2 i j) d e f := by
  refine Eq.trans ?_ (image_eq (rational u) (fun p i j => M p i j) (word d e f)).symm
  simp only [contract, Int.cast_sum,Int.cast_mul,Int.cast_prod,rational]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem power_clear {x : (∀ p, I p) → ℚ} {t : (∀ p, I p) → ℤ} {a : ℚ}
    (hx : ∀ j, x j * a = t j) (d : Arm I n 0) (e : Arm I n 1) (f : Arm I n 2) :
    power (rational t) n d e f = a^n * power x n d e f := by
  simp only [power,rational,← hx,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  exact mul_comm _ _

variable [∀ p, Fintype (I p)]

/-- The rank comparison survives clearing the two inputs independently. -/
theorem unscale {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ} {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : ∀ j, x j * a = t j) (hy : ∀ j, y j * b = u j)
    (f : Arm I n 2) (c : Arm J n 2 → ℚ) {L : ℕ}
    (rank : (rows (rational t) n f).rank ≤ L * (slice (power (rational u) n) c).rank) :
    (rows x n f).rank ≤ L * (slice (power y n) c).rank := by
  have rx : rows (rational t) n f = a^n • rows x n f := by
    ext i j
    exact power_clear hx i j f
  have ry : slice (power (rational u) n) c = b^n • slice (power y n) c := by
    ext i j
    simp only [slice,Matrix.of_apply,power_clear hy,Matrix.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rwa [rx,ry, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha)),
    Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hb))] at rank

theorem pay {W : Type} [Fintype W] (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ)
    (M : W → SiteMatrices I J n)
    (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (tests : ∀ z : Words I n → ℤ, (∀ a, |z a| ≤ 1) →
      (∀ w, ∑ a, z a * contract u (M w) a = 0) → ∑ a, z a * tpow t n a = 0) :
    ∃ c : Arm I n 2 → Arm J n 2 → ℚ, ∀ f, (rows (rational t) n f).rank ≤
      ((Fintype.card (I 1) * n + rate u * n + 2) * Fintype.card W) *
        (slice (power (rational u) n) (c f)).rank := by
  let R := fun w f d e => contract u (M w) (word d e f)
  have bound (w f d e) : |R w f d e| ≤ ((2^(rate u*n) : ℕ) : ℤ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    exact (ShortMasks.contract_bound u (M w) (bit w) _).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
  have size : Fintype.card (Arm I n 1) ≤ 2^(Fintype.card (I 1) * n) := by
    unfold Arm
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  refine rank_payment (power (rational u) n) (fun w i j => M w 0 i j)
    (fun w i j => M w 1 i j) (fun w i j => M w 2 i j) (rows (rational t) n) R
    (fun w f d e => contraction u (M w) d e f) bound (bits_usable size) ?_
  intro x hx hz
  let z (a : Words I n) :=
    x (fun k => a k 2) (fun k => a k 0) (fun k => a k 1)
  have kill (w : W) : ∑ a, z a * contract u (M w) a = 0 := by
    rw [← Equiv.sum_comp (output I n).symm]
    simp only [Fintype.sum_prod_type]
    exact hz w
  have ht := tests z (fun a => hx _ _ _) kill
  rw [← Equiv.sum_comp (output I n).symm] at ht
  simp only [Fintype.sum_prod_type, tpow_apply] at ht
  simp only [rows, Matrix.of_apply, power, rational]
  exact_mod_cast ht

end
end Eto.Rebuild.Triple

#print axioms Eto.Rebuild.Triple.pay
#print axioms Eto.Rebuild.Triple.unscale
