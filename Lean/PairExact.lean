import PairCore
import MatrixExtract
import DiagTest

/-!
# Exact restriction for a two-site diagonal demand with spectators

The exact transformation can use the entire supply across all sites.
No nonvanishing, rank or decomposition hypothesis is imposed on it.
-/

namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
noncomputable section

variable {P D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
variable {I J : P → Type} {n : ℕ}


variable [∀ i, Fintype (J i)]

/-- A sum of exact rational restrictions at asymptotic rate one. -/
def ExactRestriction (x : (∀ i, I i) → ℚ) (y : (∀ i, J i) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (M : W → KMatrix ℚ I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      ∀ a : Words I n, (∏ i, x (a i)) =
        ∑ j, ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)

namespace Pair
variable (p q : P) (f : I p → D) (g : I q → D) (s : D → I p) (r : D → I q)
    (base : ∀ i,I i) (u : (∀ i,J i) → ℤ) {W : Type} [Fintype W]

def slice (N : W → SiteMatrices I J n) (a b : Fin n → D) : ℤ :=
  ∑ j, ∑ y : Words J n, tpow u n y *
    ∏ i, N j i (fun k => insertWord p q s r base a b k i) (fun k => y k i)

private theorem commute {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    (f : X → Y → Z → T → ℚ) :
    (∑ x, ∑ y, ∑ z, ∑ t, f x y z t) = ∑ z, ∑ t, ∑ x, ∑ y, f x y z t := by
  have e : (∑ a : X × Y, ∑ b : Z × T, f a.1 a.2 b.1 b.2) =
      ∑ b : Z × T, ∑ a : X × Y, f a.1 a.2 b.1 b.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using e

omit [DecidableEq D] in
theorem assemble (hpq : p ≠ q) (N : W → SiteMatrices I J n)
    (A B : (Fin n → D) → (Fin n → D) → ℚ) (x : Words I n) :
    (∑ a, ∑ b, A (fun k => f (x k p)) a * B (fun k => g (x k q)) b *
      (slice p q s r base u N a b : ℚ)) =
    ∑ j, ∑ y : Words J n,
      (∏ i, composed p q f g s r base (N j) A B i
        (fun k => x k i) (fun k => y k i)) * ∏ k, (u (y k) : ℚ) := by
  simp only [slice,Int.cast_sum,Int.cast_mul,Int.cast_prod,tpow_apply,
    composed_entry p q f g s r base hpq,Finset.sum_mul,Finset.mul_sum]
  rw [commute]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

include base in
/-- The copy overhead of exact extraction is linear in n. -/
theorem exact (hpq : p ≠ q) (hf : Function.RightInverse s f) (hg : Function.RightInverse r g)
    (h : Dyadic (fun x => (PairTarget p q f g x : ℚ)) (fun y => (u y : ℚ))) :
    ExactRestriction (fun x => (PairTarget p q f g x : ℚ)) (fun y => (u y : ℚ)) := by
  intro ε he
  obtain ⟨H,ev⟩ := common_power h (Fintype.card D + 1) (by omega) (ε/2) (half_pos he)
  filter_upwards [ev,diag_budget D he H,eventually_gt_atTop 0] with n hn budget hn0
  obtain ⟨W,fin,α,N,count,mag,err⟩ := hn
  let G := slice p q s r base u N
  have hG (x y) : |G x y| ≤ ((2^(H*n) : ℕ) : ℤ) := by
    simpa only [G,slice,Nat.cast_pow,Nat.cast_ofNat] using mag (insertWord p q s r base x y)
  have hL : 2 * Fintype.card (Fin n → D) * 2^(H*n) + 1 ≤
      2^((Fintype.card D + H)*n + 2) := by
    have ha : Fintype.card (Fin n → D) ≤ 2^(Fintype.card D*n) := by
      rw [pow_mul]
      simpa using Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := Fintype.card D)).le n
    rw [add_mul,pow_add,pow_add]
    have hp : 0 < 2^(Fintype.card D * n) * 2^(H*n) := by positivity
    have hh := Nat.mul_le_mul_right (2^(H*n)) ha
    rw [mul_assoc]
    omega
  have err' (a b) : Error ((Fintype.card D + 1)*n)
      (((if a = b then 1 else 0 : ℤ) : ℚ) - α * (G a b : ℚ)) := by
    have he' := err (insertWord p q s r base a b)
    rw [diagonal p q f g s r base hpq hf hg] at he'
    exact he'
  obtain ⟨A,B,eq⟩ := Cube.matrix_extract G hG hL (diag_test hn0 G α err')
  refine ⟨Fin ((Fintype.card D + H)*n + 2) × W,inferInstance,
    fun z => composed p q f g s r base (N z.2) (A z.1) (B z.1),?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using budget _ count
  intro x
  rw [← Int.cast_prod,← tpow_apply,target_word,Int.cast_ite,Int.cast_one,
    Int.cast_zero,eq,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun l _ => assemble p q f g s r base u hpq N (A l) (B l) x

end Pair
end
end Eto
