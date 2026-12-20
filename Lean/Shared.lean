import MaskForward
import MaskReverse
import FullBase
import FullReverse

/-! # Preserve simultaneous linear relations, before taking any marginals

A single linear operator acts on all the summands of all the supplied
decompositions. An observation on the output side may read any subset of
sites and different observations need not commute or have disjoint support.
Only the total pulled-back row is subject to the testing bound.
-/
namespace Eto.Shared
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {n : ℕ}

def act (M : SiteMatrices I J n) : (Words J n → ℚ) →ₗ[ℚ] (Words I n → ℚ) where
  toFun v a := ∑ b, v b * ∏ p, (M p (fun i => a i p) (fun i => b i p) : ℚ)
  map_add' v w := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r v := by ext; simp [Finset.mul_sum,mul_assoc]

def vec (u : (∀ p,J p) → ℤ) (n : ℕ) (b : Words J n) : ℚ := ((tpow u n b : ℤ) : ℚ)

omit [∀ p,Fintype (I p)] in
theorem eval (M : SiteMatrices I J n) (u : (∀ p,J p) → ℤ) (a : Words I n) :
    act M (vec u n) a = (contract u M a : ℚ) := by
  simp [act,vec,contract]

omit [∀ p,Fintype (I p)] in
/-- All linear relations among pieces, even from different decompositions. -/
theorem carry (M : SiteMatrices I J n) {A : Type} [Fintype A]
    (D : A → Words J n → ℚ) (b : A → ℚ) (v : Words J n → ℚ)
    (rel : ∑ i, b i • D i = v) :
    ∑ i, b i • act M (D i) = act M v := by rw [← rel,map_sum]; simp

/-- A common coordinate space for any number of overlapping observations.
For dependent output types use a sigma type as index. -/
def readout {A B : Type} [Fintype A] (R : B → A → ℚ) (v : A → ℚ) (b : B) : ℚ :=
  ∑ a, R b a * v a

def row {A B : Type} [Fintype B] (R : B → A → ℚ) (weights : B → ℚ) (a : A) : ℚ :=
  ∑ b, weights b * R b a

theorem pair {A B : Type} [Fintype A] [Fintype B] (R : B → A → ℚ) (weights : B → ℚ)
    (v : A → ℚ) : ∑ b, weights b * readout R v b = ∑ a, row R weights a * v a := by
  simp only [readout,row, Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- A row supported on one group. The same a is restricted on every occurrence. -/
def onSites {B : Type} (S : B → Finset P)
    (g : ∀ b, (∀ p : ↥(S b), Fin n → I p.val) → ℚ) (b : B) (a : Words I n) : ℚ :=
  g b (fun p i => a i p.val)

def Joint {W : Type} (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (M : W → SiteMatrices I J n)
    (limit : (Words I n → ℤ) → Prop) : Prop :=
  ∀ (B : Type) [Fintype B] (R : B → Words I n → ℚ) (weights : B → ℚ)
    (e : Words I n → ℤ), limit e → (∀ a, row R weights a = (e a : ℚ)) →
      (∀ w, ∑ b, weights b * readout R (act (M w) (vec u n)) b = 0) →
      ∑ b, weights b * readout R (vec t n) b = 0

theorem joint_iff {W : Type} (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ)
    (M : W → SiteMatrices I J n) (limit : (Words I n → ℤ) → Prop) :
    Joint t u M limit ↔
    ∀ e : Words I n → ℤ, limit e → (∀ w, ∑ a, e a * contract u (M w) a = 0) →
      ∑ a, e a * tpow t n a = 0 := by
  constructor
  · intro h e he hz
    have g := h Unit (fun _ a => (e a : ℚ)) (fun _ => 1) e he
      (by intro a; simp [row]) (fun w => by
        simp only [readout, Fintype.sum_unique, one_mul, eval]
        exact_mod_cast hz w)
    simp only [readout,Fintype.sum_unique,one_mul,vec] at g
    exact_mod_cast g
  · intro h B inst R c e he hr hz
    simp only [pair,hr,eval] at hz
    simp only [pair,hr,vec]
    have g := h e he (fun w => by exact_mod_cast hz w)
    exact_mod_cast g

/-- Use a different decomposition of the source for each observation.
The local matrices need not be chosen again, even when the groups overlap. -/
theorem Joint.decompositions {W : Type} {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {M : W → SiteMatrices I J n} {limit : (Words I n → ℤ) → Prop}
    (h : Joint t u M limit)
    {G : Type} [Fintype G] {A : G → Type} [∀ g,Fintype (A g)]
    (D : ∀ g,A g → Words J n → ℚ) (b : ∀ g,A g → ℚ)
    (decomp : ∀ g, ∑ i, b g i • D g i = vec u n)
    (R : G → Words I n → ℚ) (c : G → ℚ) (e : Words I n → ℤ)
    (small : limit e) (eq : ∀ a, row R c a = (e a:ℚ))
    (kill : ∀ w, ∑ g, c g * readout R (∑ i, b g i • act (M w) (D g i)) g = 0) :
    ∑ g, c g * readout R (vec t n) g = 0 := by
  apply h G R c e small eq
  intro w
  have hw (g : G) := carry (M w) (D g) (b g) _ (decomp g)
  simpa only [hw] using kill w

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem modular_iff (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔
    ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      Joint t u M (fun e => ∀ a, |e a| ≤ (2:ℤ)^(L*n)) := by
  simp only [joint_iff]
  exact ⟨shortMasks_of_dyadic,ShortMasks.dyadic⟩

end
end Eto.Shared
