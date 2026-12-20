import MixedCover
import Threshold

/-! # Repair by ranks on overlapping product regions

Local ranks are the dimensions of the *same* family restricted to each
region. No independence between regions is required. The final list
uses at most the sum of those dimensions.
-/
namespace Eto.MixedCover
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

variable {A W : Type} [Fintype A] [Fintype W]

noncomputable def width (U : W → A → ℤ) : ℕ :=
  (Matrix.of fun i a => (U i a : ℚ)).rank

theorem select {d H l : ℕ} (U : W → A → ℤ) (size : width U ≤ 2^d)
    (bound : ∀ i a, |U i a| ≤ (2:ℤ)^H) (bits : (d+H)*width U ≤ l) :
    ∃ (V : Type) (_ : Fintype V) (f : V → W), Fintype.card V ≤ width U ∧
      (∀ e : A → ℤ, (∀ i, ∑ a, e a * U (f i) a = 0) → ∀ w, ∑ a, e a * U w a = 0) ∧
      Small (fun i => U (f i)) l := by
  obtain ⟨B,fB,dB,s,b,_,inj,rank,det,all⟩ := choose_minor U
  have card : Fintype.card B ≤ width U := rank
  refine ⟨B,fB,s,card,all,B,fB,b,Pivot.of_adjugate inj det ?_⟩
  intro i a
  exact (minor_height (fun j => U (s j)) b (card.trans size)
    (fun j => bound (s j)) i a).trans
    (pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ card).trans bits))

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {n : ℕ}
    {R : Type} [Fintype R] {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

def part (u : (∀ p,J p) → ℤ) (M : W → SiteMatrices I J n) (g : Gate I n)
    (w : W) (a : Words I n) : ℤ :=
  weight g a * contract u (M w) a

theorem by_rank {M : W → SiteMatrices I J n} {g : R → Gate I n} {l : ℕ} {cost : ℝ}
    (c : R → ℚ) (cover : ∀ a, ∑ r, c r * (weight (g r) a : ℚ) = 1)
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1)
    (hM : ∀ w p x y, M w p x y = 0 ∨ M w p x y = 1)
    (test : Pivot.Short (fun w => contract u (M w)) (tpow t n) l)
    (size : ∀ r, width (part u M (g r)) ≤ 2^n)
    (bits : ∀ r, (1+rate u)*n*width (part u M (g r)) ≤ l)
    (count : ((∑ r, width (part u M (g r)) : ℕ) : ℝ) ≤ cost) :
    Budget t u n cost := by
  have bound (r : R) (i : W) (a : Words I n) :
      |part u M (g r) i a| ≤ (2:ℤ)^(rate u*n) := by
    rw [part,← contract_trim,pow_mul]
    exact (ShortMasks.contract_bound u _ (trim_binary (hg r) (hM i)) a).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
  rw [show (1+rate u)*n = n+rate u*n by ring] at bits
  choose V fin f cnt kill small using fun r => select _ (size r) (bound r) (bits r)
  refine ⟨R,W,inferInstance,V,fin,f,M,g,c,l,?_,cover,hg,hM,test,
    fun r e _ => kill r e, small⟩
  exact le_trans (Nat.cast_le.mpr (Finset.sum_le_sum fun r _ => cnt r)) count

def Local (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (k n : ℕ) (cost : ℝ) : Prop :=
  ∃ (R W : Type) (_ : Fintype R) (_ : Fintype W) (M : W → SiteMatrices I J n)
      (g : R → Gate I n) (c : R → ℚ),
    (∀ a, ∑ r, c r * (weight (g r) a : ℚ) = 1) ∧
    (∀ r p x, g r p x = 0 ∨ g r p x = 1) ∧
    (∀ w p x y, M w p x y = 0 ∨ M w p x y = 1) ∧
    Pivot.Short (fun w => contract u (M w)) (tpow t n) ((1+rate u)*n*k) ∧
    (∀ r, width (part u M (g r)) ≤ k) ∧
    ((∑ r, width (part u M (g r)) : ℕ) : ℝ) ≤ cost

/-- k may depend on the rate. It is fixed before the power n.
Neither the global width nor the original list length needs to be bounded. -/
theorem exact_local [Nonempty P]
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop, Local t u k n (Real.exp (ε*n))) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) := by
  apply FullMasks.exact
  apply full_masks
  intro ε he
  obtain ⟨k,ev⟩ := h ε he
  filter_upwards [ev,eventually_ge_atTop k] with n hn nk
  obtain ⟨S,T,fs,ft,M,g,c,cover,hg,hM,test,size,cnt⟩ := hn
  exact by_rank c cover hg hM test (fun r => (size r).trans (nk.trans Nat.lt_two_pow_self.le))
    (fun r => Nat.mul_le_mul_left _ (size r)) cnt

end Eto.MixedCover
