import SignAmplify
import BallResult
import AllDegree

/-! # Two rational orders using only signed sums

The remaining implication concerns the degree of the first signed witness.
No coefficient larger than one in absolute value occurs in either criterion.
-/
namespace Eto.PermTest
open Filter Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def Signed (t : Entry I → ℤ) (u : Entry J → ℤ) (q d s : ℕ) : Prop :=
  ∃ G : GroupAt P d → ℤ, BallWitness t u q (q*d/s) G ∧ ∀ σ, |G σ| ≤ 1

def ExponentialDegrees (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s b : ℕ, 0 < s → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ,
    0 < d → d ≤ 2^(b*q) → ¬ Signed t u q d s

def EveryDegree (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, 0 < d → ¬ Signed t u q d s

theorem dyadic_iff_exponential :
    Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ ExponentialDegrees t u := by
  constructor
  · intro h s b hs
    filter_upwards [all_degree h s (b*Fintype.card P) hs] with q reject d hd size
    rintro ⟨G,w,one⟩
    apply (reject d hd G w).not_ge
    have bd : (∑ σ, |G σ|) ≤ ∑ _σ : GroupAt P d, (1:ℤ) :=
      sum_le_sum fun σ _ => one σ
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at bd
    exact bd.trans (by exact_mod_cast perm_card (P := P) size)
  · intro h
    apply dyadic_iff_balls.mpr
    intro s a hs
    let b := liftCost a (spareBits I J)
    let r := letters I+2+b+2
    filter_upwards [h (2*s) r (by positivity),eventually_ge_atTop 1] with q reject hq d hd G w
    by_contra! bad
    have pos : 0 < d := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1
    obtain ⟨D,hD,eq,e⟩ := w.signed_power hs hq pos bad
    refine reject D hD ?_ e
    rw [eq]
    calc
      _ ≤ 2^((letters I+2)*q) * 2^(b*q) * 2^2 :=
        Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right _ hd.2)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold r; nlinarith)

theorem exact_iff_everyDegree :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ EveryDegree t u := by
  constructor
  · intro h s hs
    let r := 2*s
    have hr : 2 ≤ r := by unfold r; omega
    filter_upwards [exact_forms h (r*r) (by positivity),eventually_ge_atTop r]
      with q test hq d hd
    rintro ⟨g,⟨blind,x,nz⟩,small⟩
    obtain ⟨C,_,M,pass⟩ := test
    let l := Fintype.card (GroupAt P d)
    obtain ⟨U,sz,stable,check⟩ := pass d hd l
    have h0 : r/2 = s := by unfold r; omega
    rw [← h0] at blind
    let w : GroupAt P d → Fin d → Words I q := fun σ => act σ x
    have mass : (∑ σ, |g σ|) ≤ (2:ℤ)^l := by
      have h₀ : (∑ σ, |g σ|) ≤ ∑ _σ : GroupAt P d, (1:ℤ) :=
        sum_le_sum fun σ _ => small σ
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h₀
      exact h₀.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le)
    apply nz
    have g0 := check (push w g) (fun z => (push_mass w g z).trans mass) (by
      intro c hc
      rw [push_dot]
      have cost : (orbit c).card ≤ U.card := small_orbit id stable hc
      exact blind.kill_sparse hr hq hd M c
        (few_of_small c ((cost.trans sz).trans_lt (few_budget (by omega : 0 < r)))) x)
    rw [push_dot] at g0
    simp only [row_eq]
    exact g0
  · intro h
    apply exact_iff_balls.mpr
    intro s hs
    filter_upwards [h (2*s) (by positivity),eventually_ge_atTop 1] with q forbid hq d hd
    rintro ⟨g,w⟩
    have pos : 0 < d := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1
    let a := ∑ σ, (g σ).natAbs
    have bound (σ) : |g σ| ≤ (2:ℤ)^(a*q*d) := by
      have hσ : (g σ).natAbs ≤ a :=
        single_le_sum (f := fun i => (g i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ σ)
      have le : a ≤ a*q*d :=
        (Nat.le_mul_of_pos_right a hq).trans (Nat.le_mul_of_pos_right _ pos)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hσ.trans (le.trans Nat.lt_two_pow_self.le)
    obtain ⟨D,hD,_,e⟩ := w.signed_power hs hq pos bound
    exact forbid D hD e

def DegreeUpgrade (I J : P → Type) [∀ p, Fintype (I p)] : Prop :=
  ∀ (t : Entry I → ℤ) (u : Entry J → ℤ), ExponentialDegrees t u → EveryDegree t u

theorem upgrade_iff_degree : Upgrade I J ↔ DegreeUpgrade I J := by
  constructor
  · intro h t u test
    exact exact_iff_everyDegree.mp (exact_iff_fullBand.mpr
      (h t u (dyadic_iff_boundedBand.mp (dyadic_iff_exponential.mpr test))))
  · intro h t u test
    exact exact_iff_fullBand.mp (exact_iff_everyDegree.mpr
      (h t u (dyadic_iff_exponential.mp (dyadic_iff_boundedBand.mpr test))))

theorem q47_iff_degree :
    (∀ (x : Entry I → ℚ) (y : Entry J → ℚ),
      Dyadic x y ↔ ExactRestriction x y) ↔ DegreeUpgrade I J :=
  q47_iff_upgrade.trans upgrade_iff_degree

end
end Eto.PermTest

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto
local notation "Z" => (𝓞 ℚ)

theorem deletion_iff_degree_upgrade {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] :
    (∀ (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} → (tensor X,0) ≼ {(tensor Y,0)}) ↔
    Eto.PermTest.DegreeUpgrade I J :=
  deletion_iff_permutation_upgrade.trans Eto.PermTest.upgrade_iff_degree

end Tensor.Arrays

#print axioms Eto.PermTest.dyadic_iff_exponential
#print axioms Eto.PermTest.exact_iff_everyDegree
#print axioms Eto.PermTest.upgrade_iff_degree
#print axioms Eto.PermTest.q47_iff_degree
#print axioms Tensor.Arrays.deletion_iff_degree_upgrade
