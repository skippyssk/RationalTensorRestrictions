import Growth
import HardTable
import Pad
import LocalRank

/-! # Small linear tests do not imply cheap repair by binary output filters -/
namespace Eto.Hidden
open Eto.MixedCover
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open Chain (Bits ones)

def Resistant {n : ℕ} (M : Fin n → SiteMatrices Bits Source n) (r : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W], Fintype.card W ≤ r →
    ∀ (j : W → Fin n) (g : W → Gate Bits n), (∀ w p x, g w p x = 0 ∨ g w p x = 1) →
      ¬ Passes y (fun w => trim (g w) (M (j w))) (tpow ones n)

/-- A single table defeats all choices of the filters, the repeated indices
and the coefficients. The same table passes every test up to the displayed
threshold. It can depend on n but neither of the two tensors does. -/
theorem obstruction (n : ℕ) (hn : 16 ≤ n) :
    ∃ C : X n → X n → Fin (n+1),
      (∀ w p i j, masks C w p i j = 0 ∨ masks C w p i j = 1) ∧
      Pivot.Short (fun j => contract y (masks C j)) (tpow ones n) (n*n-3*n-1) ∧
      Resistant (masks C) (2^(n/2)) := by
  have hp : 0 < n := by omega
  let : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  obtain ⟨C,hC⟩ := hard_table (k := n) (r := 2^(n/2)) hp (growth_of_le n hn)
  refine ⟨C,masks_binary C,masks_short C ?_,?_⟩
  · rw [← pow_add]
    have q : 16*n ≤ n*n := Nat.mul_le_mul_right n hn
    exact pow_lt_pow_right₀ one_lt_two (by omega)
  · intro W inst cnt j g hg pass
    obtain ⟨i,h,b,ok⟩ := pad _ _ _ cnt j g hg pass
    exact hC i h b ok

/-- The resistance statement precludes every weighted product cover
having enough precision on each region and small enough total rank. -/
theorem no_cover {n r l : ℕ} {M : Fin n → SiteMatrices Bits Source n}
    (hard : Resistant M r)
    (bin : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (test : Pivot.Short (fun w => contract y (M w)) (tpow ones n) l)
    {R : Type} [Fintype R] (g : R → Gate Bits n) (c : R → ℚ)
    (hg : ∀ b p x, g b p x = 0 ∨ g b p x = 1)
    (cover : ∀ a, ∑ b, c b * (weight (g b) a : ℚ) = 1)
    (bits : ∀ b, (1+rate y)*n*width (part y M (g b)) ≤ l) :
    r < ∑ b, width (part y M (g b)) := by
  have size (b : R) : width (part y M (g b)) ≤ 2^n := by
    apply le_trans (b := Fintype.card (Fin n))
    · exact Matrix.rank_le_card_height _
    · simpa using (Nat.lt_two_pow_self (n := n)).le
  have bound (b : R) (i : Fin n) (a : Words Bits n) :
      |part y M (g b) i a| ≤ (2:ℤ)^(rate y*n) := by
    rw [part,← contract_trim,pow_mul]
    exact (ShortMasks.contract_bound y _ (trim_binary (hg b) (bin i)) a).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate y) _)
  rw [show (1+rate y)*n = n+rate y*n by ring] at bits
  choose V fin f cnt kill small using fun b => select _ (size b) (bound b) (bits b)
  have pass := upgrade_selected (M := M) (g := g) f c cover hg bin test
    (fun b e _ => kill b e) small
  apply lt_of_not_ge
  intro low
  have card : Fintype.card (Σ b,V b) ≤ r := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum fun b _ => cnt b).trans low
  exact hard _ card (fun z => f z.1 z.2) (fun z => g z.1) (fun z => hg z.1) pass

end Eto.Hidden
