import StackRank
import FullDemand
import PowerBudget

/-!
# Recovering a single useful leaf compression from the modular order

Only the signed tests are used. No bound on the height of the linear
dependences inside the rank witness is needed.
-/
namespace Eto.Rebuild
open Eto.FreeLeg Filter
noncomputable section
variable {P W : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ q,Fintype (I q)] [∀ q,Fintype (J q)] {n : ℕ}

def leafRank (p : P) (y : (∀ q,J q) → ℚ) (M : SiteMatrices I J n) : ℕ :=
  (Matrix.of (freeRows p y (castMasks (fun _ : Unit => M)))).rank

theorem leafRank_clear (p : P) {y v : (∀ q,J q) → ℚ} {d : ℚ}
    (hd : d ≠ 0) (clear : ∀ a, y a * d = v a) (M : SiteMatrices I J n) :
    leafRank p v M = leafRank p y M := by
  let A := castMasks (fun _ : Unit => M)
  have scale : Matrix.of (freeRows p v A) = d^n • Matrix.of (freeRows p y A) := by
    ext s a
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,freeRows,partialRow,slice,powGrid,
      ← clear,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold leafRank
  rw [scale]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd))

variable [Fintype W]

theorem fromList (p : P) (y : (∀ q,J q) → ℚ) (M : W → SiteMatrices I J n)
    {m L : ℕ} (hm : 0 < m)
    (h : m ≤ L * (Matrix.of (freeRows p y (castMasks M))).rank) :
    ∃ w, m ≤ L * Fintype.card W * leafRank p y (M w) := by
  obtain ⟨w,hw⟩ := pickRank _ hm h
  let e : Unit × Grid J n p ≃ Grid J n p := Equiv.punitProd _
  let A := Matrix.of fun j => freeRows p y (castMasks M) (w,j)
  have eq : leafRank p y (M w) = A.rank := A.rank_submatrix e (Equiv.refl _)
  exact ⟨w,by rw [eq]; exact hw⟩

/-- One tuple of binary local maps per power suffices. The map at p
is ignored. The specified budget measures only the rank shortfall. -/
def DenseCompression (p : P) (I : P → Type) [∀ q,Fintype (I q)] (y : (∀ q,J q) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (M : SiteMatrices I J n) (L : ℕ), (∀ q i j, M q i j = 0 ∨ M q i j = 1) ∧
      (L:ℝ) ≤ Real.exp (ε*n) ∧ Fintype.card (Rest p (Grid I n)) ≤ L * leafRank p y M

variable [∀ q, Nonempty (I q)] [∀ q, Nonempty (J q)]
    {x : (∀ q,I q) → ℚ} {y : (∀ q,J q) → ℚ}

theorem compression (p : P) (full : Hub.Full p x) (order : Dyadic x y) :
    DenseCompression p I y := by
  let : Nonempty P := ⟨p⟩
  obtain ⟨a,b,t,u,ha,hb,hx,hy,_⟩ := all_fields order
  have an : (a:ℚ) ≠ 0 := by positivity
  have bn : (b:ℚ) ≠ 0 := by positivity
  have masks := (two_cleared_orders an bn hx hy).1.mp order
  let d := Fintype.card (Rest p I)
  intro ε he
  filter_upwards [masks 0 (ε/2) (half_pos he),power_budget he d (rate u) 0 0] with n hn budget
  obtain ⟨W,fw,M,bound,bit,test⟩ := hn
  simp only [Nat.zero_mul,pow_zero] at test
  have le := (full_power p full an hx n).trans (signedRank p t u M (rest_size p I n) bit test)
  obtain ⟨w,hw⟩ := fromList p (castArray u) M Fintype.card_pos le
  refine ⟨M w,(d*n + rate u*n + 2) * Fintype.card W,bit w,?_,?_⟩
  · rw [Nat.mul_comm]
    simpa only [Nat.add_zero,pow_zero,Nat.mul_one,add_mul] using budget _ bound
  · rw [← leafRank_clear p bn hy]
    exact hw

end
end Eto.Rebuild
#print axioms Eto.Rebuild.compression
