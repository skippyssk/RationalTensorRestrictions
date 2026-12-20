import TrainPower
import Mathlib.Analysis.SpecificLimits.Normed

/-! Removing the height loss by arbitrarily many repetitions of one
matrix test. The test degree is fixed only after selecting the train. -/

namespace Eto.Trains
open Filter
open OAI.NumberTheory.EllipticRank.Star.Pump
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

private theorem remove_linear {x y K : ℕ}
    (h : ∀ n : ℕ, 0 < n → x^n ≤ (K*n + 2)*y^n) : x ≤ y := by
  by_cases hy : y = 0
  · simpa [hy] using h 1 (by decide)
  by_contra! hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hr : (1:ℝ) < x / (y : ℝ) := (one_lt_div hy').mpr (by exact_mod_cast hx)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨n,lt,hn⟩ := ((lim.eventually
    (gt_mem_nhds (show (0:ℝ) < ((K:ℝ)+2)⁻¹ by positivity))).and
    (eventually_gt_atTop 0)).exists
  have bound : (x:ℝ)^n ≤ ((K:ℝ)*n + 2)*(y:ℝ)^n := by exact_mod_cast h n hn
  rw [pow_one, div_pow, div_div_eq_mul_div, ← one_div, div_lt_div_iff₀
    (by positivity) (by positivity)] at lt
  have hb : ((K:ℝ)*n + 2)*(y:ℝ)^n ≤ (n*(y:ℝ)^n)*((K:ℝ)+2) := by
    rw [mul_right_comm (n : ℝ) ((y:ℝ)^n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

private theorem prod_bound {n h : ℕ} (f : Fin n → ℤ) (hf : ∀ i, |f i| ≤ 2^h) :
    |∏ i, f i| ≤ 2^(h*n) := by
  rw [Finset.abs_prod, pow_mul]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |f i|)
      (g := fun _ => (2:ℤ)^h) (fun _ _ => abs_nonneg _) (fun i _ => hf i))

variable {B D X W : Type} [Fintype B] [Fintype D] [Fintype X] [Fintype W]
    {c bits a k h l R d : ℕ}

/-- Rank estimate for an arbitrary degree d matrix test on a train of
scalar multiples of integral letters. No upper bound on d is needed. -/
theorem train_rank (v : X → ℤ) (z : W → X → ℤ) (w : W → X → ℚ)
    (α : W → ℚ) (e : ∀ j x, w j x = α j * z j x)
    (Q : Train bits c (fun x => (v x : ℚ)) w)
    (size : Fintype.card X ≤ 2^a) (height : ∀ x, |v x| ≤ 2^k)
    (A : B → D → (Fin d → X) → ℤ)
    (width : Fintype.card D ≤ 2^h) (coeff : ∀ b j x, |A b j x| ≤ 2^l)
    (prec : a*d + k*d + (h+l) < c*d)
    (rank : ∀ u : Fin d → W, (out A (sequence (fun i => z (u i)))).rank ≤ R) :
    (out A (tpow v d)).rank ≤ 2^(bits*d)*R := by
  classical
  obtain ⟨H,_,small⟩ := (bounded α z).exists
  apply remove_linear (K := h+(a*d+(l+H*d)))
  intro n hn
  let m := n*d
  let U := ↥(Q.use m)
  let β (u : U) := ∏ i, α (u.val i)
  let Z (u : U) := sequence (fun i => z (u.val i))
  let F := repeatTest n A
  have err (x : Fin m → X) :
      Error (c*m) (((tpow v m x : ℤ) : ℚ) - ∑ u : U, β u * Z u x) := by
    have q := Q.error m x
    rw [← cast_tpow, ← Finset.sum_attach] at q
    simpa only [message,e,Finset.prod_mul_distrib,β,Z,sequence,Int.cast_prod] using! q
  have size' : Fintype.card (Fin m → X) ≤ 2^(a*m) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul 2 a]
    exact Nat.pow_le_pow_left size _
  have width' : Fintype.card (Fin n → D) ≤ 2^(h*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left width _
  have coeff' (b j x) : |F b j x| ≤ 2^(l*n) :=
    prod_bound _ (fun _ => coeff _ _ _)
  have prec' : a*m + k*m + (h*n+l*n) < c*m := by
    convert Nat.mul_lt_mul_of_pos_right prec hn using 1 <;> unfold m <;> ring
  have rank' (u : U) : (out F (Z u)).rank ≤ R^n := by
    unfold F Z
    rw [repeat_rank]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using!
      Finset.prod_le_prod (s := Finset.univ) (g := fun _ => R)
        (fun (i : Fin n) _ => rank (group n d W u.val i))
  have result := finite_estimate F (tpow v m) Z β size'
    (fun x => prod_bound _ (fun i => height (x i))) width' coeff' prec' err
    (H := H*m) (fun u x => prod_bound _ (fun i => small (u.val i) (x i))) rank'
  have card : Fintype.card U ≤ 2^(bits*m) := by
    rw [Fintype.card_coe]
    exact Q.card _
  rw [show h*n + (a*m + (l*n + H*m)) = (h+(a*d+(l+H*d)))*n by unfold m; ring,
    show (out F (tpow v m)).rank = (out A (tpow v d)).rank ^ n from repeat_same n A v] at result
  apply result.trans
  rw [mul_pow, ← pow_mul, show bits*d*n = bits*m by unfold m; ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card)

end Eto.Trains

#print axioms Eto.Trains.train_rank
