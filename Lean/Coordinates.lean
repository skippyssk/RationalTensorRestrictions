import OAI.NumberTheory.Transcendence.TensorRate.Layout
import OAI.NumberTheory.RankCircuits.Modular.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi

/-!
Read the modular matrix comparison in explicit coordinates.
Adapted from the rational tensor bridge (PacketStatement, ActualComparison,
ActualBack). All integer coefficients use the type ℤ directly.
-/

open Real Filter Finset
namespace Eto
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

abbrev Words (I : P → Type) (n : ℕ) := Fin n → ∀ p, I p

/-- Entry bound and denominator bound, in bits. -/
def Height (h : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 2^h ∧ ∃ d : ℕ, d ≤ h ∧ ∃ t : ℤ, (2:ℝ)^d * x = t

/-- At most subexponentially many copies, linear height, a large integral
power-of-two multiple, and an exponentially small real remainder. -/
def Dyadic (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
      (z : Words I n → ℤ),
      (Fintype.card K : ℝ) ≤ (2:ℝ)^(ε*n) ∧
      (∀ j p r s, Height (H*n) (M j p r s)) ∧
      ∀ a, |(∏ i, (x (a i) : ℝ)) -
        (∑ j, ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, (y (s i) : ℝ)) -
        2^(c*n) * (z a : ℝ)| ≤ ((2:ℝ)^(c*n))⁻¹

end

private theorem small_of_height {k : ℕ} {x : ℝ} (hx : Height k x) :
    ∃ y : ℚ, (y : ℝ) = x ∧ Small k y := by
  obtain ⟨hb,d,hd,t,ht⟩ := hx
  let a : ℤ := 2^(k-d) * t
  have ha : (a : ℝ) = 2^k * x := by
    simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← ht,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel hd]
  let y : ℚ := a / 2^k
  have hy : (y : ℝ) = x := by
    unfold y
    push_cast
    rw [ha]
    field_simp
  refine ⟨y,hy,?_,a,div_mul_cancel₀ _ (by positivity)⟩
  rw [← hy] at hb
  exact_mod_cast hb

private theorem floor_budget {c n m : ℕ} (hc : 0 < c) (hn : c ≤ n)
    (h : (m : ℝ) ≤ (2:ℝ)^((1/(2*c:ℝ))*n)) : m ≤ 2^(n/c) := by
  have hp : 1 ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr (by simpa)
  have hl : n ≤ 2 * c * (n/c) := by
    have hh := Nat.mod_lt n hc
    have hq := Nat.mod_add_div n c
    have hg := Nat.mul_le_mul_left c hp
    rw [mul_one] at hg
    rw [mul_assoc,two_mul]
    omega
  have he : (1/(2*c:ℝ))*n ≤ (↑(n/c):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hl
  have : (m : ℝ) ≤ 2^(n/c) := by
    apply h.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast this

section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- Read the coordinate maps as local factors in the source layout. The
smaller copy rate absorbs the floor in the source broadcast budget. -/
theorem comparison_of_dyadic {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (h : Dyadic x y) : Comparison (cart I) x (cart J) y := by
  intro c hc
  obtain ⟨k,hk⟩ := h (1/(2*c:ℝ)) (by positivity) c hc
  refine ⟨k,?_⟩
  filter_upwards [hk,eventually_ge_atTop c] with n hn hcn
  obtain ⟨K,inst,M,z,count,bound,err⟩ := hn
  choose N he hb using fun j p r s => small_of_height (bound j p r s)
  let v (j : K) (p : P) (w : Words I n × Words J n) :=
    N j p (fun i => w.1 i p) (fun i => w.2 i p)
  let t (j : K) (w : Words I n × Words J n) := ∏ p, v j p w
  refine ⟨fun w => ∑ j, t j w,⟨K,inst,t,floor_budget hc hcn count,?_,fun _ => rfl⟩,?_⟩
  · intro j
    refine ⟨v j,?_,fun p w => hb j p _ _,?_⟩
    · intro p w u e
      exact congrArg₂ (N j p) (funext fun i => e.1 i p rfl) (funext fun i => e.2 i p rfl)
    · intro w
      rw [finprod_eq_prod_of_fintype]
  · intro a
    refine ⟨z a,?_⟩
    simp only [applyK,finsum_eq_sum_of_fintype,tpow_apply,t,v,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simp only [he]
    exact err a

end

private theorem height_of_small {k : ℕ} {x : ℚ} (hx : Small k x) :
    Height k (x : ℝ) := by
  obtain ⟨hb,z,hz⟩ := hx
  refine ⟨by exact_mod_cast hb,k,le_rfl,z,?_⟩
  rw [mul_comm]
  exact_mod_cast hz

private theorem copy_budget {n d m : ℕ} {ε : ℝ} (he : 0 < ε) (hd : 1/ε < d)
    (h : m ≤ 2^(n/d)) : (m : ℝ) ≤ (2:ℝ)^(ε*n) := by
  have h₁ : (1:ℝ) ≤ ε * d := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hd).le
  have h₂ : (d:ℝ) * ((n/d:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n d
  have h₃ : ((n/d:ℕ) : ℝ) ≤ ε*n :=
    calc
      _ ≤ (ε*d)*((n/d:ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) h₁
      _ ≤ ε*n := by rw [mul_assoc]; gcongr
  have hc : (m:ℝ) ≤ 2^(n/d) := by exact_mod_cast h
  rw [← Real.rpow_natCast] at hc
  exact hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₃)

variable {P : Type} {I J : P → Type}

private theorem local_entry {n k : ℕ} (p : P)
    (f : Words I n × Words J n → ℚ)
    (hf : (((cart I).pow n).prod ((cart J).pow n)).At p f)
    (hb : ∀ w, Small k (f w)) :
    ∃ M : (Fin n → I p) → (Fin n → J p) → ℚ, (∀ r s, Small k (M r s)) ∧
      ∀ w, f w = M (fun i => w.1 i p) (fun i => w.2 i p) := by
  let fits (r : Fin n → I p) (s : Fin n → J p) (w : Words I n × Words J n) :=
    (fun i => w.1 i p) = r ∧ (fun i => w.2 i p) = s
  have aux (r s) : ∃ y : ℚ, Small k y ∧ ∀ w, fits r s w → f w = y := by
    by_cases h : ∃ w, fits r s w
    · obtain ⟨w,e⟩ := h
      refine ⟨_,hb w,fun u g => hf u w ⟨?_,?_⟩⟩
      · rintro i _ rfl
        exact congrFun (g.1.trans e.1.symm) i
      · rintro i _ rfl
        exact congrFun (g.2.trans e.2.symm) i
    · exact ⟨0,⟨by simp,0,by simp⟩,fun w g => (h ⟨w,g⟩).elim⟩
  choose M b e using aux
  exact ⟨M,b,fun w => e _ _ w ⟨rfl,rfl⟩⟩

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

/-- Each factor in the source mixture depends only on its two local words.
Unused matrix entries can be filled with zero, including on empty formats. -/
theorem dyadic_of_comparison {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (h : Comparison (cart I) x (cart J) y) : Dyadic x y := by
  intro ε he c _
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 0 < d := by
    have : (0:ℝ) < d := lt_trans (by positivity) hd
    exact_mod_cast this
  obtain ⟨k,hk⟩ := h.get c hd'
  refine ⟨k,?_⟩
  filter_upwards [hk] with n hn
  obtain ⟨F,⟨K,inst,t,count,pure,eq⟩,err⟩ := hn
  choose f loc small fact using pure
  choose M hb agree using fun j p => local_entry p (f j p) (loc j p) (small j p)
  have split (j : K) (w : Words I n × Words J n) :
      t j w = ∏ p, M j p (fun i => w.1 i p) (fun i => w.2 i p) := by
    rw [fact,finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun p _ => agree j p w
  choose z bound using err
  refine ⟨K,inst,fun j p r s => (M j p r s : ℝ),z,
    copy_budget he hd count,fun j p r s => height_of_small (hb j p r s),?_⟩
  intro a
  have ha := bound a
  simp only [applyK,finsum_eq_sum_of_fintype,tpow_apply,eq,split,Finset.sum_mul] at ha
  rw [Finset.sum_comm] at ha
  have hh := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at hh
  exact hh

theorem dyadic_iff_comparison {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ} :
    Dyadic x y ↔ Comparison (cart I) x (cart J) y :=
  ⟨comparison_of_dyadic,dyadic_of_comparison⟩


end Eto
