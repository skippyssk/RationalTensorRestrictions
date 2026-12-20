import NearCost

/-! # A whole interval of bounded integral tensors with binary addition carries -/

namespace Eto.Near
open Filter Finset PermTest
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor

variable {D W : Type} [Fintype W] {A : W → D → ℤ} {v : D → ℤ} {a : ℕ}

structure Interval (A : W → D → ℤ) (a : ℕ) (R : ℕ → D → ℤ) : Prop where
  origin : ∀ j, R 0 j = 0
  small : ∀ m ≤ 2^a, ∀ j, |R m j| ≤ ∑ i, |A i j|
  carry : ∀ m n, m + n ≤ 2^a → ∃ b : W → ℤ, (∀ i, b i = 0 ∨ b i = 1) ∧
    ∀ j, R m j + R n j = R (m+n) j + ∑ i, b i * A i j

private theorem digit (x y : ℝ) :
    ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ = 0 ∨ ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ = 1 := by
  have l : ⌊x⌋ + ⌊y⌋ ≤ ⌊x+y⌋ := Int.le_floor.mpr (by
    rw [Int.cast_add]; exact add_le_add (Int.floor_le _) (Int.floor_le _))
  have h : ⌊x+y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := Int.floor_lt.mpr (by
    push_cast
    linarith [Int.lt_floor_add_one x,Int.lt_floor_add_one y])
  omega

theorem interval_of_close (h : Close A v a) :
    ∃ (R : ℕ → D → ℤ) (b : ℕ → W → ℤ), Interval A a R ∧
      ∀ m j, R m j = m * v j - ∑ i, b m i * A i j := by
  obtain ⟨f,_,e⟩ := h
  let b (m : ℕ) (i : W) := ⌊(m:ℝ) * f i⌋
  let R (m : ℕ) (j : D) := (m:ℤ) * v j - ∑ i, b m i * A i j
  refine ⟨R,b,⟨?_,?_,?_⟩,fun _ _ => rfl⟩
  · simp [R,b]
  · intro m hm j
    apply Close.bound (a := 0)
    refine ⟨fun i => (m:ℝ) * f i - b m i, ?_, ?_⟩
    · intro i
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
    · intro k
      simp only [R,Int.cast_sub, Int.cast_sum,Int.cast_mul,Int.cast_natCast,
        sub_mul,sum_sub_distrib,pow_zero,inv_one]
      have eq : ∑ i, (m:ℝ) * f i * (A i k : ℝ) =
          m * ∑ i, f i * (A i k : ℝ) := by simp only [mul_assoc,mul_sum]
      rw [eq, sub_sub_sub_cancel_right,← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hi : (m:ℝ) ≤ 2^a := by exact_mod_cast hm
      apply (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans_lt
      rw [mul_comm,← lt_div_iff₀ (by positivity), one_div]
      exact e k
  · intro m n _
    refine ⟨fun i => b (m+n) i - b m i - b n i,?_,?_⟩
    · intro i
      simp only [b,Nat.cast_add,add_mul]
      exact digit _ _
    · intro j
      simp only [R,Nat.cast_add, add_mul, sub_mul,sum_sub_distrib]
      ring

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p, Fintype (J p)] {n : ℕ}
  {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem Cost.cancel {x : Words I n → ℤ} {c : ℤ} {r : ℝ} (hc : c ≠ 0)
    (h : Cost u (fun j => c * x j) r) : Cost u x r := by
  obtain ⟨V,fV,B,hb,eq⟩ := h
  let p₀ := Classical.arbitrary P
  refine ⟨V,fV,fun i p a s => (if p = p₀ then (c : ℚ)⁻¹ else 1) * B i p a s,hb,?_⟩
  intro j
  simp only [applyQ_scale, ← mul_sum, ← eq,Int.cast_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast hc : (c:ℚ) ≠ 0)]

theorem rescue {x y : Words I n → ℤ} {s r : ℝ} (M : W → SiteMatrices I J n)
    (hs : (Fintype.card W : ℝ) ≤ s) (c : ℤ) (hc : c ≠ 0) (b : W → ℤ)
    (h : ∀ j, y j = c * x j - ∑ i, b i * contract u (M i) j)
    (hy : Cost u y r) : Cost u x (r+s) := by
  have eq : (fun j => c*x j) = fun j => y j + ∑ i, b i * contract u (M i) j :=
    funext fun j => by rw [h,sub_add_cancel]
  apply Cost.cancel hc
  rw [eq]
  exact hy.add (cost_binary M b hs)

def Separated (I : P → Type) (u : Entry J → ℤ) (q a : ℕ) (r s : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J q) (R : ℕ → Words I q → ℤ),
    (Fintype.card W : ℝ) ≤ r ∧
    (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
    Interval (fun i => contract u (M i)) a R ∧
    ∀ i ≤ 2^a, ∀ j ≤ 2^a, i ≠ j → ¬ Cost u (fun x => R i x - R j x) s

theorem separated_at {r s t' : ℝ} (rs : r + s ≤ t')
    (h : UnstableAt I u n a r t') : Separated I u n a r s := by
  obtain ⟨U,fU,M,x,hc,bit,hn,bad⟩ := h
  obtain ⟨R,b,hR,eq⟩ := interval_of_close hn
  refine ⟨U,fU,M,R,hc,bit,hR,?_⟩
  intro i _ j _ ij less
  apply bad
  have lift := rescue (x := x) M hc ((i:ℤ) - j)
    (sub_ne_zero.mpr (by exact_mod_cast ij)) (fun w => b i w - b j w) (by
      intro k
      rw [eq,eq]
      simp only [sub_mul,sum_sub_distrib]
      ring) less
  obtain ⟨V,fV,B,count,id⟩ := lift
  exact ⟨V,fV,B,count.trans (by rw [add_comm];exact rs),id⟩

def LongIntervals (I : P → Type) (u : Entry J → ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, Separated I u n (L*n) (Real.exp (ε*n)) (Real.exp (δ*n))

theorem long_of_unstable (h : Unstable I u) : LongIntervals I u := by
  obtain ⟨η,hη,all⟩ := h
  let δ := η / 2
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,?_⟩
  intro L ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 2 / δ)
  filter_upwards [all L (min ε δ) (lt_min he pos),eventually_ge_atTop N] with q ex hq
  have le (r : ℝ) (hr : min ε δ ≤ r) :
      Real.exp (min ε δ * q) ≤ Real.exp (r*q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (by positivity))
  have hb : 2 ≤ Real.exp (δ*q) := by
    rw [← Real.log_le_iff_le_exp (by norm_num), mul_comm]
    exact (div_le_iff₀ pos).mp (hN.le.trans (by exact_mod_cast hq))
  have b : Real.exp (min ε δ * q) + Real.exp (δ*q) ≤ Real.exp (η*q) := by
    apply (add_le_add_left (le _ (min_le_right _ _)) (Real.exp (δ*q))).trans
    rw [← two_mul, show η*(q:ℝ) = δ*q + δ*q by unfold δ; ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  obtain ⟨U,fU,M,R,count,good⟩ := separated_at b ex
  exact ⟨U,fU,M,R,count.trans (le _ (min_le_left _ _)),good⟩

theorem divergence [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
    (modular : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    LongIntervals I u :=
  long_of_unstable (instability (dyadic_iff_points.mp modular) fail)

end Eto.Near
