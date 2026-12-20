import RowScale

/-! A finite precision test with a distinction between the available and sufficient list sizes. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]


/-- One denominator per row, fixed before picking the modulus. It can be
taken to be one in the construction from the modular hypothesis. -/
def Tests (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) (q r L k a : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
    Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
    ∀ v : out I p q, ∃ s : ℤ, s ≠ 0 ∧
      s.natAbs ≤ 2^denomBits (sizeBits J p q r) (dimBits I q) (k*q) ∧
      ∀ R : ℕ, 0 < R → R ≤ 2^(L*q) →
        Adjusted (supply u M p) (demand t q p v) (k*q) a R s

def Below (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ L k a : ℕ, Fibres.bits t u ≤ k ∧
    1 + Fintype.card (J p) < L ∧ k*2^a < L ∧
    ∀ᶠ q : ℕ in atTop, Tests t u p q r L k a

theorem below_span (p : P) (h : Below t u p) : OnSpan t u := by
  intro r hr
  obtain ⟨L,k,a,hk,h1,h2,all⟩ := h r hr
  filter_upwards [all,beyond (d := Fintype.card (Entry I)) h1 h2 r] with q hq big
  obtain ⟨C,fC,M,hc,bit,ok⟩ := hq
  apply rebuilt M p hc
  intro v
  obtain ⟨s,nz,lim,good⟩ := ok v
  by_contra bad
  have le : (2:ℤ)^(Fibres.bits t u*q) ≤ 2^(k*q) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right q hk)
  exact big.not_ge (weighted_mass (column_count p hc) dim_bound
    (fun i x => (column_bound M t bit p i x).trans le)
    (fun x => (input_bound u t (replaceAt p v x)).trans le) bad nz lim good)

theorem efficient_below (p : P) (h : Efficient t u p) : Below t u p := by
  intro r hr
  let k := Fibres.bits t u
  let L := 2 + Fintype.card (J p) + Fintype.card (Entry I) + (k+k)
  refine ⟨L,k,0,le_rfl,by unfold L; omega,by simp only [pow_zero,mul_one,L]; omega,?_⟩
  filter_upwards [h r hr] with q hq
  obtain ⟨C,fC,M,hc,bit,ok⟩ := hq
  refine ⟨C,fC,M,hc,bit,fun v => ?_⟩
  have wc := column_count (J := J) p hc
  have hw := column_bound (u := u) M t bit p
  have ht : ∀ x, |demand t q p v x| ≤ 2^(k*q) :=
    fun x => input_bound u t (replaceAt p v x)
  have inside := (many_iff wc dim_bound hw ht).mp (ok v)
  obtain ⟨s,nz,lim,all⟩ := uniform_scale wc dim_bound hw ht inside
  exact ⟨s,nz,lim,fun R _ _ => all R⟩

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem exact_iff_below (p : P) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Below t u p :=
  ⟨fun h => efficient_below p (efficient_of_exact p h),
    fun h => exact_iff_span.mpr (below_span p h)⟩

theorem modular_tests (p : P) (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (r L K n a : ℕ) (hr : 0 < r) (hn : precision t u L ≤ K*n)
    (ha : n+2 ≤ 2^a) :
    ∀ᶠ q : ℕ in atTop, Tests t u p q r L (K+(1+rate u)) a := by
  filter_upwards [linear_window h r L hr] with q good
  obtain ⟨C,fC,M,hc,bit,all⟩ := good
  refine ⟨C,fC,M,hc,bit,fun v => ⟨1,one_ne_zero,?_,fun N pos sz => ?_⟩⟩
  · simpa only [Int.natAbs_one] using (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
      (n := denomBits (sizeBits J p q r) (dimBits I q) ((K+(1+rate u))*q)))
  exact adjust_one (grouped_rows M pos (all K n hn N pos sz) p v ha)


end
end Eto.Rows
