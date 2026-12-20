import RowStack

/-! Two order criteria at a chosen site. No compatibility of the lists across different rows or moduli is required. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

def dimBits (I : P → Type) [∀ p, Fintype (I p)] (q : ℕ) :=
  Fintype.card (Entry I)*q

def Flexible (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop,
    ∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
      Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
      ∀ N : ℕ, 0 < N → N ≤ 2^(L*q) → ∀ v : out I p q,
        ∃ a, Recover (supply u M p) (demand t q p v) (Fibres.bits t u*q) a N

def Efficient (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop,
    ∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
      Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
      ∀ v : out I p q, Many (supply u M p) (demand t q p v)
        (dimBits I q) (Fibres.bits t u*q) (sizeBits J p q r)

theorem dim_bound : Fintype.card (Words I q) ≤ 2^dimBits I q := by
  rw [Fintype.card_congr (pack I q)]
  exact pad_size I q

theorem flexible_of_uniform (p : P) (h : UniformMod t u) : Flexible t u p := by
  intro r L hr
  filter_upwards [h r L hr] with q hq
  obtain ⟨C,fC,M,m,hc,bit,all⟩ := hq
  refine ⟨C,fC,M,hc,bit,fun N pos sz v => ⟨q/r+2,?_⟩⟩
  exact window_rows M hc bit pos (all N (by exact_mod_cast pos) (by exact_mod_cast sz)) p v

theorem congruent_of_flexible (p : P) (h : Flexible t u p) : Congruent t u := by
  intro r L hr
  let k := Fibres.bits t u
  filter_upwards [h r (L*(1+k)) hr] with q hq
  obtain ⟨C,fC,M,hc,_,ok⟩ := hq
  let N := 2^(L*(1+k)*q)
  refine ⟨k*q,(N:ℤ),?_,via_of_rows M p hc (ok N (by unfold N; positivity) le_rfl)⟩
  unfold N
  rw [show L*(q+k*q) = L*(1+k)*q by ring]
  exact_mod_cast le_refl _

theorem span_of_efficient (p : P) (h : Efficient t u p) : OnSpan t u := by
  intro r hr
  filter_upwards [h r hr] with q hq
  obtain ⟨C,fC,M,hc,bit,ok⟩ := hq
  apply rebuilt M p hc
  intro v
  exact (many_iff (column_count p hc) dim_bound (column_bound M t bit p)
    (fun x => input_bound u t (replaceAt p v x))).mp (ok v)



omit [∀ p,Fintype (I p)] in
theorem slice_span [Fintype C] (M : C → SiteMatrices I J q) (p : P) (v : out I p q)
    (eq : ∃ b : C → ℚ, ∀ x, ((tpow t q x : ℤ):ℚ) = ∑ i, b i*(contract u (M i) x:ℚ)) :
    rat (demand t q p v) ∈ hull (supply u M p) := by
  obtain ⟨b,hb⟩ := eq
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun w => b w.1 * M w.1 p v w.2,?_⟩
  funext x
  simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,rat,demand,hb,basis_sum,supply,Int.cast_sum,Int.cast_mul,
    mul_sum,mul_assoc]

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem efficient_of_exact (p : P)
    (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) : Efficient t u p := by
  intro r hr
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [fullMasks_of_exact h _ he,eventually_ge_atTop r] with q hq le
  obtain ⟨C,fC,M,cnt,bit,test⟩ := hq
  refine ⟨C,fC,M,bit_limit hr le cnt,bit,fun v => ?_⟩
  exact many_of_exact (fun x => input_bound u t (replaceAt p v x))
    (slice_span M p v ((integral_span_iff _ _).mp test))


theorem dyadic_iff_flexible (p : P) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Flexible t u p :=
  ⟨fun h => flexible_of_uniform p (dyadic_iff_uniform.mp h),
   fun h => dyadic_iff_congruent.mpr (congruent_of_flexible p h)⟩

theorem exact_iff_efficient (p : P) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Efficient t u p :=
  ⟨efficient_of_exact p,fun h => exact_iff_span.mpr (span_of_efficient p h)⟩

theorem row_gap (p : P) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
     ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Flexible t u p → Efficient t u p) := by
  rw [dyadic_iff_flexible p,exact_iff_efficient p]

end
end Eto.Rows
