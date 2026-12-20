import FullBase
import PairExact

/-! # The unrestricted test gives an exact identity using the same masks -/
namespace Eto
open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

theorem integral_span_iff {A W : Type} [Fintype A] [Fintype W] (v : A → ℤ) (R : W → A → ℤ) :
    (∀ e : A → ℤ, (∀ w, ∑ a, e a * R w a = 0) → ∑ a, e a * v a = 0) ↔
    ∃ b : W → ℚ, ∀ a, (v a : ℚ) = ∑ w, b w * (R w a : ℚ) := by
  constructor
  · intro h
    suffices ∃ b : W → ℚ, ∀ a, algebraMap (𝓞 ℚ) ℚ (v a) =
        ∑ w, b w * algebraMap (𝓞 ℚ) ℚ (R w a) by
      simpa only [map_intCast] using this
    apply (Tensor.Arrays.exact_forms_iff (L := ℚ) (fun a => (v a : 𝓞 ℚ))
      (fun w a => (R w a : 𝓞 ℚ))).mp
    intro φ hφ
    apply Rat.ringOfIntegersEquiv.injective
    simp only [dotProduct, map_sum, map_mul, map_intCast, map_zero]
    apply h
    intro w
    simpa [dotProduct] using
      congrArg Rat.ringOfIntegersEquiv (hφ w)
  · rintro ⟨b,eq⟩ e hz
    have H (w : W) : ∑ a, (e a : ℚ) * (R w a : ℚ) = 0 := by exact_mod_cast hz w
    have z : ∑ a, (e a : ℚ) * (v a : ℚ) = 0 := by
      simp only [eq,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm (_ : ℚ) (b _), ← Finset.mul_sum, H, mul_zero,
        Finset.sum_const_zero]
    exact_mod_cast z

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem FullMasks.exact (h : FullMasks t u) :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨W,inst,M,cnt,_,test⟩ := hn
  obtain ⟨b,hb⟩ := (integral_span_iff (tpow t n) (fun w => contract u (M w))).mp test
  let p₀ := Classical.arbitrary P
  refine ⟨W,inst,fun j p a s => (if p = p₀ then b j else 1) * (M j p a s : ℚ),cnt,?_⟩
  intro a
  have hv := hb a
  simp only [tpow_apply,contract,Int.cast_sum, Int.cast_prod, Int.cast_mul] at hv
  rw [hv]
  simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg _ (mul_comm _ _)

end Eto
