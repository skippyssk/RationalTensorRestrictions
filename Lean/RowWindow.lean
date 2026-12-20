import RowSite

/-! Every modular comparison supplies row reconstructions. Restricting a catalogue to one output row does not restrict the choice of input word at that site. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

variable [Fintype C]

omit [∀ p,Fintype (I p)] in
theorem slice_mod (M : C → SiteMatrices I J q) (p : P) (v : out I p q) {N : ℕ}
    {V : Words I q → ℤ}
    (h : MatchMod (fun i => contract u (M i)) V N) :
    MatchMod (supply u M p) (V ∘ replaceAt p v) N := by
  obtain ⟨z,hz⟩ := h
  refine ⟨fun w => z w.1 * M w.1 p v w.2,fun x => ?_⟩
  simpa only [Fintype.sum_prod_type,Function.comp_apply,supply,basis_sum,
      mul_sum,mul_assoc] using hz (replaceAt p v x)

omit [Fintype P] [∀ p,Fintype (I p)] in
theorem scaled [Fintype D] {V : D → Words I q → ℤ} (z : D → ℤ)
    (N : ℕ) (pos : 0 < N) (eq : ∀ x, (N:ℤ) * tpow t q x = ∑ j, z j*V j x)
    (p : P) (v : out I p q) :
    rat (demand t q p v) ∈ hull (fun j => V j ∘ replaceAt p v) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun j => (N:ℚ)⁻¹ * (z j:ℚ),?_⟩
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,rat,demand,
    mul_assoc,← mul_sum]
  apply mul_left_cancel₀ (by positivity : (N:ℚ) ≠ 0)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact_mod_cast (eq (replaceAt p v x)).symm

theorem window_rows (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^(q/r))
    (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) {N : ℕ} (pos : 0 < N)
    (eq : TwoMod (fun i => contract u (M i)) (tpow t q) m N)
    (p : P) (v : out I p q) :
    Recover (supply u M p) (demand t q p v) (Fibres.bits t u*q) (q/r+2) N := by
  let A := fun i => contract u (M i)
  obtain ⟨v',z,b,hv,hz,dec⟩ := eq
  let V : Option (Option C) → Words I q → ℤ := fun j => j.elim v' (fun i => i.elim z A)
  have val (j) : SmallMod A (V j) N := by
    rcases j with _ | (_ | i)
    · exact hv
    · exact hz
    · exact column_mod A _ _
  let g : Option (Option C) → ℤ := fun j => j.elim 1 (fun i => i.elim (2^m) b)
  refine ⟨Option (Option C),inferInstance,fun j => V j ∘ replaceAt p v,?_,?_,
    fun j => slice_mod M p v (val j).2,scaled g N pos ?_ p v⟩
  · simp only [Fintype.card_option,pow_add]
    have : 0 < (2:ℕ)^(q/r) := by positivity
    omega
  · intro j x
    exact ((val j).1 _).trans ((mass_pool M u hc bit _).trans (pow_le_pow_right₀
      (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
  · intro x
    simp only [Fintype.sum_option,V,g,Option.elim_none,Option.elim_some,one_mul]
    exact (dec x).trans (add_assoc _ _ _)


theorem input_bound (u : Entry J → ℤ) (t : Entry I → ℤ)
    (x : Words I q) : |tpow t q x| ≤ (2:ℤ)^(Fibres.bits t u*q) := by
  have cap (y) : |t y| ≤ 2^Fibres.bits t u := by
    apply le_trans _ (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide)
      (show rate t ≤ Fibres.bits t u by unfold Fibres.bits; omega))
    apply le_trans _ (mass_rate t)
    exact single_le_sum (fun i _ => abs_nonneg (t i)) (mem_univ y)
  exact Fibres.height_target cap q (pack I q x)

omit [Fintype C] in
theorem column_bound (M : C → SiteMatrices I J q) (t : Entry I → ℤ)
    (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (p : P) (w : C × out J p q) (x : Words I q) :
    |supply u M p w x| ≤ (2:ℤ)^(Fibres.bits t u*q) := by
  apply (ShortMasks.contract_bound u _ (binaryAt (M w.1) (bit w.1) p w.2) x).trans
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity) _ _
  exact (mass_rate u).trans (pow_le_pow_right₀ (by norm_num)
    (by unfold Fibres.bits; omega))

def sizeBits (J : P → Type) [∀ p, Fintype (J p)] (p : P) (q r : ℕ) :=
    q/r + Fintype.card (J p)*q + 1

omit [∀ p,Fintype (I p)] [Fintype P] [DecidableEq P] in
theorem column_count (p : P) (hc : Fintype.card C ≤ 2^(q/r)) :
    Fintype.card (C × out J p q)+1 ≤ 2^sizeBits J p q r := by
  rw [sizeBits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_add,pow_mul]
  have le := Nat.mul_le_mul hc (Nat.pow_le_pow_left
    (Nat.lt_two_pow_self (n := Fintype.card (J p))).le q)
  have pos : 0 < 2^(q/r)*((2:ℕ)^Fintype.card (J p))^q := by positivity
  omega

end
end Eto.Rows
