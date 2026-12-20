import TripleBase

/-! # Combining independent signed and partial families at one power

The first family comes from the modular comparison and supplies rank
bounds. The second family is chosen independently on two of the sites,
and its missing quotient is computed over the rationals.
-/

namespace Eto.Rebuild.Triple
open OAI.NumberTheory.Transcendence.Tensor Filter
noncomputable section

variable {I J : Fin 3 → Type} {n : ℕ}

abbrev At (I J : Fin 3 → Type) (n : ℕ) (p : Fin 3) := Arm I n p → Arm J n p → ℚ

def maps (A : At I J n 0) (B : At I J n 1) (C : At I J n 2) : KMatrix ℚ I J n :=
  pack (I := At I J n) A B C

theorem power_entry (x : (∀ p, I p) → ℚ) (a : Words I n) :
    power x n (fun k => a k 0) (fun k => a k 1) (fun k => a k 2) =
    ∏ k, x (a k) :=
  congrArg (fun b : Words I n => ∏ k, x (b k)) ((input I n).left_inv a)

variable [∀ p, Fintype (J p)] {W V : Type}

def missing (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) (n : ℕ)
    (A : W → At I J n 0) (B : W → At I J n 1) : ℕ :=
  defect (columns (power y n) A B) (rows x n)

def Identity (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) (n : ℕ)
    {T : Type} [Fintype T] (M : T → KMatrix ℚ I J n) : Prop :=
  ∀ a : Words I n, (∏ k, x (a k)) =
    ∑ j, ∑ s : Words J n, (∏ p, M j p (fun k => a k p) (fun k => s k p)) * ∏ k, y (s k)

/-- An exact family gives zero defect when its last local maps are forgotten. -/
theorem forget [Fintype W] (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ)
    (M : W → KMatrix ℚ I J n) (eq : Identity x y n M) :
    missing x y n (fun w => M w 0) (fun w => M w 1) = 0 := by
  let S := columns (power y n) (fun w => M w 0) (fun w => M w 1)
  let U := Submodule.span ℚ (Set.range S)
  have h (f : Arm I n 2) : rows x n f ∈ U := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨fun s => M s.1 2 f s.2, ?_⟩
    ext d e
    have h' := eq (word d e f)
    simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      S, columns, from_columns, rows, Matrix.of_apply]
    exact (Finset.sum_congr rfl (fun w _ => image_eq y (M w) (word d e f))).trans h'.symm
  have top : Submodule.span ℚ (Set.range (U.mkQ ∘ rows x n)) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    change U.mkQ (rows x n f) = 0
    exact LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact h f)
  change Module.finrank ℚ (Submodule.span ℚ (Set.range (U.mkQ ∘ rows x n))) = 0
  rw [top]
  simp

variable [∀ p, Fintype (I p)] [Fintype W] [Fintype V]

/-- The witness family M and the partial maps A,B need not be related.
Only the latter must have small defect. -/
theorem separate {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ} {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : ∀ j, x j * a = t j) (hy : ∀ j, y j * b = u j)
    (M : V → SiteMatrices I J n)
    (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (tests : ∀ z : Words I n → ℤ, (∀ j, |z j| ≤ 1) →
      (∀ w, ∑ j, z j * contract u (M w) j = 0) → ∑ j, z j * tpow t n j = 0)
    (A : W → At I J n 0) (B : W → At I J n 1) :
    ∃ (T : Type) (_ : Fintype T) (N : T → KMatrix ℚ I J n),
      Fintype.card T = Fintype.card W + missing x y n A B *
        ((Fintype.card (I 1)*n + rate u*n + 2) * Fintype.card V) ∧
      Identity x y n N := by
  obtain ⟨c,hc⟩ := pay t u M bit tests
  obtain ⟨T,inst,A',B',C',cnt,eq⟩ := repair (power y n) A B (rows x n) c
    (fun f => unscale ha hb hx hy f (c f) (hc f))
  refine ⟨T,inst,fun w => maps (A' w) (B' w) (C' w),cnt,fun j => ?_⟩
  rw [← power_entry x j]
  refine (eq (fun k => j k 0) (fun k => j k 1) (fun k => j k 2)).trans ?_
  exact Finset.sum_congr rfl fun w _ => image_eq y (maps (A' w) (B' w) (C' w)) j

end
end Eto.Rebuild.Triple

#print axioms Eto.Rebuild.Triple.forget
#print axioms Eto.Rebuild.Triple.separate
