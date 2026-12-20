import GroupSplit

/-!
# Grouping the sites of a rational dyadic comparison

Take the product of local matrices in each of the two groups. The total
bit budget for one group is bounded by the old budget times the number
of sites. The copy count, error exponent and integral correction stay
unchanged under the coordinate bijection.
-/

namespace Eto.Incidence
noncomputable section
open Filter
variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type} {n : ℕ}

/-- The true side is the chosen subset, and the false side its complement. -/
abbrev sides (I : P → Type) (S : Finset P) (b : Bool) :=
  Label I (if b then S else Sᶜ)

/-- The inverse sends a tuple to its two restrictions. -/
def joinSites (I : P → Type) (S : Finset P) :
    (∀ b, sides I S b) ≃ (∀ p, I p) where
  toFun a p := if hp : p ∈ S then a true ⟨p,hp⟩ else a false ⟨p,Finset.mem_compl.mpr hp⟩
  invFun x _ p := x p.val
  left_inv a := by
    funext b
    cases b
    · funext p
      simp only [dite_eq_right (Finset.mem_compl.mp p.property)]
    · funext p
      have hp : p.val ∈ S := p.property
      simp only [dite_eq_left hp]
  right_inv x := by
    funext p
    by_cases h : p ∈ S <;> simp [h]

def two (S : Finset P) (x : (∀ p, I p) → ℚ) (a : ∀ b, sides I S b) : ℚ :=
  x (joinSites I S a)

@[simp] theorem two_split (S : Finset P) (x : (∀ p, I p) → ℚ) (a : ∀ p, I p) :
    two S x ((joinSites I S).symm a) = x a := by
  rw [two, Equiv.apply_symm_apply]

private theorem prod_height {D : Type} [Fintype D] {h k : ℕ} {u : D → ℝ}
    (hu : ∀ i, Height h (u i)) (hk : Fintype.card D * h ≤ k) :
    Height k (∏ i, u i) := by
  choose d hd t ht using fun i => (hu i).2
  refine ⟨?_,∑ i, d i,?_,∏ i, t i,?_⟩
  · rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (hu i).1)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm h]
    exact pow_le_pow_right₀ (by norm_num) hk
  · refine (Finset.sum_le_sum fun i _ => hd i).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hk
  · rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ => ht i

private def pairMap (S : Finset P)
    (M : ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
    (b : Bool) (r : Fin n → sides I S b) (s : Fin n → sides J S b) : ℝ :=
  ∏ p : ↥(if b then S else Sᶜ), M p.val (fun i => r i p) (fun i => s i p)

private theorem pair_product (S : Finset P)
    (M : ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
    (a : Words (sides I S) n) (s : Words (sides J S) n) :
    (∏ b, pairMap S M b (fun i => a i b) (fun i => s i b)) =
      ∏ p, M p (fun i => joinSites I S (a i) p) (fun i => joinSites J S (s i) p) := by
  rw [Fintype.prod_bool, ← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    unfold pairMap
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp : p.val ∈ S := p.property
    simp [joinSites,hp]
  · rw [← Finset.prod_coe_sort Sᶜ]
    unfold pairMap
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [joinSites,Finset.mem_compl.mp p.property]

theorem grouped [∀ p, Fintype (J p)] {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (S : Finset P) (h : Dyadic x y) :
    Dyadic (I := sides I S) (J := sides J S) (two S x) (two S y) := by
  intro ε he c hc
  obtain ⟨H,hH⟩ := h ε he c hc
  refine ⟨Fintype.card P * H,?_⟩
  filter_upwards [hH] with n hn
  obtain ⟨K,inst,M,z,count,bound,err⟩ := hn
  let e (I : P → Type) : Words (sides I S) n ≃ Words I n :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) (joinSites I S)
  refine ⟨K,inst,fun j => pairMap S (M j),fun a => z (e I a),count,?_,?_⟩
  · intro j b r s
    unfold pairMap
    refine prod_height (h := H*n) (fun p => bound j p.val _ _) ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  · intro a
    have eq (j : K) :
        (∑ s : Words (sides J S) n,
          (∏ b, pairMap S (M j) b (fun i => a i b) (fun i => s i b)) *
          ∏ i, (two S y (s i) : ℝ)) =
        ∑ s : Words J n,
          (∏ p, M j p (fun i => e I a i p) (fun i => s i p)) *
          ∏ i, (y (s i) : ℝ) := by
      refine Fintype.sum_equiv (e J) _ _ fun s => ?_
      rw [pair_product]
      rfl
    simp only [eq]
    exact err (e I a)

end
end Eto.Incidence

#print axioms Eto.Incidence.joinSites
#print axioms Eto.Incidence.two_split
#print axioms Eto.Incidence.grouped
