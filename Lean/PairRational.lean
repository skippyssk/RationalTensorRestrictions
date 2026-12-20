import PairExact

/-!
# Rational supplies for the two-site case
-/
namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
noncomputable section

variable {P D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
variable {I J : P → Type} {n : ℕ}

variable [∀ i, Fintype (J i)]

theorem ExactRestriction.supply {x : (∀ i,I i) → ℚ} {y z : (∀ i,J i) → ℚ}
    (p : P) (b : ℚ) (h : ExactRestriction x z) (hy : ∀ i, y i * b = z i) :
    ExactRestriction x y := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨W,fw,M,cnt,eq⟩ := hn
  refine ⟨W,fw,fun j s u v => M j s u v * (if s = p then b^n else 1),cnt,?_⟩
  intro a
  rw [eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [← hy, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_ite_eq', Finset.mem_univ,ite_true]
  ring

variable [∀ i, Fintype (I i)]

/-- For a diagonal demand on two sites with all other legs fixed,
the two errors can be removed at any prescribed positive overhead. -/
theorem pair_exact (p q : P) (hpq : p ≠ q) (f : I p → D) (g : I q → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (base : ∀ i,I i)
    (y : (∀ i,J i) → ℚ)
    (h : Dyadic (fun x => (PairTarget p q f g x : ℚ)) y) :
    ExactRestriction (fun x => (PairTarget p q f g x : ℚ)) y := by
  let : Nonempty P := ⟨p⟩
  obtain ⟨a,b,t,u,_,hb,_,hy,_⟩ := concrete_all_fields h
  let X := PairTarget p q f g
  have hX : ∀ i, (X i : ℚ) * 1 = (X i : ℚ) := fun _ => mul_one _
  have hw := (matrix_iff_cleared one_ne_zero (by positivity) hX hy).mp h
  have hi := (matrix_iff_cleared one_ne_zero one_ne_zero hX
    (fun j => mul_one (u j : ℚ))).mpr hw
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  obtain ⟨r,hr⟩ := hg.hasRightInverse
  exact ExactRestriction.supply p b (Pair.exact p q f g s r base u hpq hs hr hi) hy

end
end Eto
