import Pivot

/-! # Replacing a short-test family by products with local output gates

The pivot bounds may be certified independently on each rectangle. Selected
rows need only detect the same short relations as the full family there.
Regions may overlap provided their indicators reconstruct the constant one
with rational coefficients. These coefficients never enter the local maps.
-/

open Filter
namespace Eto.MixedCover
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

section Pieces

variable {A W V R : Type}

def Small (U : W → A → ℤ) (l : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (b : B → A), Pivot.Coordinates U b l

variable [Fintype A]

/-- A restricted row family can be replaced by any subfamily with the
same short annihilators. The coordinate bound is needed only on this subfamily. -/
theorem piece [Fintype V] {U : W → A → ℤ} {v : A → ℤ} {l : ℕ}
    (test : Pivot.Short U v l) (g : A → ℤ) (bit : ∀ a, g a = 0 ∨ g a = 1)
    (f : V → W)
    (kernel : ∀ e : A → ℤ, (∀ a, |e a| ≤ (2 : ℤ)^l) →
      (∀ i, ∑ a, e a * (g a * U (f i) a) = 0) →
      ∀ w, ∑ a, e a * (g a * U w a) = 0)
    (small : Small (fun i a => g a * U (f i) a) l) :
    ∀ e : A → ℤ, (∀ i, ∑ a, e a * (g a * U (f i) a) = 0) →
      ∑ a, e a * (g a * v a) = 0 := by
  obtain ⟨B, inst, b, coord⟩ := small
  apply coord.full_tight (v := fun a => g a * v a)
  intro e he hz
  have bound : ∀ a, |e a * g a| ≤ (2 : ℤ)^l := by
    intro a
    rcases bit a with h | h
    · rw [h, mul_zero, abs_zero]
      positivity
    · simpa [h] using he a
  have killed := test (fun a => e a * g a) bound (fun w => by
    simpa only [mul_assoc] using kernel e he hz w)
  simpa only [mul_assoc] using killed

theorem patch [Fintype R] (g : R → A → ℤ) (c : R → ℚ)
    (cover : ∀ a, ∑ r, c r * (g r a : ℚ) = 1)
    (e v : A → ℤ) (hz : ∀ r, ∑ a, e a * (g r a * v a) = 0) :
    ∑ a, e a * v a = 0 := by
  have z (r : R) : ∑ a, (e a : ℚ) * ((g r a : ℚ) * v a) = 0 := by
    exact_mod_cast hz r
  have eq : ∑ a, (e a : ℚ) * v a = 0 := by
    calc
      _ = ∑ a, (∑ r, c r * (g r a : ℚ)) * ((e a : ℚ) * v a) := by simp [cover]
      _ = ∑ r, c r * ∑ a, (e a : ℚ) * ((g r a : ℚ) * v a) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [z]
  exact_mod_cast eq

end Pieces

variable {P : Type} {I J : P → Type} {n : ℕ}

abbrev Gate (I : P → Type) (n : ℕ) := ∀ p, (Fin n → I p) → ℤ

def trim (g : Gate I n) (M : SiteMatrices I J n) : SiteMatrices I J n :=
  fun p x y => g p x * M p x y

theorem trim_binary {g : Gate I n} {M : SiteMatrices I J n}
    (hg : ∀ p x, g p x = 0 ∨ g p x = 1)
    (hM : ∀ p x y, M p x y = 0 ∨ M p x y = 1) :
    ∀ p x y, trim g M p x y = 0 ∨ trim g M p x y = 1 := by
  intro p x y
  rcases hg p x with h | h
  · exact .inl (by simp [trim,h])
  · simpa [trim,h] using hM p x y

variable [Fintype P]

def weight (g : Gate I n) (a : Words I n) : ℤ :=
  ∏ p, g p (fun i => a i p)

theorem weight_binary {g : Gate I n} (hg : ∀ p x, g p x = 0 ∨ g p x = 1)
    (a : Words I n) : weight g a = 0 ∨ weight g a = 1 := by
  by_cases h : ∃ p, g p (fun i => a i p) = 0
  · obtain ⟨p,hp⟩ := h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ p) hp)
  · exact .inr (Finset.prod_eq_one fun p _ =>
      (hg p _).resolve_left (fun he => h ⟨p,he⟩))

variable [DecidableEq P] [∀ p, Fintype (J p)]

theorem contract_trim (u : (∀ p, J p) → ℤ) (g : Gate I n) (M : SiteMatrices I J n)
    (a : Words I n) : contract u (trim g M) a = weight g a * contract u M a := by
  simp only [contract, trim, weight, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [∀ p, Fintype (I p)] {W R : Type} [Fintype R]

def Passes (u : (∀ p, J p) → ℤ) (N : W → SiteMatrices I J n)
    (v : Words I n → ℤ) : Prop :=
  (∀ w p x y, N w p x y = 0 ∨ N w p x y = 1) ∧
  ∀ e : Words I n → ℤ, (∀ w, ∑ a, e a * contract u (N w) a = 0) →
    ∑ a, e a * v a = 0

variable {u : (∀ p, J p) → ℤ} {v : Words I n → ℤ} {l : ℕ}
    {M : W → SiteMatrices I J n} {g : R → Gate I n}

/-- Use only the selected masks on each region. There are ∑ r, |V r| maps.
No coordinate bound on the original family is assumed. -/
theorem upgrade_selected {V : R → Type} [∀ r, Fintype (V r)] (f : ∀ r, V r → W)
    (c : R → ℚ) (cover : ∀ a, ∑ r, c r * (weight (g r) a : ℚ) = 1)
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1)
    (hM : ∀ w p x y, M w p x y = 0 ∨ M w p x y = 1)
    (test : Pivot.Short (fun w => contract u (M w)) v l)
    (kernel : ∀ r, ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ (2 : ℤ)^l) →
      (∀ i, ∑ a, e a * (weight (g r) a * contract u (M (f r i)) a) = 0) →
      ∀ w, ∑ a, e a * (weight (g r) a * contract u (M w) a) = 0)
    (small : ∀ r, Small (fun i a => weight (g r) a * contract u (M (f r i)) a) l) :
    Passes u (fun z : Σ r, V r => trim (g z.1) (M (f z.1 z.2))) v := by
  refine ⟨fun z => trim_binary (hg z.1) (hM _), ?_⟩
  intro e he
  apply patch (fun r => weight (g r)) c cover e v
  intro r
  apply piece test (weight (g r)) (weight_binary (hg r)) (f r) (kernel r) (small r) e
  intro i
  simpa only [contract_trim] using he ⟨r,i⟩

variable [Fintype W]

/-- The rectangles may overlap if their weighted sum is one. -/
theorem upgrade_weighted (c : R → ℚ)
    (cover : ∀ a, ∑ r, c r * (weight (g r) a : ℚ) = 1)
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1)
    (hM : ∀ w p x y, M w p x y = 0 ∨ M w p x y = 1)
    (test : Pivot.Short (fun w => contract u (M w)) v l)
    (small : ∀ r, Small (fun w a => weight (g r) a * contract u (M w) a) l) :
    Passes u (fun z : R × W => trim (g z.1) (M z.2)) v := by
  have h := upgrade_selected (V := fun _ => W) (fun _ w => w) c cover hg hM test
    (fun _ _ _ h => h) small
  exact ⟨fun z => h.1 ⟨z.1,z.2⟩, fun e he => h.2 e fun z => he (z.1,z.2)⟩

/-- A product partition converts a family passing short tests to a family
passing every integral test, with no loss in the local height threshold. -/
theorem upgrade (cover : ∀ a, ∑ r, weight (g r) a = 1)
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1)
    (hM : ∀ w p x y, M w p x y = 0 ∨ M w p x y = 1)
    (test : Pivot.Short (fun w => contract u (M w)) v l)
    (small : ∀ r, Small (fun w a => weight (g r) a * contract u (M w) a) l) :
    Passes u (fun z : R × W => trim (g z.1) (M z.2)) v := by
  apply upgrade_weighted (fun _ => 1) _ hg hM test small
  intro a
  simp only [one_mul]
  exact_mod_cast cover a

/-- For each power we charge for selected copies only. In particular the
untrimmed list may be much larger than the asymptotic budget. -/
def Budget (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ) (n : ℕ) (cost : ℝ) : Prop :=
  ∃ (R W : Type) (_ : Fintype R) (V : R → Type) (_ : ∀ r, Fintype (V r))
    (f : ∀ r, V r → W) (M : W → SiteMatrices I J n) (g : R → Gate I n)
    (c : R → ℚ) (l : ℕ),
    ((∑ r, Fintype.card (V r) : ℕ) : ℝ) ≤ cost ∧
    (∀ a, ∑ r, c r * (weight (g r) a : ℚ) = 1) ∧
    (∀ r p x, g r p x = 0 ∨ g r p x = 1) ∧
    (∀ w p x y, M w p x y = 0 ∨ M w p x y = 1) ∧
    Pivot.Short (fun w => contract u (M w)) (tpow t n) l ∧
    (∀ r, ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ (2 : ℤ)^l) →
      (∀ i, ∑ a, e a * (weight (g r) a * contract u (M (f r i)) a) = 0) →
      ∀ w, ∑ a, e a * (weight (g r) a * contract u (M w) a) = 0) ∧
    ∀ r, Small (fun i a => weight (g r) a * contract u (M (f r i)) a) l

theorem full_masks {t : (∀ p, I p) → ℤ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Budget t u n (Real.exp (ε*n))) :
    FullMasks t u := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨S,T,inst,V,inst',f,N,g',c,k,cnt,cover,hg,hM,test,kernel,small⟩ := hn
  refine ⟨Σ r, V r, inferInstance, fun z => trim (g' z.1) (N (f z.1 z.2)), ?_,
    upgrade_selected f c cover hg hM test kernel small⟩
  rw [Fintype.card_sigma]
  exact cnt

end Eto.MixedCover

#print axioms Eto.MixedCover.upgrade_selected
#print axioms Eto.MixedCover.upgrade_weighted
#print axioms Eto.MixedCover.upgrade
#print axioms Eto.MixedCover.full_masks
