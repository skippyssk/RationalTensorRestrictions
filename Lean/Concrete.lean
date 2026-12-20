import Eto

/-!
# A purely matrix formulation of the finite lists in the blocked test

One catalogue consists of matrices on q copies. A second finite family is
indexed by the possible remainders 0 through b*q. An empty remainder
contributes exactly 1. Neither the matrices nor the block-length bounds
depend on n or the supplied partition. The reasoning for extracting a
local matrix adapts `ActualBack.local_entry` in RationalTensorBridge.
-/

open Filter
namespace Eto
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor

variable {P : Type} {I J : P → Type} {q n N r : ℕ}

abbrev SiteMatrices (I J : P → Type) (q : ℕ) :=
  ∀ p, (Fin q → I p) → (Fin q → J p) → ℤ

private theorem factors (p : P) (f : Words J q × Words I q → ℤ)
    (hf : (((cart J).pow q).prod ((cart I).pow q)).At p f) :
    ∃ M : (Fin q → I p) → (Fin q → J p) → ℤ,
      ∀ w, f w = M (fun i => w.2 i p) (fun i => w.1 i p) := by
  let fits (a : Fin q → I p) (s : Fin q → J p) (w : Words J q × Words I q) :=
    (fun i => w.2 i p) = a ∧ (fun i => w.1 i p) = s
  have aux (a s) : ∃ z : ℤ, ∀ w, fits a s w → f w = z := by
    by_cases h : ∃ w, fits a s w
    · obtain ⟨w,e⟩ := h
      refine ⟨f w,fun u g => hf u w ⟨?_,?_⟩⟩
      · rintro i _ rfl
        exact congrFun (g.2.trans e.2.symm) i
      · rintro i _ rfl
        exact congrFun (g.1.trans e.1.symm) i
    · exact ⟨0,fun w g => (h ⟨w,g⟩).elim⟩
  choose M e using aux
  exact ⟨M,fun w => e _ _ w ⟨rfl,rfl⟩⟩

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

/-- The value on one output word after applying the local matrices. -/
def contract (u : (∀ p,J p) → ℤ) (M : SiteMatrices I J q) (x : Words I q) : ℤ :=
  ∑ y : Words J q, (∏ i, u (y i)) * ∏ p, M p (fun i => x i p) (fun i => y i p)

/-- Cartesian power kernels admit literal integer matrices for each site. -/
theorem Palette.matrices [Nonempty P] {u : (∀ p,J p) → ℤ}
    (A : Palette (cart I) (cart J) u q) :
    ∃ M : A.I → SiteMatrices I J q, ∀ j x, contract u (M j) x = A.z j x := by
  have h (j : A.I) : ∃ M : SiteMatrices I J q, ∀ x, contract u M x = A.z j x := by
    obtain ⟨k,hk,eq⟩ := A.valid j
    obtain ⟨f,hf,ef⟩ := hk.factor_all
    choose M e using fun p => factors p (f p) (hf p)
    refine ⟨M,fun x => ?_⟩
    rw [eq, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl (fun y _ => by simp only [ef,e,tpow_apply])
  exact Classical.skolem.mp h

/-- The term associated to a full-block list and at most one tail.
The summation over the supplier's coordinates is literal in `contract`. -/
def term (u : (∀ p,J p) → ℤ) (e : Split n N q r)
    (M : Fin N → SiteMatrices I J q) (T : SiteMatrices I J r) (x : Words I n) : ℤ :=
  (∏ a, contract u (M a) (front e x a)) *
    (if r = 0 then 1 else contract u T (back e x))

/-- Finite lists of literal integer matrices before n and σ, common blocks
across all summands, a common denominator, and simultaneous small errors. -/
def Concrete (K : Type) [Field K] [CharZero K] (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :
    Prop :=
  ∀ (c : ℕ) (ε : ℝ) (b : ℕ), 0 < c → 0 < ε → 0 < b →
  ∃ q H : ℕ, 0 < q ∧
  ∃ (A : Type) (_ : Fintype A) (D : Fin (b*q+1) → Type) (_ : ∀ r, Fintype (D r))
    (M : A → SiteMatrices I J q) (T : ∀ r, D r → SiteMatrices I J r.val),
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin n → Fin n,
    (∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ b) →
    ∃ (N : ℕ) (r : Fin (b*q+1)) (e : Split n N q r.val),
      n = N*q+r.val ∧
      (∀ i j, σ i = σ j → EtoB2.block (e i) = EtoB2.block (e j)) ∧
      ∃ (W : Type) (_ : Fintype W) (a : W → Fin N → A) (v : W → D r)
        (d : ℕ) (k : W → ℤ),
        (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧ d ≤ H*n ∧
        (∀ i, |k i| ≤ (2:ℤ)^(H*n)) ∧
        (∀ i (τ : K →+* ℂ), ‖τ ((k i : K) / 2^d)‖ ≤ (2:ℝ)^(H*n)) ∧
        ∀ x : Words I n, ∃ (z : ℤ) (l : K),
          ((∏ j, t (x j) : ℤ) : K) =
            (∑ i, ((k i : K) / 2^d) * (term u e (M ∘ a i) (T r (v i)) x : K)) +
              2^(c*n) * z + l ∧
          ∀ τ : K →+* ℂ, ‖τ l‖ ≤ ((2:ℝ)^(c*n))⁻¹

variable [Nonempty P] {K : Type} [Field K] [CharZero K]

theorem Adelic.concrete {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Adelic K (cart I) t (cart J) u) : Concrete K t u := by
  classical
  intro c ε b hc he hb
  obtain ⟨q,H,hq,A,T,h0,large⟩ := h c ε b hc he hb
  obtain ⟨M,hm⟩ := A.matrices
  choose U hu using fun r => (T r).matrices
  refine ⟨q,H,hq,A.I,A.fin,fun r => (T r.val).I,fun r => (T r.val).fin,M,
    fun r => U r.val,?_⟩
  filter_upwards [large] with n hn σ small
  obtain ⟨N,r,e,hr,len,seed,W,fin,a,v,d,k,hw,hd,hk,hk',err⟩ := hn σ small
  refine ⟨N,⟨r,by omega⟩,e,len,seed,W,fin,a,v,d,k,hw,hd,hk,hk',?_⟩
  intro x
  have same (i : W) : term u e (M ∘ a i) (U r (v i)) x =
      word e A (T r) (a i) (v i) x := by
    simp only [term,word,Function.comp_apply,hm,hu]
    split
    · subst r
      simp [h0]
    · rfl
  simpa only [same,tpow_apply] using err x

variable [∀ p, Fintype (I p)]

theorem matrix_to_concrete (K : Type) [Field K] [CharZero K]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j)
    (h : Dyadic x y) : Concrete K t u :=
  (matrix_to_adelic K ha hb hx hy h).concrete

/-- Choose integral representatives once, before the number field and before
any of the tests. The construction also applies if an alphabet is empty. -/
theorem concrete_all_fields {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ} (h : Dyadic x y) :
    ∃ (a b : ℕ) (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ),
      0 < a ∧ 0 < b ∧ (∀ i, x i * a = t i) ∧ (∀ j, y j * b = u j) ∧
      ∀ (L : Type) [Field L] [CharZero L], Concrete L t u := by
  obtain ⟨a,b,t,u,ha,hb,hx,hy,g⟩ := all_fields h
  exact ⟨a,b,t,u,ha,hb,hx,hy,fun L _ _ => (g L).concrete⟩

end Eto
#print axioms Eto.concrete_all_fields
#print axioms Eto.Palette.matrices
#print axioms Eto.Adelic.concrete
#print axioms Eto.matrix_to_concrete
