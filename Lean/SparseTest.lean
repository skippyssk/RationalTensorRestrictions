import OrbitRates
import OrbitFew
import OrbitMany

/-!
# One degree of symmetric forms with a short list and arbitrary exceptions

Except for at most floor(d/r) positions, the supply word uses at most
2^floor(q/r) different tuples of site maps. All the maps, including the
exceptions, may depend on the form under consideration.
-/
namespace Eto.Trains
open Filter
open OAI.NumberTheory.Transcendence.Tensor
variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {r q : ℕ}

def Separates (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (r q : ℕ)
    (f : (Fin (degree I q) → Words I q) → ℤ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin (degree I q))) x, f (x ∘ σ) = f x) ∧
    (∀ w : Fin (degree I q) → SiteMatrices I J q, Sparse w (2^(q/r)) (degree I q/r) →
      ∑ x, f x * value (contract u) w x = 0) ∧
    ∑ x, f x * tpow (tpow t q) (degree I q) x ≠ 0

def SparsePass (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :=
  ∀ r : ℕ, 0 < r → ∃ᶠ q : ℕ in atTop, ¬ ∃ f, Separates t u r q f

theorem no_separator {allowed : ((Fin (degree I q) → Words I q) → ℤ) → Prop}
    (hr : 0 < r) (h : CheckAt t u (r*r) q allowed) :
    ∀ f, Separates t u r q f → ¬ allowed f := by
  intro f sep ha
  exact sep.2.2 (h f sep.1 ha (fun w hw => sep.2.1 w (few_of_small w (hw.trans_lt (few_budget hr)))))

def letters (I : P → Type) [∀ p,Fintype (I p)] := Fintype.card (∀ p,I p)

theorem degree_le (I : P → Type) [∀ p,Fintype (I p)] (q : ℕ) :
    degree I q ≤ 2^(letters I*q) := by
  unfold degree Words
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem sparse_of_heights (h : AllHeights t u) : SparsePass t u := by
  intro r hr
  exact (h (r*r) (by positivity)).mono fun _ test ⟨f,sep⟩ => no_separator hr test f sep trivial

variable [∀ p,Nonempty (I p)]

theorem heights_of_sparse (h : SparsePass t u) : AllHeights t u := by
  intro r hr
  let R := (letters I+2)*2*r
  have rp : 0 < R := by unfold R; positivity
  refine ((h R rp).and_eventually (eventually_ge_atTop R)).mono ?_
  rintro q ⟨pass,hq⟩ f inv _ kill
  by_contra nz
  apply pass
  refine ⟨f,inv,?_,nz⟩
  rintro w ⟨s,hs,ex⟩
  exact kill w ((many_of_cover w (by positivity) Fintype.card_pos s hs ex).trans
    (many_budget hr hq (degree_le I q)))

variable [Nonempty P]

theorem height_gap
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (r a : ℕ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, ∀ f, Separates t u r q f →
      ∃ x, (2:ℤ)^(a*q*degree I q) < |f x| := by
  filter_upwards [bounded_checks h (r*r) a (by positivity)] with q test f sep
  by_contra! le
  exact no_separator hr test f sep le

variable [∀ p,Nonempty (J p)]

theorem exact_iff_sparse :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ SparsePass t u :=
  exact_iff_heights.trans ⟨sparse_of_heights,heights_of_sparse⟩

/-- If the two orders disagree on an integral pair, separators exist
at all sufficiently large block sizes. The height bound fails for every
constant, eventually for every possible separator. -/
theorem divergence
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ a : ℕ, ∀ᶠ q : ℕ in atTop,
      (∃ f, Separates t u r q f) ∧
      (∀ f, Separates t u r q f → ∃ x, (2:ℤ)^(a*q*degree I q) < |f x|) := by
  have no : ¬ SparsePass t u := fun pass => fail (exact_iff_sparse.mpr pass)
  unfold SparsePass at no
  obtain ⟨r,hr⟩ := not_forall.mp no
  obtain ⟨pos,ev⟩ := not_imp.mp hr
  refine ⟨r,pos,fun a => ?_⟩
  filter_upwards [not_frequently.mp ev,height_gap h r a pos] with q sep tall
  exact ⟨not_not.mp sep,tall⟩

end Eto.Trains

#print axioms Eto.Trains.exact_iff_sparse
#print axioms Eto.Trains.divergence
