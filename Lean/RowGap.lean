import RowOrders

/-! One difficult row must survive in every catalogue of any separating pair, regardless of the chosen site. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

def massBits (a b d k : ℕ) :=
  let s := denomBits a d k
  s*2^s + denomBits b d k + s*2^s

theorem factorial_bound (s : ℕ) :
    (2^s).factorial ≤ 2^(s*2^s) := by
  rw [pow_mul]
  exact Nat.factorial_le_pow _

theorem mass_bound {a b d k E N : ℕ} (pos : 0 < E) (bound : E ≤ 2^denomBits b d k)
    (cover : ∀ R : ℕ, 0 < R → R ≤ N →
      R ∣ (2^denomBits a d k).factorial * E * (2^denomBits a d k).factorial) :
    2^N ≤ (N+1)*2^massBits a b d k := by
  let D := (2^denomBits a d k).factorial
  have dvd : N.lcmUpto ∣ D * E * D := by
    apply Finset.lcm_dvd
    intro i hi
    exact cover i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have h := Nat.le_of_dvd (show 0 < D * E * D by unfold D; positivity) dvd
  apply (Chebyshev.two_pow_le_mul_lcmUpto N).trans
  apply Nat.mul_le_mul_left
  apply h.trans
  simp only [massBits,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (factorial_bound _) bound) (factorial_bound _)

/-- The same row and integer control every later choice of support, modulus and lift. -/
def Obstruction [Fintype C] (t : Entry I → ℤ) (u : Entry J → ℤ) (q r : ℕ)
    (M : C → SiteMatrices I J q) (p : P) : Prop :=
  let b := sizeBits J p q r
  let d := dimBits I q
  let k := Fibres.bits t u*q
  ∃ (v : out I p q) (E : ℕ), 0 < E ∧ E ≤ 2^denomBits b d k ∧
    (∀ a R : ℕ, Recover (supply u M p) (demand t q p v) k a R →
       R ∣ (2^denomBits a d k).factorial * E * (2^denomBits a d k).factorial) ∧
    (∀ a N : ℕ, (∀ R : ℕ, 0 < R → R ≤ N →
       Recover (supply u M p) (demand t q p v) k a R) →
       2^N ≤ (N+1)*2^massBits a b d k)

theorem row_obstruction [Fintype C] {g : GroupAt P d → ℤ}
    (bad : Witness t u q (2^(q/r)) (d/r) g)
    (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^(q/r))
    (bit : ∀ w i x y, M w i x y = 0 ∨ M w i x y = 1)
    (p : P) : Obstruction t u q r M p := by
  have some : ∃ v, rat (demand t q p v) ∉ hull (supply u M p) := by
    by_contra! all
    obtain ⟨blind,x,hx⟩ := bad
    exact hx (test_power t (exact_test (rebuilt M p hc all) blind) x)
  obtain ⟨v,hv⟩ := some
  obtain ⟨E,pos,le,key⟩ := exceptional (column_count p hc) dim_bound
    (column_bound M t bit p) (fun x => input_bound u t (replaceAt p v x)) hv
  exact ⟨v,E,pos,le,key,fun a N ok => mass_bound pos le (fun R lo hi => key a R (ok R lo hi))⟩


/-- An explicit rational interface. Each B is a new site matrix, indexed by the
whole output and input words there. The other sites retain their original maps. -/
theorem rational_rows [Fintype C] (M : C → SiteMatrices I J q)
    (hc : Fintype.card C ≤ 2^(q/r))
    (bit : ∀ w i x y, M w i x y = 0 ∨ M w i x y = 1)
    (p : P) (ok : ∀ v, Many (supply u M p) (demand t q p v)
      (dimBits I q) (Fibres.bits t u*q) (sizeBits J p q r)) :
    ∃ B : C → out I p q → out J p q → ℚ, ∀ x : Words I q,
      ((tpow t q x:ℤ):ℚ) = ∑ i, ∑ j, B i (pack I q x p) j *
        (contract u (basisAt (M i) p j) x:ℚ) := by
  have inside (v) := (many_iff (column_count p hc) dim_bound (column_bound M t bit p)
    (fun x => input_bound u t (replaceAt p v x))).mp (ok v)
  choose z hz using fun v => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (inside v)
  refine ⟨fun i v j => z v (i,j),fun x => ?_⟩
  have val := congrFun (hz (pack I q x p)) x
  have eq : replaceAt p (pack I q x p) x = x := by simp [replaceAt]
  simpa only [Finset.sum_apply,Fintype.sum_prod_type,Function.comp_apply,Pi.smul_apply,
    smul_eq_mul,rat,supply,demand,eq] using val.symm

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem separating_rows (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ L : ℕ, ∀ᶠ q : ℕ in atTop,
      (∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
        Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
        ∀ (p : P) (v : out I p q) (N : ℕ), 0 < N → N ≤ 2^(L*q) →
          Recover (supply u M p) (demand t q p v) (Fibres.bits t u*q) (q/r+2) N) ∧
      (∀ (C : Type) [Fintype C] (M : C → SiteMatrices I J q),
        Fintype.card C ≤ 2^(q/r) → (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) →
        ∀ p : P, Obstruction t u q r M p) := by
  obtain ⟨r,hr,bad⟩ := PermTest.height_diverges h fail
  refine ⟨r,hr,fun L => ?_⟩
  filter_upwards [dyadic_iff_uniform.mp h r L hr,bad 0] with q good hp
  obtain ⟨C,fC,M,m,hc,bit,all⟩ := good
  obtain ⟨g,hg⟩ := hp.1
  refine ⟨⟨C,fC,M,hc,bit,fun p v N pos sz => ?_⟩,fun _ _ _ hc' bit' p =>
    row_obstruction hg _ hc' bit' p⟩
  exact window_rows M hc bit pos (all N (by exact_mod_cast pos) (by exact_mod_cast sz)) p v

end
end Eto.Rows
