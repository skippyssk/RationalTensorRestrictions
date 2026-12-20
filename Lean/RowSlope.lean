import RowRate

/-! The number of lifts can be fixed before choosing the block length. The same catalogue works for every digit width. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J Z : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]


theorem failure_at [Fintype C] {g : GroupAt P d → ℤ}
    (bad : Witness t u q (2^(q/r)) (d/r) g)
    (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^(q/r))
    (bit : ∀ w i x y, M w i x y = 0 ∨ M w i x y = 1)
    (p : P) (hk : Fibres.bits t u*q ≤ k) :
    ∃ v : out I p q, ∀ a N : ℕ, (∀ R : ℕ, 0 < R → R ≤ N →
       Recover (supply u M p) (demand t q p v) k a R) →
       2^N ≤ (N+1)*2^massBits a (sizeBits J p q r) (dimBits I q) k := by
  have some : ∃ v, rat (demand t q p v) ∉ hull (supply u M p) := by
    by_contra! all
    obtain ⟨blind,x,hx⟩ := bad
    exact hx (test_power t (exact_test (rebuilt M p hc all) blind) x)
  obtain ⟨v,hv⟩ := some
  have le : (2:ℤ)^(Fibres.bits t u*q) ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  obtain ⟨E,pos,bnd,key⟩ := exceptional (column_count p hc) dim_bound
    (fun i x => (column_bound M t bit p i x).trans le)
    (fun x => (input_bound u t (replaceAt p v x)).trans le) hv
  exact ⟨v,fun a N ok => mass_bound pos bnd (fun R lo hi => key a R (ok R lo hi))⟩

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem linear_window (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (r L : ℕ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop,
      ∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
        Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
        ∀ K n : ℕ, precision t u L ≤ K*n →
          ∀ N : ℕ, 0 < N → N ≤ 2^(L*q) →
          Grouped (fun i => contract u (M i)) (tpow t q) ((K+(1+rate u))*q) n N := by
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [tight_order (shortMasks_of_dyadic h) L _ he,eventually_ge_atTop r]
    with q hq le
  obtain ⟨C,fC,M,cnt,bit,all⟩ := hq
  have hc := bit_limit hr le cnt
  refine ⟨C,fC,M,hc,bit,fun K n hn N pos sz => ?_⟩
  rw [add_mul]
  apply grouped_of_tight (all N pos sz) _ (mass_pool M u hc bit)
  exact (Nat.mul_le_mul_right q hn).trans_eq (by ring)



/-- Both the upper construction and the obstruction are simultaneous over the
sites. The free site may be chosen after seeing the catalogue. -/
theorem separation_slope (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ L : ℕ, ∀ᶠ q : ℕ in atTop,
      (∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
        Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
        ∀ K n : ℕ, precision t u L ≤ K*n →
          ∀ (p : P) (v : out I p q) (N : ℕ), 0 < N → N ≤ 2^(L*q) →
          ∀ a : ℕ, n+2 ≤ 2^a →
          Recover (supply u M p) (demand t q p v) ((K+(1+rate u))*q) a N) ∧
      (∀ (C : Type) [Fintype C] (M : C → SiteMatrices I J q),
        Fintype.card C ≤ 2^(q/r) → (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) →
        ∀ (p : P) (k : ℕ), Fibres.bits t u*q ≤ k →
          ∃ v : out I p q, ∀ a N : ℕ, (∀ R : ℕ, 0 < R → R ≤ N →
             Recover (supply u M p) (demand t q p v) k a R) →
             2^N ≤ (N+1)*2^massBits a (sizeBits J p q r) (dimBits I q) k) := by
  obtain ⟨r,hr,bad⟩ := PermTest.height_diverges h fail
  refine ⟨r,hr,fun L => ?_⟩
  filter_upwards [linear_window h r L hr,bad 0] with q good hp
  obtain ⟨C,fC,M,hc,bit,all⟩ := good
  obtain ⟨g,hg⟩ := hp.1
  exact ⟨⟨C,fC,M,hc,bit,fun K n hn p v N pos sz _ cnt =>
    grouped_rows M pos (all K n hn N pos sz) p v cnt⟩,
    fun _ _ _ hc' bit' p _ hk => failure_at hg _ hc' bit' p hk⟩

end
end Eto.Rows
