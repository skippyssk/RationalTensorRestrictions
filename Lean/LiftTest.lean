import LiftMix

/-! A common real catalogue, an arbitrary collection of integer points,
and exact reconstruction by scalars and a product of real maps. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {D C : Type} {d q r k m b c l : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (J p)]

/-- The number of catalogue images is charged. The intermediate format, number
of integer points, real maps, and all real coefficients are unrestricted. -/
def Via (t : Entry I → ℤ) (u : Entry J → ℤ) (q r : ℕ) (rel : ℤ → ℝ → Prop) : Prop :=
  ∃ (K : P → Type) (_ : ∀ p,Fintype (K p))
    (C D : Type) (_ : Fintype C) (_ : Fintype D)
    (M : C → Maps K (Block J q)) (V : D → Entry K → ℤ) (f : D → C → ℝ)
    (a : D → ℝ) (N : Maps (Block I q) K),
    Fintype.card C ≤ r ∧
    (∀ j x, rel (V j x) (∑ w, f j w * pull (M w) (power u q) x)) ∧
    power t q = pull N (fun x => ∑ j, a j * (V j x : ℝ))

def Precise (k l : ℕ) (z : ℤ) (y : ℝ) : Prop :=
  |z| ≤ 2^k ∧ |(z : ℝ) - y| < ((2:ℝ)^l)⁻¹

def Exact (z : ℤ) (y : ℝ) : Prop := (z : ℝ) = y

def Nearby (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∃ k : ℕ,
    Via t u q (2^(q/r)) (Precise k (L*(q+k)))

def OnSpan (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, Via t u q (2^(q/r)) Exact

variable {t : Entry I → ℤ} {u : Entry J → ℤ} {g : GroupAt P d → ℤ}

theorem test_combo [Fintype D] (V : D → Entry K → ℤ) (a : D → ℝ)
    (h : ∀ (j : Fin d → D) (x : Fin d → Entry K),
      (∑ σ, (g σ : ℝ) * ∏ i, (V (j i) (rep σ x i) : ℝ)) = 0) :
    test (fun x => ∑ w, a w * (V w x : ℝ)) g := by
  intro x
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp only [mul_left_comm (g _ : ℝ) (∏ i, a (j i)),← mul_sum,h j x,mul_zero]

theorem exact_test (hv : Via t u q r Exact) (h : Blind u q r m g) :
    test (power t q) g := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,hc,eq,decode⟩ := hv
  rw [decode]
  apply test_pull _ N
  apply test_combo
  intro j x
  unfold Exact at eq
  simp only [eq]
  apply selective h M (fun i => f (j i)) _ x
  exact fun c _ => ⟨univ,by simpa using hc,by simp⟩

set_option maxHeartbeats 750000 in
theorem approx_test (hv : Via t u q r (Precise k l)) (h : Blind u q r m g)
    (hd : 0 < d) (hb : Fintype.card (GroupAt P d) ≤ 2^b) (hc : ∀ s, |g s| ≤ 2^c)
    (gap : d + b + c + (k+1)*d < l*(m+1)) : test (power t q) g := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,cnt,rel,decode⟩ := hv
  rw [decode]
  apply test_pull _ N
  apply test_combo
  intro j x
  by_cases nz : ∃ y, power u q y ≠ 0
  · let Y (i : Fin d) (z : Entry K) := ∑ w, f (j i) w * pull (M w) (power u q) z
    let v (σ : GroupAt P d) (i : Fin d) := V (j i) (rep σ x i)
    let y (σ : GroupAt P d) (i : Fin d) := Y i (rep σ x i)
    have van : (∑ σ, g σ * ∏ i, v σ i) = 0 := by
      apply truncate g v y (fun σ i => (rel (j i) (rep σ x i)).1)
        (fun σ i => (rel (j i) (rep σ x i)).2.le) hb hc gap
      intro S hs
      exact mixed_vanish nz h M cnt (fun i => f (j i))
        (fun i z => (V (j i) z : ℝ) - Y i z) S hs x
    change (∑ σ, (g σ : ℝ) * ∏ i, (v σ i : ℝ)) = 0
    exact_mod_cast van
  push Not at nz
  have eq (w z) : V w z = 0 := by
    have e := (rel w z).2.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    simp only [pull,nz,zero_mul,sum_const_zero,mul_zero,sub_zero] at e
    have bound : |V w z| < 1 := by exact_mod_cast e
    rw [abs_lt] at bound
    omega
  simp [eq,zero_pow hd.ne']

end
end Eto.Lift
