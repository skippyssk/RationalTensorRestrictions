import ImagePack
import BlindPass

/-! A Hamming witness of bounded total mass can be pushed at every degree.
In a sparse list, expand only the exceptional slots into output spikes. The
number of colors then depends on the size of one word alphabet and the
regular list, independently of the number of slots. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  {d q r : ℕ} {g : GroupAt P d → ℤ} {u : Entry J → ℤ}

theorem push_mass {G X : Type} [Fintype G] (w : G → Fin d → X) (z : G → ℤ)
    (x : Fin d → X) : |push w z x| ≤ ∑ i, |z i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem BallBlind.kill_small (hr : 2 ≤ r) (hq : r ≤ q)
    (h : BallBlind (Extra (letters I)) u q (q*d/(r/2)) g)
    {C : Type} [Fintype C] (M : C → SiteMatrices I J q)
    (c : Fin d → C) (hs : Sparse c (2^(q/r)) (d/r))
    (size : Fintype.card C ≤ 2^((letters I+2)*q)) (x : Fin d → Words I q) :
    (∑ σ, g σ * Trains.sequence (fun i => contract u (M (c i))) (act σ x)) = 0 := by
  obtain ⟨S,z,hS,hz⟩ := pack_image (m := letters I) hr hq c
    ((card_le_univ _).trans size) hs
  simp only [transport,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  exact grouped_sum (key c) (fun b => factor M b x y) _ (fun b => h.test c S z hS hz b y)

private def pointMap (y : Entry J) (a : Words I q) : SiteMatrices I J q :=
  fun p i j => if ∀ b, i b = a b p ∧ j b = y p then 1 else 0

omit [∀ p, Fintype (I p)] in
private theorem pointMap_value (y : Entry J) (a x : Words I q) :
    contract u (pointMap y a) x = if x = a then (u y)^q else 0 := by
  have e (j : Words J q) : (∀ p, ∀ b, x b p = a b p ∧ j b p = y p) ↔
      x = a ∧ j = fun _ => y := by
    constructor
    · intro h
      exact ⟨funext fun k => funext fun p => (h p k).1,
        funext fun k => funext fun p => (h p k).2⟩
    · rintro ⟨rfl,rfl⟩ p k
      exact ⟨rfl,rfl⟩
  simp only [contract, pointMap, prod_ite_zero, mem_univ, forall_true_left, e, prod_const_one]
  by_cases ha : x = a
  · simp [ha]
  · simp [ha]

private theorem small_alphabet {C : Type} (T : Finset C) (hT : T.card ≤ 2^(q/r))
    (I : P → Type) [∀ p,Fintype (I p)] (hq : 0 < q) :
    Fintype.card (↥T ⊕ Words I q) ≤ 2^((letters I+2)*q) := by
  rw [Fintype.card_sum, Fintype.card_coe]
  have h₁ : T.card ≤ 2^((letters I+1)*q) :=
    hT.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self q r).trans (by nlinarith)))
  have h₂ : Fintype.card (Words I q) ≤ 2^((letters I+1)*q) :=
    (degree_le I q).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hx := Nat.add_le_add h₁ h₂
  rw [← two_mul, ← pow_succ'] at hx
  exact hx.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

set_option maxHeartbeats 800000 in
theorem BallBlind.kill_sparse (hr : 2 ≤ r) (hq : r ≤ q) (hd : 0 < d)
    (h : BallBlind (Extra (letters I)) u q (q*d/(r/2)) g)
    {C : Type} (M : C → SiteMatrices I J q)
    (c : Fin d → C) (hs : Sparse c (2^(q/r)) (d/r)) (x : Fin d → Words I q) :
    (∑ σ, g σ * Trains.sequence (fun i => contract u (M (c i))) (act σ x)) = 0 := by
  by_cases hu : ∃ y, u y ≠ 0
  case neg =>
    push Not at hu
    have h0 (a : Words J q) : ∏ i, u (a i) = 0 :=
      prod_eq_zero (mem_univ (⟨0,by omega⟩ : Fin q)) (hu _)
    apply sum_eq_zero
    intro σ _
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ (⟨0,hd⟩ : Fin d))
      (by simp only [contract,h0,zero_mul,sum_const_zero])
  obtain ⟨y,hy⟩ := hu
  obtain ⟨T,hT,hE⟩ := hs
  let N : ↥T ⊕ Words I q → SiteMatrices I J q := Sum.elim (fun a => M a.val) (pointMap y)
  let label (i : Fin d) (a : Words I q) : ↥T ⊕ Words I q :=
    if hx : c i ∈ T then .inl ⟨c i,hx⟩ else .inr a
  have sparse (z : Fin d → Words I q) :
      Sparse (fun i => label i (z i)) (2^(q/r)) (d/r) := by
    refine ⟨univ.image (Sum.inl : ↥T → ↥T ⊕ Words I q),
      card_image_le.trans (by simpa using hT), (card_le_card ?_).trans hE⟩
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun hx => ?_⟩
    simp only [mem_filter,mem_image] at hi
    exact hi.2 ⟨⟨c i,hx⟩,mem_univ _,by simp [label,hx]⟩
  let R := (u y)^q
  let coeff (i : Fin d) (a : Words I q) : ℤ :=
    if c i ∈ T then (if a = x i then R else 0) else contract u (M (c i)) a
  have per (i : Fin d) (b : Words I q) :
      R * contract u (M (c i)) b =
      ∑ a, coeff i a * contract u (N (label i a)) b := by
    by_cases hx : c i ∈ T
    · simp [coeff,label,hx,N]
    · simp [coeff,label,hx,N,pointMap_value,R,mul_comm]
  have perword (z : Fin d → Words I q) :
      R^d * Trains.sequence (fun i => contract u (M (c i))) z =
      ∑ w : Fin d → Words I q, (∏ i, coeff i (w i)) *
        Trains.sequence (fun i => contract u (N (label i (w i)))) z := by
    calc
      _ = ∏ i, R * contract u (M (c i)) (z i) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        rfl
      _ = _ := by simp only [per, Fintype.prod_sum, prod_mul_distrib, Trains.sequence]
  apply (mul_eq_zero.mp (show R^d *
    (∑ σ, g σ * Trains.sequence (fun i => contract u (M (c i))) (act σ x)) = 0 from ?_)).resolve_left
      (pow_ne_zero d (pow_ne_zero q hy))
  simp_rw [mul_sum,mul_left_comm (R^d) (g _),perword,mul_sum,
    mul_left_comm (g _) (∏ _, _)]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (h.kill_small hr hq N _ (sparse w)
    (small_alphabet T hT I (by omega)) x)

variable [Nonempty P] {t : Entry I → ℤ}

/-- The two-error comparison rules out every bounded-mass Hamming witness,
simultaneously at every positive degree, with no upper bound on the degree. -/
theorem all_degree (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (s a : ℕ) (hs : 0 < s) :
    ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, 0 < d → ∀ g : GroupAt P d → ℤ,
      BallWitness t u q (q*d/s) g → (2:ℤ)^(a*q*d) < ∑ σ, |g σ| := by
  let r := 2*s
  have hr : 2 ≤ r := by unfold r; omega
  filter_upwards [simultaneous h a (r*r) (by positivity), eventually_ge_atTop r]
    with q test hq d hd g witness
  obtain ⟨C,_,M,pass⟩ := test
  obtain ⟨U,sz,stable,check⟩ := (pass d hd).1
  obtain ⟨blind,x,nz⟩ := witness
  have h0 : r/2 = s := by unfold r; omega
  rw [← h0] at blind
  let w : GroupAt P d → Fin d → Words I q := fun σ => act σ x
  by_contra! le
  apply nz
  have g0 := check (push w g) (fun z => (push_mass w g z).trans le) (by
    intro c hc
    rw [push_dot]
    have cost : (orbit c).card ≤ U.card := small_orbit id stable hc
    exact blind.kill_sparse hr hq hd M c
      (few_of_small c ((cost.trans sz).trans_lt (few_budget (by omega : 0 < r)))) x)
  rw [push_dot] at g0
  simp only [row_eq]
  exact g0

end
end Eto.PermTest
#print axioms Eto.PermTest.all_degree
