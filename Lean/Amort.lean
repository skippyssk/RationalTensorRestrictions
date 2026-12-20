import ExactForward

/- Blocking over the original Seed order. The basic zero-price hull
operations below are adapted from RationalTensorBridge/ActualSeed.lean. -/
open Real NumberField Filter
open scoped Pointwise
namespace Tensor.Arrays
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

/-- For each requested rate, just one positive power with an exact decomposition.
The scalar of each copy can be absorbed into one site if the sites are nonempty. -/
def OneBlock (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ n : ℕ, 0 < n ∧ ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℚ) (b : K → ℚ),
      (Fintype.card K : ℝ) ≤ exp (ε*n) ∧
      ∀ a : Words I n, (∏ i, ι (x (a i))) =
        ∑ j, b j * ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, ι (y (s i))

end
end Tensor.Arrays

namespace Tensor.Arrays.Amort
open TensorClass Bridge
noncomputable section
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P W A : Type}
local notation "T" => TensorClass Z P

private def Covers (X Y : T) (d : ℝ) := ImagesInHull 0 d (X,0) {(Y,0)}

private lemma Covers.trans {X Y U : T} {d e : ℝ} (h : Covers X Y d)
    (g : Covers Y U e) : Covers X U (d+e) := by
  unfold Covers at *
  simpa only [zero_add] using h.trans (δ' := 0) (e' := e) (C := {(U,0)}) (by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact g)

private lemma Covers.add {X Y : T} {d : ℝ} (h : Covers X Y d) (U : T) :
    Covers (X+U) (Y+U) d := by
  unfold Covers at *
  obtain ⟨n,hn⟩ : ∃ n : ℕ, U.mass ≤ exp n :=
    (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
  simpa using h.add_right (u := (U,0)) le_rfl hn

private lemma Covers.rows {X Y : T} {d : ℝ} (h : Covers X Y d)
    [Fintype A] {g : P → W} {τ : Partitions W A} {S : A → Z}
    (hs : S ∈ (TensorClass.push g X).images τ) :
    ∃ (J : Type) (_ : Fintype J) (R : J → A → Z),
      (Fintype.card J : ℝ) ≤ exp d ∧
      (∀ j, R j ∈ (TensorClass.push g Y).images τ) ∧
      ∀ φ : A → Z, (∀ j, φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0 := by
  obtain ⟨J,inst,q,R,len,mem,img,test⟩ := h g τ S hs
  refine ⟨J,inst,R,len,?_,?_⟩
  · intro j
    simpa only [Set.mem_singleton_iff.mp (mem j)] using img j
  · intro φ hv
    obtain ⟨n,hn⟩ : ∃ n : ℕ, mass φ ≤ exp n :=
      (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
    exact forall_abv_lt_exp_iff.mp (test φ ⟨n,by positivity⟩ hn) fun j _ => hv j

private lemma Covers.of_le {X Y : T} (h : X ≤ Y) : Covers X Y 0 :=
  ImagesInHull.of_le (u := (Y,0)) h le_rfl (Set.mem_singleton _) le_rfl le_rfl

/-- A nonzero scalar multiple of each image has precisely the same annihilators. -/
private lemma Covers.unit {Y : T} {c : Z} (hc : c ≠ 0) (h : scalar c ≤ Y) :
    Covers 0 Y 0 := by
  intro W A _ g τ S hs
  refine ⟨Unit,inferInstance,fun _ => (Y,0),fun _ => c • S,by simp,fun _ => rfl,
    fun _ => h g τ ?_,?_⟩
  · simpa only [add_zero] using Scaling.scale_image hs c
  · intro φ l _
    apply forall_abv_lt_exp_iff.mpr
    intro hv
    simpa [dotProduct_smul,hc] using hv () (by simp)


private lemma Covers.repeat {X Y : T} {d : ℝ} (h : Covers X Y d) (n : ℕ) :
    Covers (n • X) (n • Y) (n*d) := by
  induction n with
  | zero => simpa using Covers.of_le (show (0 : T) ≤ 0 from le_rfl)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,succ_nsmul,succ_nsmul]
    apply (ih.add X).trans
    rw [add_comm _ X,add_comm _ Y]
    exact h.add _

private lemma covers_of_seed {X Y : T} (h : (X,0) ≼ {(Y,0)}) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, Covers (n • X) (n • Y) (ε*n + D) := by
  obtain ⟨D,hD,H⟩ := (Actual.seed_singleton_iff X Y).mp h ε he
  refine ⟨D,hD,?_⟩
  intro n W A _ g τ S hs
  obtain ⟨J,inst,R,len,img,test⟩ := H n g τ S hs
  refine ⟨J,inst,fun _ => (n • Y,0),R,len,fun _ => rfl,img,?_⟩
  intro φ c _
  apply forall_abv_lt_exp_iff.mpr
  intro hv
  exact test φ fun j => hv j (by simp; positivity)

private lemma Covers.ghz_drop [Fintype P] (K : Type) [Fintype K] {d : ℝ} (hd : 0 ≤ d)
    (few : (Fintype.card K : ℝ) ≤ exp d) : Covers (ghz K : T) 0 d := by
  apply ImagesInHull.singleton_zero_of_card_le few
  intro i
  simpa using (one_le_exp hd)

variable [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

private lemma finite_cost (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) (h : OneBlock x y) :
    ∃ d : ℝ, 0 ≤ d ∧ Covers (tensor x) (tensor y) d := by
  classical
  by_cases hy : y = 0
  · subst y
    obtain ⟨n,hn,K,_,M,b,_,eq⟩ := h 1 one_pos
    have hx : x = 0 := by
      funext a
      have hz : (ι (x a)) ^ n = 0 := by simpa [hn.ne'] using eq (fun _ => a)
      exact (map_eq_zero_iff ι RingOfIntegers.coe_injective).mp (eq_zero_of_pow_eq_zero hz)
    subst x
    refine ⟨0,le_rfl,?_⟩
    intro W A _ g τ S hs
    have ez : S = 0 := by
      obtain ⟨E,_,rfl⟩ := hs
      exact map_zero (fibreSum E)
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,
      fun j => j.elim,fun j => j.elim,?_⟩
    intro φ c _
    apply forall_abv_lt_exp_iff.mpr
    simp [ez]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have hs : (scalar (y i) : T) ≤ tensor y := by
    refine (IsSimulatedBy.of_injective (κ := ⊤) (κ' := legs J)
      (μ := fun _ : Unit => y i) (ν := y) (h := fun _ => i) (fun _ _ _ => rfl)
      (fun _ _ => rfl) ?_ (by simp)).classOf_le
    intro j _ hj
    refine ⟨(),funext fun p => ?_⟩
    obtain ⟨_,⟨_,_,rfl⟩,eq⟩ := hj p
    exact Eq.symm eq
  obtain ⟨d,hd,hX⟩ := ((eventually_ge_atTop 0).and
    (ImagesInHull.eventually_singleton_zero (tensor x,0))).exists
  have h0 : Covers (tensor x) 0 d := hX
  refine ⟨d,hd,?_⟩
  simpa using h0.trans (Covers.unit hi hs)


/-- A subexponential diagonal overhead in a sequence of fixed blocks
can be amortized in the native order. The finite tail uses one copy
at a time. In particular no nonzero-supply hypothesis is needed. -/
theorem amortize_one (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) (h : OneBlock x y)
    (blocks : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ (K : Type) (_ : Fintype K),
      (Fintype.card K:ℝ) ≤ exp (ε*m) ∧
      (m • tensor x,0) ≼ {(m • tensor y + ghz K,0)}) :
    (tensor x,0) ≼ {(tensor y,0)} := by
  classical
  obtain ⟨d,hd,tail⟩ := finite_cost x y h
  apply (Actual.seed_singleton_iff _ _).mpr
  intro ε he
  obtain ⟨m,hm,K,inst,few,step⟩ :=
    blocks (ε/2) (half_pos he)
  obtain ⟨D,hD,H⟩ := covers_of_seed step (half_pos he)
  have drop : Covers (m • tensor y + ghz K) (m • tensor y) (ε/2*m) := by
    simpa only [zero_add,add_comm (ghz K)] using
      (Covers.ghz_drop (P := P) K (by positivity : 0 ≤ ε/2*m) few).add (m • tensor y)
  refine ⟨D+m*d,by positivity,?_⟩
  intro n W A _ g τ S hs
  let k := n / m
  let r := n % m
  have eq : k * m + r = n := by
    simpa [k,r,mul_comm] using Nat.div_add_mod n m
  have whole := (H k).trans (drop.repeat k)
  have full := (whole.add (r • tensor x)).trans
    (show Covers (k • m • tensor y + r • tensor x)
        (k • m • tensor y + r • tensor y) (r*d) by
      rw [add_comm _ (r • tensor x),add_comm _ (r • tensor y)]
      exact (tail.repeat r).add _)
  rw [← mul_nsmul,← mul_nsmul,← add_nsmul,← add_nsmul,Nat.mul_comm m k,eq] at full
  have rate : ε/2*k + D + k*(ε/2*m) + r*d ≤ ε*n + (D+m*d) := by
    have kr : (k : ℝ) * m + r = n := by exact_mod_cast eq
    have km : (k:ℝ) ≤ (k:ℝ) * m := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hm : (1:ℝ) ≤ m)
    have rm : (r:ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
    have small : (k:ℝ) + k*m ≤ 2*(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    nlinarith [mul_le_mul_of_nonneg_left small he.le,mul_le_mul_of_nonneg_right rm hd]
  have result : Covers (n • tensor x) (n • tensor y) (ε*n + (D+m*d)) :=
    ImagesInHull.mono full le_rfl rate Set.Subset.rfl
  exact result.rows hs

theorem amortize (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) (h : ExactQ x y)
    (blocks : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ (K : Type) (_ : Fintype K),
      (Fintype.card K:ℝ) ≤ exp (ε*m) ∧
      (m • tensor x,0) ≼ {(m • tensor y + ghz K,0)}) :
    (tensor x,0) ≼ {(tensor y,0)} := by
  exact amortize_one x y
    (fun ε he => ((eventually_gt_atTop 0).and (h ε he)).exists)
    (fun ε he => ((eventually_gt_atTop 0).and (blocks ε he)).exists)

end
end Tensor.Arrays.Amort
#print axioms Tensor.Arrays.Amort.amortize
