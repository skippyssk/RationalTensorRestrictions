/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualOrder

/-!
The native weighted order can express arbitrarily large exponential cutoffs
using a second alternative, the target itself at log price one.
-/
open Real NumberField Filter
open scoped Pointwise
namespace Tensor.Actual
open TensorClass Arrays Bridge
open OAI.NumberTheory.Transcendence.TensorRate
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

/-- One copy suffices to retain an extra supply factor, including when all
its entries cancel. -/
private lemma Covers.double [Fintype P] (Y : T) : Covers Y (Y+Y) 0 := by
  classical
  obtain ⟨a,le₁,le₂⟩ := exists_square Y
  by_cases h : a.entries = 0
  · apply ImagesInHull.mono_left (p := (a.toClass,0)) _ le₁
    intro W A _ g τ S hs
    have ez : S = 0 := by
      obtain ⟨E,_,rfl⟩ := hs
      rw [h]
      exact map_zero (fibreSum E)
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,
      fun j => j.elim,fun j => j.elim,?_⟩
    intro φ c _
    apply forall_abv_lt_exp_iff.mpr
    simp [ez]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hs : (scalar (a.entries i) : T) ≤ a.toClass := by
    refine (IsSimulatedBy.of_injective (κ := ⊤)
      (κ' := legs (fun _ : P => Fin (a.n+1))) (μ := fun _ : Unit => a.entries i)
      (ν := a.entries) (h := fun _ => i) (fun _ _ _ => rfl)
      (fun _ _ => rfl) ?_ (by simp)).classOf_le
    intro j _ hj
    refine ⟨(),funext fun p => ?_⟩
    obtain ⟨_,⟨_,_,rfl⟩,eq⟩ := hj p
    exact Eq.symm eq
  have hval : a.entries i ≠ 0 := hi
  simpa using (Covers.unit hval (hs.trans le₂)).add Y

private lemma Covers.repeat_replace {X Y : T} {d : ℝ} (h : Covers (X+Y) (Y+Y) d)
    (i j : ℕ) (hj : 0 < j) :
    Covers (i • X + j • Y) ((i+j) • Y) (i*d) := by
  induction i generalizing j with
  | zero =>
    simpa using Covers.of_le (show j • Y ≤ j • Y from le_rfl)
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have step : Covers ((i+1) • X + (j+1) • Y) (i • X + (j+2) • Y) d := by
      convert h.add (i • X + j • Y) using 1 <;> simp only [succ_nsmul] <;> ac_rfl
    rw [show i.succ+j.succ = i+(j+2) by omega, Nat.cast_succ, add_mul,one_mul,
      add_comm ((i:ℝ)*d)]
    exact step.trans (ih _ (by omega))

private lemma Covers.cheap {X Y : T} {d v : ℝ}
    (h : Covers (X+Y) (Y+Y) d) (hd : 0 ≤ d)
    {n : ℕ} (hv : v < n) {q : T × ℝ} (hq : q ∈ n • ({(X,1),(Y,0)} : Set (T × ℝ)))
    (cost : q.2 ≤ v) : Covers q.1 (n • Y) (v*d) := by
  rw [← Set.singleton_union] at hq
  obtain ⟨i,j,ij,m⟩ := Set.exists_mem_add_of_mem_nsmul_union hq
  rw [Set.nsmul_singleton,Set.nsmul_singleton,Set.singleton_add_singleton,
    Set.mem_singleton_iff] at m
  subst q
  simp only [Prod.snd_add,Prod.smul_snd,nsmul_eq_mul,mul_one,mul_zero,add_zero] at cost
  have lt : i < n := by exact_mod_cast cost.trans_lt hv
  have h' := h.repeat_replace i j (by omega)
  rw [ij] at h'
  exact ImagesInHull.mono h' le_rfl (mul_le_mul_of_nonneg_right cost hd) Set.Subset.rfl

private lemma Covers.replacement {X Y : T} {d v : ℝ}
    (h : Covers (X+Y) (Y+Y) d) (hd : 0 ≤ d)
    {n : ℕ} (hv : v < n) {q : T × ℝ} (hq : q ∈ n • ({(X,1),(Y,0)} : Set (T × ℝ)))
    [Fintype A] {g : P → W} {τ : Partitions W A} {S : A → Z}
    (hs : S ∈ (TensorClass.push g q.1).images τ) :
    ∃ (J : Type) (_ : Fintype J) (R : J → A → Z),
      (Fintype.card J : ℝ) ≤ exp (v*d) ∧
      (∀ j, R j ∈ (TensorClass.push g (n • Y)).images τ) ∧
      ∀ φ : A → Z, (∀ j, φ ⬝ᵥ R j = 0) → q.2 ≤ v → φ ⬝ᵥ S = 0 := by
  by_cases cost : q.2 ≤ v
  · obtain ⟨J,inst,R,len,mem,test⟩ := (h.cheap hd hv hq cost).rows hs
    exact ⟨J,inst,R,len,mem,fun φ hv _ => test φ hv⟩
  · exact ⟨Empty,inferInstance,Empty.elim,by simp; positivity,fun j => j.elim,
      fun _ _ h' => (cost h').elim⟩

/-- The price-one alternative contributes at most a small fraction of
factors. Dropping each such factor has a uniformly bounded exact cost. -/
private lemma eventually_of_seed [Fintype P] {X Y : T}
    (h : (X,0) ≼ {(X,1),(Y,0)}) : Forward.EventuallyDetect X Y := by
  obtain ⟨d,hd,hX⟩ := ((eventually_ge_atTop 0).and
    (ImagesInHull.eventually_singleton_zero (X,0))).exists
  have h0 : Covers X 0 d := hX
  have rep : Covers (X+Y) (Y+Y) d := by
    have drop : Covers (X+Y) Y d := by simpa using h0.add Y
    simpa using drop.trans (Covers.double Y)
  intro ε he r hr
  let δ := min (1/2 : ℝ) (ε / (2*(1+d)))
  have hδ : 0 < δ := by unfold δ; positivity
  have half : δ ≤ 1/2 := min_le_left _ _
  have rate : δ * (2*(1+d)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨D,hD⟩ := detects_of_rel h δ hδ r hr
  have large : ∀ᶠ n : ℕ in atTop, D < δ * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually (eventually_gt_atTop _)
  filter_upwards [large] with n hn
  let v := δ*n + D
  have lt : v < (n:ℝ) := by
    unfold v
    nlinarith [mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α := ℝ) n)]
  have budget : v + v*d ≤ ε*n := by
    calc
      _ = v * (1+d) := by ring
      _ ≤ (2*δ*n) * (1+d) :=
        mul_le_mul_of_nonneg_right (by unfold v; linarith) (by positivity)
      _ = δ * (2*(1+d)) * n := by ring
      _ ≤ ε*n := mul_le_mul_of_nonneg_right rate (by positivity)
  intro W g A _ τ S hS
  obtain ⟨J,inst,q,R,len,mem,img,test⟩ := hD n g τ S hS
  choose L instL U counts good hU using fun j => rep.replacement hd lt (mem j) (img j)
  refine ⟨Σ j, L j,inferInstance,fun a => U a.1 a.2,
    (card_sigma_le_exp len counts).trans (exp_le_exp.mpr budget),fun a => good a.1 a.2,?_⟩
  intro φ hm van
  apply test φ hm
  intro j hj
  apply hU j φ (fun l => van ⟨j,l⟩)
  simpa [v] using hj

private lemma seed_of_eventually {X Y : T} (h : Forward.EventuallyDetect X Y) :
    (X,0) ≼ {(X,1),(Y,0)} := by
  let B : Set (T × ℝ) := {(X,1),(Y,0)}
  suffices det : Detect (X,0) B by
    simpa [B] using rel_with_fallback (by simp [B]) det 1
  intro ε he r hr
  obtain ⟨N,H⟩ := eventually_atTop.mp (h ε he r hr)
  refine ⟨N,?_⟩
  intro n W A _ g τ S hS
  by_cases hn : N ≤ n
  · obtain ⟨J,inst,R,len,mem,test⟩ := H n hn g τ S hS
    refine ⟨J,inst,fun _ => n • (Y,0),R,len.trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))),?_,mem,?_⟩
    · exact fun _ => Set.nsmul_subset_nsmul_left
        (show {(Y,0)} ⊆ B by simp [B]) (by simp)
    · intro φ hm hv
      apply test φ hm
      intro j
      apply hv j
      simp only [Prod.smul_snd,nsmul_eq_mul,mul_zero,zero_add]
      positivity
  · refine ⟨Unit,inferInstance,fun _ => n • (X,1),fun _ => S,?_,?_,fun _ => hS,?_⟩
    · simpa using one_le_exp_iff.mpr (show 0 ≤ ε*n+N by positivity)
    · exact fun _ => Set.nsmul_subset_nsmul_left
        (show {(X,1)} ⊆ B by simp [B]) (by simp)
    · intro φ _ hv
      apply hv ()
      simp only [Prod.smul_snd,nsmul_eq_mul,mul_one,mul_zero,zero_add]
      exact (Nat.cast_le.mpr (Nat.le_of_not_ge hn)).trans
        (le_add_of_nonneg_left (by positivity))

/-- With only the price-zero supply, the native relation requires the
same list of rows to work for every integral form, with no mass cutoff. -/
theorem seed_singleton_iff (X Y : T) :
    (X,0) ≼ {(Y,0)} ↔
      ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
      ∀ S ∈ (TensorClass.push g (n • X)).images τ,
        ∃ (J : Type) (_ : Fintype J) (R : J → A → Z),
        (Fintype.card J : ℝ) ≤ exp (ε * n + D) ∧
        (∀ j, R j ∈ (TensorClass.push g (n • Y)).images τ) ∧
        ∀ φ : A → Z, (∀ j, φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0 := by
  constructor
  · intro h ε he
    obtain ⟨D,H⟩ := h.exists_forall_imagesInHull he
    refine ⟨max 0 D,le_max_left _ _,?_⟩
    intro n W A _ g τ S hs
    have hn : n • (X,(0:ℝ)) ∈ n • ({(X,0)} : Set (T × ℝ)) := by simp
    obtain ⟨J,inst,q,R,len,mem,img,test⟩ := H n _ hn g τ S hs
    simp only [Set.nsmul_singleton,Set.mem_singleton_iff] at mem
    refine ⟨J,inst,R,len.trans (exp_le_exp.mpr (by gcongr; exact le_max_right _ _)),?_,?_⟩
    · intro j
      simpa only [mem j,Prod.smul_fst] using img j
    · intro φ hv
      obtain ⟨k,hk⟩ : ∃ k : ℕ, mass φ ≤ exp k :=
        (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
      exact forall_abv_lt_exp_iff.mp (test φ ⟨k,by positivity⟩ hk) fun j _ => hv j
  · intro h
    refine ⟨_,Set.Subset.rfl,Set.finite_singleton _,?_⟩
    intro ε he
    obtain ⟨D,hD,H⟩ := h ε he
    refine ⟨D,?_⟩
    intro n p hp
    rw [Set.nsmul_singleton,Set.mem_singleton_iff] at hp
    subst p
    intro W A _ g τ S hs
    obtain ⟨J,inst,R,len,img,test⟩ := H n g τ S hs
    refine ⟨J,inst,fun _ => n • (Y,0),R,len,fun _ => by simp,img,?_⟩
    intro φ c _
    apply forall_abv_lt_exp_iff.mpr
    intro hv
    apply test φ
    intro j
    apply hv j
    simp only [Prod.smul_snd,nsmul_eq_mul,mul_zero,zero_add]
    positivity


variable [Fintype P]

/-- A fixed positive price on the fallback permits all large-mass tests.
Here we use price one, independent of the tensors and of the requested rates. -/
theorem seed_iff (X Y : T) :
    (X,0) ≼ {(X,1),(Y,0)} ↔ Forward.EventuallyDetect X Y :=
  ⟨eventually_of_seed,seed_of_eventually⟩

variable [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

/-- The singleton modular order in the source agrees with the native
weighted restriction using the supply at zero and the target at one. -/
theorem seed_order (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z) :
    BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) ↔
      (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} :=
  (tests_order X Y).trans (seed_iff _ _).symm

theorem order_of_seed_singleton {X : (∀ p, I p) → Z} {Y : (∀ p, J p) → Z}
    (h : (tensor X,0) ≼ {(tensor Y,0)}) :
    BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) :=
  (seed_order X Y).mpr (h.mono (Set.subset_insert _ _))

end
end Tensor.Actual
