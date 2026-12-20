import Detection
import Flag

/-!
# Signed contractions on overlapping groups

The joint sign test is valid even if the group projections overlap. On a
fiber of a chosen group, its row must annihilate the summand multiplied
by the remaining rows restricted to that same fiber. Those multipliers
can be handled by a finite family of integer profiles.
-/

namespace Eto.Overlap
open OAI.NumberTheory.RankCircuits.Modular
open scoped Classical
noncomputable section

variable {X G W K : Type} [Fintype X] [Fintype G] [DecidableEq G] [Fintype W]
    [CommRing K]

/-- Only the outside label is held fixed. The multiplier need not be
constant along a fiber. -/
def Slices {D E : Type} (f : X → D) (π : X → E) (v : D → ℤ)
    (m : X → ℤ) (u : X → K) : Prop :=
  ∀ y, ∑ x with π x = y, (v (f x) : K) * (m x : K) * u x = 0

section Joint

variable {D C E : G → Type}
    (f : ∀ g, X → D g) (π : ∀ g, X → E g)
    (b : ∀ g, C g → D g → ℤ) (e : ∀ g, C g)

def joint (x : X) : ℤ := ∏ g, b g (e g) (f g x)

def others (g : G) (x : X) : ℤ :=
  ∏ h ∈ Finset.univ.erase g, b h (e h) (f h x)

omit [Fintype X] [DecidableEq G] in
theorem joint_sign (hb : ∀ g i d, |b g i d| ≤ 1) (x : X) :
    |joint f b e x| ≤ 1 := by
  rw [joint, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun g _ => hb g _ _)).trans (by simp)

omit [Fintype X] in
theorem others_sign (hb : ∀ g i d, |b g i d| ≤ 1) (g : G) (x : X) :
    |others f b e g x| ≤ 1 := by
  rw [others, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun h _ => hb h _ _)).trans (by simp)

omit [Fintype X] in
theorem split (g : G) (x : X) :
    joint f b e x = b g (e g) (f g x) * others f b e g x :=
  (Finset.mul_prod_erase _ (fun h => b h (e h) (f h x)) (Finset.mem_univ g)).symm

variable [∀ g, Fintype (E g)]

/-- A different witnessing group may be used for each summand. -/
theorem kill (F : W → X → K)
    (hit : ∀ w, ∃ g, Slices (f g) (π g) (b g (e g)) (others f b e g) (F w)) :
    ∑ x, (joint f b e x : K) * (∑ w, F w x) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨g,hg⟩ := hit w
  rw [← Finset.sum_fiberwise Finset.univ (π g)]
  simp only [split f b e g, Int.cast_mul]
  exact Finset.sum_eq_zero fun y _ => hg y

/-- Exact detection on an integer target from a rational approximation. -/
theorem detect {a k q : ℕ} (t : X → ℤ) (F : W → X → ℚ)
    (size : Fintype.card X ≤ 2^a) (bound : ∀ x, |t x| ≤ (2:ℤ)^k)
    (bits : a+k < q) (err : ∀ x, Error q ((t x : ℚ) - ∑ w, F w x))
    (hb : ∀ g i d, |b g i d| ≤ 1)
    (hit : ∀ w, ∃ g, Slices (f g) (π g) (b g (e g)) (others f b e g) (F w)) :
    ∑ x, joint f b e x * t x = 0 :=
  signed_detection t _ size bound bits err _ (joint_sign f b e hb) (kill f π b e F hit)

/-- The decomposition of the rational approximant may use complex scalars. -/
theorem detect_complex {a k q : ℕ} (t : X → ℤ) (u : X → ℚ) (F : W → X → ℂ)
    (size : Fintype.card X ≤ 2^a) (bound : ∀ x, |t x| ≤ (2:ℤ)^k)
    (bits : a+k < q) (err : ∀ x, Error q ((t x : ℚ) - u x))
    (rep : ∀ x, (u x : ℂ) = ∑ w, F w x) (hb : ∀ g i d, |b g i d| ≤ 1)
    (hit : ∀ w, ∃ g, Slices (f g) (π g) (b g (e g)) (others f b e g) (F w)) :
    ∑ x, joint f b e x * t x = 0 := by
  refine signed_detection t u size bound bits err _ (joint_sign f b e hb) ?_
  apply Rat.cast_injective (α := ℂ)
  push_cast
  simp only [rep]
  exact kill f π b e F hit

end Joint

section Columns

variable {D E R A : Type} [Fintype D] [Fintype E] [Fintype R] [Fintype A]

/-- Splitting the coordinates at the witness group identifies each
outside fiber with the group's local alphabet. -/
theorem slices_of_split {f : X → D} {π : X → E} {v : D → ℤ} {m : X → ℤ} {u : X → K}
    (s : D × E ≃ X) (hf : ∀ d y, f (s (d,y)) = d) (hp : ∀ d y, π (s (d,y)) = y)
    (h : ∀ y, ∑ d, (v d : K) * (m (s (d,y)) : K) * u (s (d,y)) = 0) :
    Slices f π v m u := by
  intro y
  rw [Finset.sum_filter, ← Equiv.sum_comp s, Fintype.sum_prod_type]
  simpa only [hf,hp,Fintype.sum_ite_eq'] using (show
    ∑ d, (v d : K) * (m (s (d,y)) : K) * u (s (d,y)) = 0 from h y)

/-- One local constraint per input column and multiplier profile. -/
def masked (M : R → D → ℤ) (q : A → D → ℤ) (p : R × A) (d : D) : ℤ :=
  M p.1 d * q p.2 d

omit [Fintype D] [Fintype R] [Fintype A] in
theorem masked_bound (M : R → D → ℤ) (q : A → D → ℤ)
    {B : ℕ} (hm : ∀ r d, |M r d| ≤ (B : ℤ)) (hq : ∀ a d, |q a d| ≤ 1)
    (p : R × A) (d : D) : |masked M q p d| ≤ (B : ℤ) := by
  rw [masked,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hq _ _)).trans (hm _ _)

/-- The two finite lists can have arbitrary complex coefficients in the
application. The joint kernel test still uses bounded integers. -/
theorem masked_columns {f : X → D} {π : X → E} {v : D → ℤ} {m : X → ℤ} {u : X → K}
    (s : D × E ≃ X) (hf : ∀ d y, f (s (d,y)) = d) (hp : ∀ d y, π (s (d,y)) = y)
    (M : R → D → ℤ) (q : A → D → ℤ)
    (α : E → R → K) (β : E → A → K)
    (hu : ∀ d y, u (s (d,y)) = ∑ r, α y r * (M r d : K))
    (hm : ∀ d y, (m (s (d,y)) : K) = ∑ a, β y a * (q a d : K))
    (hk : ∀ p, ∑ d, masked M q p d * v d = 0) :
    Slices f π v m u := by
  refine slices_of_split s hf hp fun y => ?_
  simp only [hu,hm,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have z : ∑ d, (M r d : K) * (q a d : K) * (v d : K) = 0 := by
    have h := congrArg (Int.cast (R := K)) (hk (r,a))
    simpa only [masked,Int.cast_mul,Int.cast_sum,Int.cast_zero] using h
  calc
    _ = (α y r * β y a) * ∑ d, (M r d : K) * (q a d : K) * (v d : K) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [z,mul_zero]

/-- Only distinct restrictions of the other rows to the chosen fiber
are needed. Equal restrictions share one constraint for each column. -/
def profiles (s : D × E ≃ X) (m : X → ℤ) : Finset (D → ℤ) :=
  Finset.univ.image fun y d => m (s (d,y))

omit [Fintype X] in
theorem profiles_card (s : D × E ≃ X) (m : X → ℤ) :
    (profiles s m).card ≤ Fintype.card E :=
  Finset.card_image_le.trans (by simp)

omit [Fintype X] in
theorem profiles_sign (s : D × E ≃ X) (m : X → ℤ) (h : ∀ x, |m x| ≤ 1)
    (a : ↥(profiles s m)) (d : D) : |a.val d| ≤ 1 := by
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp a.property
  rw [← e]
  exact h _

theorem profile_columns {f : X → D} {π : X → E} {v : D → ℤ} {m : X → ℤ} {u : X → K}
    (s : D × E ≃ X) (hf : ∀ d y, f (s (d,y)) = d) (hp : ∀ d y, π (s (d,y)) = y)
    (M : R → D → ℤ) (α : E → R → K)
    (hu : ∀ d y, u (s (d,y)) = ∑ r, α y r * (M r d : K))
    (hk : ∀ p, ∑ d, masked M (fun a : ↥(profiles s m) => a.val) p d * v d = 0) :
    Slices f π v m u := by
  let index (y : E) : ↥(profiles s m) :=
    ⟨fun d => m (s (d,y)), Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
  refine masked_columns s hf hp M _ α (fun y a => if a = index y then 1 else 0) hu ?_ hk
  intro d y
  simp [ite_mul,index]

/-- Dimension cost for the entire finite collection of masked tests. -/
theorem masked_count {T t : ℕ} {good : ℕ → (D → ℤ) → Prop}
    {b : D → D → ℤ} {l : D → ℕ} (flag : Cube.adapted T good b l) (ht : t ≤ T)
    (M : R → D → ℤ) (q : A → D → ℤ)
    {B L : ℕ} (hm : ∀ r d, |M r d| ≤ (B : ℤ)) (hq : ∀ a d, |q a d| ≤ 1)
    (hL : 2 * Fintype.card D * B + 1 ≤ 2 ^ L)
    (hk : ∀ v : D → ℤ, (∀ d, |v d| ≤ 1) →
      (∀ p, ∑ d, masked M q p d * v d = 0) → good t v) :
    Fintype.card {i // l i < t} ≤ Fintype.card R * Fintype.card A * L := by
  simpa only [Fintype.card_prod] using
    Cube.flag_count flag ht (masked M q) (masked_bound M q hm hq) hL hk

end Columns

section Boundary

variable {D C : G → Type} {A E R : Type}

/-- Indicator messages, one per possible boundary label. -/
def indicator {U : Type} (tag : U → A) (a : A) (d : U) : ℤ :=
  if tag d = a then 1 else 0

theorem indicator_sign {U : Type} (tag : U → A) (a : A) (d : U) :
    |indicator tag a d| ≤ 1 := by unfold indicator; split <;> simp

/-- It suffices to expose the coordinates shared with other groups.
The hypothesis is independent of the chosen rows, so the same tests
work for every simultaneous label e. -/
theorem boundary_columns (f : ∀ g, X → D g) (b : ∀ g, C g → D g → ℤ)
    (e : ∀ g, C g) (g : G) [Fintype (D g)] [Fintype E] [Fintype A] [Fintype R]
    (π : X → E) (s : D g × E ≃ X)
    (hf : ∀ d y, f g (s (d,y)) = d) (hp : ∀ d y, π (s (d,y)) = y)
    (tag : D g → A)
    (overlap : ∀ h ≠ g, ∀ y d d', tag d = tag d' → f h (s (d,y)) = f h (s (d',y)))
    (M : R → D g → ℤ) (α : E → R → K) (u : X → K)
    (hu : ∀ d y, u (s (d,y)) = ∑ r, α y r * (M r d : K))
    (hk : ∀ p, ∑ d, masked M (indicator tag) p d * b g (e g) d = 0) :
    Slices (f g) π (b g (e g)) (others f b e g) u := by
  have constant (y : E) (d d' : D g) (h : tag d = tag d') :
      others f b e g (s (d,y)) = others f b e g (s (d',y)) :=
    Finset.prod_congr rfl fun i hi =>
      congrArg (b i (e i)) (overlap i (Finset.mem_erase.mp hi).1 y d d' h)
  have aux (y : E) (a : A) : ∃ z : K, ∀ d, tag d = a →
      (others f b e g (s (d,y)) : K) = z := by
    by_cases h : ∃ d, tag d = a
    · obtain ⟨d,rfl⟩ := h
      exact ⟨_,fun d' he => congrArg Int.cast (constant y d' d he)⟩
    · exact ⟨0,fun d hd => (h ⟨d,hd⟩).elim⟩
  choose β hβ using aux
  refine masked_columns s hf hp M (indicator tag) α β hu ?_ hk
  intro d y
  simpa [indicator,apply_ite Int.cast,mul_ite] using hβ y (tag d) d rfl

end Boundary

section Crossing

variable {U A V R : Type} [Fintype U] [Fintype A] [Fintype V]

/-- The exact cost of allowing arbitrary sign rows on the crossing group
A × V when the chosen group is U × A. For each fixed outside value,
one must kill every slice indexed by the shared coordinate A. -/
theorem crossing_iff (v : U × A → ℤ) (u : (U × A) × V → K) :
    (∀ w : A × V → ℤ, (∀ z, |w z| ≤ 1) →
      Slices Prod.fst Prod.snd v (fun x => w (x.1.2,x.2)) u) ↔
    ∀ y a, ∑ i, (v (i,a) : K) * u ((i,a),y) = 0 := by
  constructor
  · intro h y a
    have aux := h (indicator Prod.fst a) (indicator_sign _ _) y
    rw [Finset.sum_filter,Fintype.sum_prod_type] at aux
    simp only [Fintype.sum_ite_eq',Fintype.sum_prod_type,indicator,apply_ite Int.cast,
      Int.cast_one,Int.cast_zero,mul_ite,mul_one,mul_zero,ite_mul,zero_mul] at aux
    exact aux
  · intro h w _
    refine slices_of_split (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro y
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Equiv.refl_apply]
    simp_rw [mul_right_comm _ (w (a,y) : K), ← Finset.sum_mul,h y a,zero_mul]

omit [Fintype U] in
/-- In the worst case every pair of a column and a shared label is
independent. Thus the multiplicative boundary cost in the linear tests
is attained even with columns constant in the shared coordinate. -/
theorem crossing_independent [Fintype R] (M : R → U → ℤ)
    (hi : LinearIndependent ℚ (fun r i => (M r i : ℚ))) :
    LinearIndependent ℚ (fun p : R × A => fun d : U × A =>
      (masked (fun r z => M r z.1) (indicator Prod.snd) p d : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc p
  apply hi (fun r => c (r,p.2)) _ p.1
  ext i
  have h := congrFun hc (i,p.2)
  simp only [Finset.sum_apply,Fintype.sum_prod_type,Pi.smul_apply,smul_eq_mul,
    masked,indicator,apply_ite Int.cast,Int.cast_zero,
    mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq,Pi.zero_apply] at h ⊢
  exact h

end Crossing

end
end Eto.Overlap
