import FibreSum

/-! At each prime a list of small integral representatives is decoded over the integers. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def bits [∀ i,Fintype (I i)] (t : Entry I → ℤ) (u : Entry J → ℤ) :=
  1 + rate u + rate t

def column {A : Type} [CommRing A] (u : Entry J → ℤ) (M : Site I J q A)
    (x : Words I q) : A :=
    ∑ y : Words J q, (∏ i, (u (y i):A)) *
      ∏ i, M i (fun j => x j i) (fun j => y j i)

def Reads [∀ i,Fintype (I i)] (t : Entry I → ℤ) (u : Entry J → ℤ) (q r p d : ℕ) : Prop :=
  ∃ (C D : Type) (_ : Fintype C) (_ : Fintype D)
    (M : C → Site I J q (ZMod p)) (V : D → Words I q → ℤ)
    (b : D → ℤ) (a : D → C → ZMod p),
    Fintype.card C ≤ r ∧
    (∀ j x, |V j x| ≤ (2:ℤ)^(bits t u*q)) ∧
    (∀ j x, (V j x:ZMod p) = ∑ i, a j i * column u (M i) x) ∧
    (∀ x, (d:ℤ) * tpow t q x = ∑ j, b j * V j x)

variable [∀ i,Fintype (I i)] {p z : ℕ}

theorem lift_reader (hz : 0 < z) (h : Reads t u q r p z) :
    Via t u q r (Residue (bits t u*q) p) := by
  obtain ⟨C,D,fC,fD,M,V,b,a,cnt,cap,rel,dec⟩ := h
  let A : C → SiteMatrices I J q := fun w i x y => (M w i x y).cast
  let v : D → C → ℤ := fun j w => (a j w).cast
  have lift (j) (x : Words I q) : (p:ℤ) ∣ V j x - ∑ w, v j w * contract u (A w) x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    simpa only [Int.cast_sum,Int.cast_mul,contract,Int.cast_prod,A,v,ZMod.intCast_zmod_cast,column]
      using rel j x
  refine ⟨Block I q,inferInstance,C,D,fC,fD,fun i => fromInt (A i),
    fun j x => V j ((pack I q).symm x),fun j i => v j i,
    fun j => (z:ℝ)⁻¹ * b j,idMap _,cnt,?_,?_⟩
  · intro j x
    simp only [fromInt_apply]
    exact inner_residue (v := V j) (A := fun i => contract u (A i)) (d := v j) (cap j _) (lift j _)
  · funext x
    rw [pull_id]
    have e := congrArg (fun z : ℤ => (z:ℝ)) (dec ((pack I q).symm x))
    push_cast at e
    simp only [power,mul_assoc,← mul_sum]
    rw [← e,← mul_assoc,inv_mul_cancel₀ (by positivity : (z:ℝ) ≠ 0),one_mul]

theorem direct_reader (h : Over t u q r (ZMod p)) (z : ℕ) : Reads t u q r p z := by
  obtain ⟨C,fC,M,b,cnt,rel⟩ := h
  refine ⟨C,Unit,fC,inferInstance,M,fun _ => tpow t q,fun _ => z,fun _ => b,
    cnt,fun _ x => ?_,fun _ x => rel x,fun x => by simp⟩
  have cap (x) : |t x| ≤ 2^bits t u := by
    apply le_trans _ (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide)
      (show rate t ≤ bits t u by unfold bits; omega))
    apply le_trans _ (mass_rate t)
    exact single_le_sum (fun i _ => abs_nonneg (t i)) (mem_univ x)
  exact height_target cap q (pack I q x)

theorem unscaled_iff : Reads t u q r p 1 ↔ Over t u q r (ZMod p) := by
  constructor
  · rintro ⟨C,D,fC,fD,M,V,b,a,cnt,cap,rel,dec⟩
    refine ⟨C,fC,M,fun i => ∑ j, (b j:ZMod p)*a j i,cnt,?_⟩
    intro x
    have eq := congrArg (fun v : ℤ => (v:ZMod p)) (dec x)
    simp only [Nat.cast_one,one_mul,Int.cast_sum,Int.cast_mul,rel,mul_sum,← mul_assoc] at eq
    rw [eq,sum_comm]
    simp [sum_mul,column]
  exact fun h => direct_reader h _

theorem read_two [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^(q/r))
    (bit : ∀ w i x y, M w i x y = 0 ∨ M w i x y = 1)
    (eq : TwoMod (fun i => contract u (M i)) (tpow t q) m p) :
    Reads t u q (2^(q/r)) p p := by
  let A := fun i => contract u (M i)
  obtain ⟨v,z,b,hv,hz,dec⟩ := eq
  let V : Option (Option C) → Words I q → ℤ := fun j => j.elim v (fun i => i.elim z A)
  have val (j) : SmallMod A (V j) p := by
    rcases j with _ | (_ | i)
    · exact hv
    · exact hz
    · exact column_mod A _ _
  choose a ha using fun j => (val j).2
  refine ⟨C,Option (Option C),inferInstance,inferInstance,
    fun i l x y => (M i l x y:ZMod p),V,fun j => j.elim 1 (fun i => i.elim (2^m) b),
    fun j i => a j i,hc,?_,?_,?_⟩
  · intro j x
    apply (val j).1 x |>.trans
    exact (mass_pool M u hc bit x).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · intro j x
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (ha j x)
    rw [Int.cast_sub,sub_eq_zero] at h
    simpa only [A,column,contract,Int.cast_sum,Int.cast_mul,Int.cast_prod] using h
  · intro x
    simp only [Fintype.sum_option,V,Option.elim_none,Option.elim_some,one_mul]
    exact (dec x).trans (add_assoc _ _ _)

def Windows (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, p.Prime → p ≤ 2^(L*q) → Reads t u q (2^(q/r)) p p

def Unlimited (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop,
    ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ Reads t u q (2^(q/r)) p p

theorem window_of_uniform_mod (h : UniformMod t u) : Windows t u := by
  intro r L hr
  filter_upwards [h r L hr] with q hq
  obtain ⟨C,fC,M,m,hc,bit,all⟩ := hq
  intro p prime le
  exact read_two M hc bit (all p (by exact_mod_cast prime.pos) (by exact_mod_cast le))

theorem reader_mod (prime : p.Prime) (h : Reads t u q (2^(q/r)) p p)
    (sz : 2^l ≤ p) :
    Shared t u q (2^(q/r)) (bits t u*q) l := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,hc,rel,dec⟩ := lift_reader prime.pos h
  refine ⟨K,fK,D,fD,V,a,N,Unit,inferInstance,fun _ => p,fun j x => (rel j x).1,
    dec,fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,?_,
    fun _ => ⟨C,fC,M,f,hc,?_⟩⟩
  · simp only [prod_const,card_univ,Fintype.card_unit,pow_one]
    exact_mod_cast sz
  · intro j x
    obtain ⟨z,hz⟩ := (rel j x).2
    refine ⟨z,?_⟩
    simpa using hz

end
end Eto.Fibres
