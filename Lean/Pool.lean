import GoodModulus

/-! One family of integral points for a whole interval of moduli.
A decoder selects any list of those points and forms any real linear
combination, then applies a single real product of site maps. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C D : Type} {q r m k N : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def ReadAt (t : Entry I → ℤ) [Fintype C] (A : C → Words I q → ℤ)
    (V : D → Words I q → ℤ) (R : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (j : G → D) (b : G → ℝ) (H : Maps (Block I q) (Block I q)),
    (∀ i, SmallMod A (V (j i)) R) ∧
    power t q = pull H (fun x => ∑ i, b i * (V (j i) ((pack I q).symm x) : ℝ))

def Pool (t : Entry I → ℤ) (u : Entry J → ℤ) (q r N : ℕ) (cost : ℕ → Prop) : Prop :=
  ∃ (C D : Type) (_ : Fintype C) (_ : Fintype D)
    (M : C → SiteMatrices I J q) (V : D → Words I q → ℤ),
    Fintype.card C ≤ r ∧ cost (Fintype.card D) ∧
    (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
    (∀ j x, |V j x| ≤ ∑ i, |contract u (M i) x|) ∧
    ∀ R : ℕ, 0 < R → R ≤ N → ReadAt t (fun i => contract u (M i)) V R

def Pools (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, Pool t u q (2^(q/r)) (2^(L*q)) (fun _ => True)

def BoundedPools (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ s : ℕ, ∀ L : ℕ, ∀ᶠ q : ℕ in atTop,
    Pool t u q (2^(q/r)) (2^(L*q)) (fun n => n ≤ 2^(s*q))

theorem column_mod {X : Type} [Fintype C] (A : C → X → ℤ) (i : C) (R : ℤ) :
    SmallMod A (A i) R := by
  refine ⟨fun x => single_le_sum (f := fun w => |A w x|) (fun _ _ => abs_nonneg _)
    (mem_univ i),fun w => if i = w then 1 else 0,?_⟩
  intro x
  simp [ite_mul]

set_option maxHeartbeats 700000 in
theorem pool_two [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (h : ∀ R : ℤ, 0 < R → R ≤ N → TwoMod (fun i => contract u (M i)) (tpow t q) m R) :
    Pool t u q r N (fun _ => True) := by
  let A := fun i => contract u (M i)
  let E := Fin N
  have all (i : E) : TwoMod A (tpow t q) m (i.val+1) :=
    h (i.val+1) (by omega) (by omega)
  unfold TwoMod at all
  choose v z b hv hz eq using all
  let V : C ⊕ (E × Bool) → Words I q → ℤ :=
    Sum.elim A (fun e => if e.2 then v e.1 else z e.1)
  refine ⟨C,C ⊕ (E × Bool),inferInstance,inferInstance,M,V,hc,trivial,bit,?_,?_⟩
  · intro j x
    rcases j with w | ⟨i,_ | _⟩
    · exact (column_mod A w 1).1 x
    · exact (hz i).1 x
    · exact (hv i).1 x
  · intro R pR le
    let i : E := ⟨R-1,by omega⟩
    have ir : (R:ℤ) = i.val + 1 := by unfold i; simp; omega
    let pick : Option (Option C) → C ⊕ (E × Bool) :=
      fun t => t.elim (.inr (i,true)) (fun j => j.elim (.inr (i,false)) .inl)
    let a : Option (Option C) → ℝ := fun j =>
      j.elim 1 (fun g => g.elim (2^m) (fun w => b i w))
    refine ⟨Option (Option C),inferInstance,pick,fun j => (R:ℝ)⁻¹*a j,idMap _,?_,?_⟩
    · intro j
      rw [ir]
      rcases j with _ | (_ | w)
      · exact hv i
      · exact hz i
      · exact column_mod A w _
    · funext x
      rw [pull_id]
      simp only [mul_assoc,← mul_sum]
      have rp : (R:ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ rp
      rw [mul_inv_cancel_left₀ rp]
      have e := eq i ((pack I q).symm x)
      rw [← ir] at e
      have ee := congrArg (fun a : ℤ => (a:ℝ)) e
      push_cast at ee
      simp only [power,Fintype.sum_option,V,a,pick,Option.elim_some,Option.elim_none,
        Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,one_mul]
      simp only [Int.cast_prod,tpow_apply] at ee ⊢
      rw [ee]
      ring

theorem pools_of_uniform (h : UniformMod t u) : Pools t u := by
  intro r L hr
  filter_upwards [h r L hr] with q hq
  obtain ⟨W,fW,M,m,hc,bit,all⟩ := hq
  apply pool_two M hc bit (m := m)
  simpa using all

end
end Eto.Lift
