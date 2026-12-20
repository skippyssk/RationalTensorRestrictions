import BlockDefinition

/-!
# Embedding the aligned integer witnesses in the number-field test

The catalogue is the disjoint union of the regular list and the bounded
family of remainder lists. When the remainder has size zero its block
index type is empty, hence no position or matrix is assigned to it.
-/

open Filter
namespace Eto
noncomputable section
namespace Lift

variable {P : Type} {I J : P → Type} {q m n N : ℕ}
variable {A : Type} [Fintype A] {D : Fin m → Type} [∀ r, Fintype (D r)]
variable {K : Type} [Field K]

private def matrix (K : Type) [Field K] (M : SiteMatrices I J q) : KMatrix K I J q :=
  fun p x y => M p x y

private def cat (K : Type) [Field K] (M : A → SiteMatrices I J q)
    (T : ∀ r, D r → SiteMatrices I J r.val) : Catalogue K I J where
  E := A ⊕ (Σ r, D r)
  bound := q+m
  size := Sum.elim (fun _ => q) (fun d => d.1.val)
  bounded := by
    rintro (a|⟨r,d⟩)
    · exact Nat.le_add_right _ _
    · exact r.isLt.le.trans (Nat.le_add_left _ _)
  op := by
    rintro (a|⟨r,d⟩)
    · exact matrix K (M a)
    · exact matrix K (T r d)
  integral := by
    rintro (a|⟨r,d⟩) p x y <;> exact isIntegral_intCast _

private abbrev Tail (r : ℕ) := {_u : Unit // 0 < r}

private def mark (r : ℕ) : Fin r ≃ Tail r × Fin r where
  toFun a := (⟨(),Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩,a)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim ..) rfl

private def select (r : Fin m) (a : Fin N → A) (d : D r) :
    Fin N ⊕ Tail r.val → A ⊕ (Σ r, D r) :=
  Sum.elim (fun i => .inl (a i)) (fun _ => .inr ⟨r,d⟩)

variable (M : A → SiteMatrices I J q) (T : ∀ r, D r → SiteMatrices I J r.val)

/-- Insert the regular blocks and, only for a nonempty tail, one last block. -/
private def insertion (K : Type) [Field K] (r : Fin m) (a : Fin N → A) (d : D r) :
    ((Fin N × Fin q) ⊕ Fin r.val) ≃
      Σ j, Fin ((cat K M T).size (select r a d j)) :=
  (Equiv.sumCongr (Equiv.sigmaEquivProd _ _).symm
    ((mark r.val).trans (Equiv.sigmaEquivProd _ _).symm)).trans
      (Equiv.sumSigmaDistrib (fun j => Fin ((cat K M T).size (select r a d j)))).symm

private def tiling (K : Type) [Field K] (hq : 0 < q) (r : Fin m)
    (e : Split n N q r.val) (a : Fin N → A) (d : D r) :
    Tiling (cat K M T) n where
  B := Fin N ⊕ Tail r.val
  pick := select r a d
  pos := by
    rintro (i|i)
    · exact hq
    · exact i.property
  split := e.trans (insertion M T K r a d)

private def label {r : ℕ} : Fin N ⊕ Tail r → Option (Fin N) :=
  Sum.elim some (fun _ => none)

private theorem injective_label (r N : ℕ) : Function.Injective (label (r := r) (N := N)) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Option.some.inj e)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subsingleton.elim ..)

private theorem respects (hq : 0 < q) (r : Fin m) (e : Split n N q r.val)
    (a : Fin N → A) (d : D r) {σ : Fin n → Fin n}
    (h : ∀ i j, σ i = σ j → EtoB2.block (e i) = EtoB2.block (e j)) :
    (tiling M T K hq r e a d).Respects σ := by
  have key (x : ((Fin N × Fin q) ⊕ Fin r.val)) :
      label (insertion M T K r a d x).1 = EtoB2.block x := by
    rcases x with ⟨_,_⟩ | _ <;> rfl
  intro i j eq
  exact injective_label _ _ ((key _).trans ((h i j eq).trans (key _).symm))

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

private theorem eval_matrix (u : (∀ p,J p) → ℤ) (W : SiteMatrices I J q)
    (x : Words I q) :
    evalK u (matrix K W) x = (contract u W x : K) := by
  simp only [evalK,matrix,contract,Int.cast_sum,Int.cast_mul,Int.cast_prod]

private theorem eval_tiling (hq : 0 < q) (r : Fin m) (e : Split n N q r.val)
    (a : Fin N → A) (d : D r) (u : (∀ p,J p) → ℤ) (x : Words I n) :
    (tiling M T K hq r e a d).eval u x = (term u e (M ∘ a) (T r d) x : K) := by
  let s := tiling M T K hq r e a d
  let f (j : Fin N ⊕ Tail r.val) := evalK u ((cat K M T).op (s.pick j)) (s.read x j)
  change (∏ i, f i) = _
  rw [Fintype.prod_sum_type,term,Int.cast_mul,Int.cast_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => eval_matrix u (M (a i)) (front e x i)
  · by_cases hr : r.val = 0
    · let _ : IsEmpty (Tail r.val) := ⟨fun j => (Nat.ne_of_gt j.property hr).elim⟩
      rw [Fintype.prod_empty,ite_eq_left hr,Int.cast_one]
    · let j : Tail r.val := ⟨(),Nat.pos_of_ne_zero hr⟩
      rw [ite_eq_right hr,Finset.prod_eq_single j]
      · exact eval_matrix u (T r d) (back e x)
      · exact fun i _ ne => (ne (Subsingleton.elim ..)).elim
      · exact fun h => (h (Finset.mem_univ j)).elim

end Lift

open Lift
variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p,Fintype (J p)] {K : Type} [Field K] [NumberField K]

/-- An aligned witness over the integers is an instance of the test in
which summands may choose independent partitions over a number field. -/
theorem Concrete.adl {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Concrete K t u) : ADL K t u := by
  intro c ε b hc he hb
  obtain ⟨q,H,hq,A,fi,D,fd,M,T,ev⟩ := h c ε b hc he hb
  refine ⟨H,cat K M T,?_⟩
  filter_upwards [ev] with n hn σ small
  obtain ⟨N,r,e,_,hσ,W,fin,a,v,d,k,count,hd,_,bd,err⟩ := hn σ small
  refine ⟨W,fin,fun i => tiling M T K hq r e (a i) (v i), fun _ => d,
    fun i => k i,count, fun i => respects M T hq r e (a i) (v i) hσ,
    fun _ => hd,fun i => isIntegral_intCast _,bd,?_⟩
  intro x
  obtain ⟨z,l,eq,tiny⟩ := err x
  refine ⟨z,l,isIntegral_intCast _,?_,tiny⟩
  simp only [eval_tiling]
  exact eq

end
end Eto

#print axioms Eto.Concrete.adl
