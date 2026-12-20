import RankSlice
import RankKraft
import EntropyTransfer
import RingUpper

/-!
# Singleton ranks do not characterize the dyadic comparison

The binary diagonal is not below the three-site W tensor. In the
standard expansion of W each live label has total code length four.
The signed support theorem pushes this upper bound to a large power
of the diagonal, contradicting the signed diagonal slice bound.
-/

noncomputable section
namespace Eto.RankLimit
open Eto.Incidence Eto.Support Filter

abbrev Bits (_ : Fin 3) := Fin 2

def ghzZ (a : Fin 3 → Fin 2) : ℤ := if ∀ i, a i = a 0 then 1 else 0

def weightZ (a : Fin 3 → Fin 2) : ℤ := if ∑ p, (a p).val = 1 then 1 else 0

def ghz (a : Fin 3 → Fin 2) : ℚ := ghzZ a

def weight (a : Fin 3 → Fin 2) : ℚ := weightZ a

private def Y (a : Fin 3 → Fin 2) : ℂ := weightZ a

private def V (_ : Fin 3) (a b : Fin 2) : ℂ := if a = b then 1 else 0

private theorem expansion (a : Fin 3 → Fin 2) :
    (weightZ a : ℂ) = ∑ b : Fin 3 → Fin 2, Y b * ∏ p, V p (b p) (a p) := by
  simp [Y,V,Fintype.prod_ite_zero,← funext_iff]

private def len (b : Fin 2) := 1 + b.val

private theorem code : ∑ b, Real.exp (-(mesh * len b)) ≤ 1 := by
  simpa [Fin.sum_univ_two,len,one_add_one_eq_two] using mesh_code

private theorem price {n : ℕ} (w : Grid Bits n) (hw : amplitude (A := Bits) Y w ≠ 0) :
    ∑ p, cost len (w p) = 4 * n := by
  have unit (i : Fin n) : ∑ p, (w p i).val = 1 := by
    by_contra h
    apply hw
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (show Y (fun p => w p i) = 0 by simp [Y,weightZ,h])
  simp only [cost]
  rw [Finset.sum_comm]
  simp [len,Finset.sum_add_distrib,unit,mul_comm]

private theorem ghz_test {n : ℕ}
    (b : Fin 3 → (Fin n → Fin 2) → (Fin n → Fin 2) → ℤ) (e : Grid Bits n) :
    tested (I := Bits) ghzZ b e =
      ∑ x, b 0 (e 0) x * b 1 (e 1) x * b 2 (e 2) x := by
  let f (x : Grid Bits n) := (∏ p, b p (e p) (x p)) * entry (I := Bits) ghzZ x
  let diag (x : Fin n → Fin 2) : Grid Bits n := fun _ => x
  have inj : Function.Injective diag := fun _ _ h => congrFun h 0
  have live (x : Grid Bits n) (hx : x ∉ Set.range diag) : f x = 0 := by
    by_contra ne
    refine hx ⟨x 0,?_⟩
    funext p i
    by_contra bad
    apply ne
    have hd : ¬ ∀ q, x q i = x 0 i := fun h => bad (h p).symm
    unfold f entry
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show ghzZ (fun q => x q i) = 0 by simp [ghzZ,hd]),mul_zero]
  symm
  apply Fintype.sum_of_injective diag inj _ f live
  intro x
  simp [f,entry,diag,ghzZ,Fin.prod_univ_three,mul_assoc]

private theorem not_transfer {n : ℕ}
    (bd : ∀ (D : Type) [Fintype D] (l : D → ℕ),
      (∑ i, if l i < 2*n+1 then Real.exp (-(mesh * l i)) else 0) ≤ Real.exp (rate*n) →
        3 * (Finset.univ.filter (fun i => 3*l i ≤ 4*n)).card < 2^n) :
    ¬ Transfer (I := Bits) (A := Bits) ghzZ Y mesh rate n (2*n+1) (fun _ => cost len) := by
  rintro ⟨b,l,ab,li,size,live⟩
  let D := Fin n → Fin 2
  let High (p : Fin 3) := {x : D // ¬ 3*l p x ≤ 4*n}
  have high (p : Fin 3) : 2 * Fintype.card D < 3 * Fintype.card (High p) := by
    have small := bd D (l p) (size p)
    have card : Fintype.card D = 2^n := by simp [D]
    unfold High
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    omega
  let A (p : Fin 3) (i : High p) (x : D) := b p i.val x
  have lin (p : Fin 3) : LinearIndependent ℚ (fun i x => (A p i x : ℚ)) :=
    (li p).comp (fun i : High p => i.val) Subtype.val_injective
  have dead (i : High 0) (j : High 1) (k : High 2) :
      ∑ x, A 0 i x * A 1 j x * A 2 k x = 0 := by
    by_contra h
    let e : Grid Bits n := ![i.val, j.val, k.val]
    obtain ⟨w,hw,le⟩ := live e (by rw [ghz_test]; exact h)
    have h0 : 4*n < 3 * cost len (w 0) :=
      lt_of_lt_of_le (Nat.lt_of_not_ge i.property) (Nat.mul_le_mul_left 3 (le 0))
    have h1 : 4*n < 3 * cost len (w 1) :=
      lt_of_lt_of_le (Nat.lt_of_not_ge j.property) (Nat.mul_le_mul_left 3 (le 1))
    have h2 : 4*n < 3 * cost len (w 2) :=
      lt_of_lt_of_le (Nat.lt_of_not_ge k.property) (Nat.mul_le_mul_left 3 (le 2))
    have sum := price w hw
    rw [Fin.sum_univ_three] at sum
    omega
  have low := slice_bound (A 0) (A 1) (A 2) (fun i => ab 0 i.val) (lin 0) (lin 1) (lin 2) dead
  have h0 := high 0
  have h1 := high 1
  have h2 := high 2
  omega

theorem not_dyadic : ¬ Dyadic (I := Bits) (J := Bits) ghz weight := by
  intro h
  have h' := transfer (I := Bits) (J := Bits) (A := Bits) (t := ghzZ) (u := weightZ)
    h Y V expansion mesh mesh_pos.le rate_pos
  obtain ⟨n,tr,bd⟩ := (h'.and budget).exists
  exact not_transfer bd (tr _ _ (fun _ => Kraft.words len mesh code n))

theorem ghz_rank (p : Fin 3) : (flatten (I := Bits) {p} ghz).rank = 2 := by
  have eq : ghz = RingNet.diag 2 (Fin 2) := by
    funext a
    simp [ghz, ghzZ, RingNet.diag]
  rw [eq]
  exact RingNet.diag_rank_at (m := 2) (by decide) (Fin 2) p

theorem weight_rank (p : Fin 3) : (flatten (I := Bits) {p} weight).rank = 2 := by
  obtain ⟨q,hq⟩ := exists_ne p
  let S : Finset (Fin 3) := {p}
  let row (i : Fin 2) : Label Bits S := fun _ => i
  let col (j : Fin 2) : Label Bits Sᶜ := fun t => if t.val = q then 1-j else 0
  have minor : (flatten (I := Bits) S weight).submatrix row col = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    let a (t : Fin 3) : Fin 2 := if t = p then i else if t = q then 1-j else 0
    have left : row i = fun t : ↥S => a t.val := by
      funext t
      exact (ite_eq_left (Finset.mem_singleton.mp t.property)).symm
    have right : col j = fun t : ↥Sᶜ => a t.val := by
      funext t
      exact (ite_eq_right (Finset.notMem_singleton.mp (Finset.mem_compl.mp t.property))).symm
    have total : ∑ t, (a t).val = i.val + (1-j.val) := by
      calc
        _ = ∑ t : Fin 3, ((if t = p then i.val else 0) + (if t = q then 1-j.val else 0)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hp : t = p
          · simp [a,hp,Ne.symm hq]
          by_cases ht : t = q
          · subst t
            fin_cases j <;> simp [a,hq]
          simp [a,hp,ht]
        _ = _ := by simp [Finset.sum_add_distrib]
    have test : (∑ t, (a t).val) = 1 ↔ i = j := by rw [total]; omega
    rw [Matrix.submatrix_apply,left,right,flatten_entry,Matrix.one_apply]
    simp [weight, weightZ, test]
  have bound := Matrix.rank_submatrix_le (flatten (I := Bits) S weight) row col
  rw [minor, Matrix.rank_one, Fintype.card_fin] at bound
  exact le_antisymm (singleton_rank_bound (I := Bits) weight p) bound

theorem rank_limit :
    (∀ p : Fin 3, (flatten (I := Bits) {p} ghz).rank = (flatten (I := Bits) {p} weight).rank) ∧
      ¬ Dyadic (I := Bits) (J := Bits) ghz weight :=
  ⟨fun p => (ghz_rank p).trans (weight_rank p).symm,not_dyadic⟩

private theorem flip_le (S : Finset (Fin 3)) (t : (Fin 3 → Fin 2) → ℚ) :
    (flatten (I := Bits) Sᶜ t).rank ≤ (flatten (I := Bits) S t).rank := by
  let f : Label Bits Sᶜᶜ → Label Bits S := fun b i => b ⟨i.val, by simp⟩
  have eq : flatten (I := Bits) Sᶜ t =
      (flatten (I := Bits) S t).transpose.submatrix id f := by
    ext r c
    let e := ((pairIndex (sides Bits Sᶜ)).trans (joinSites Bits Sᶜ)).symm
    obtain ⟨a,ha⟩ := e.surjective (r,c)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    change flatten (I := Bits) Sᶜ t (fun q => a q.val) (fun q => a q.val) =
      flatten (I := Bits) S t (fun q => a q.val) (fun q => a q.val)
    rw [flatten_entry, flatten_entry]
  rw [eq]
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (Matrix.rank_transpose _)

private theorem flip (S : Finset (Fin 3)) (t : (Fin 3 → Fin 2) → ℚ) :
    (flatten (I := Bits) Sᶜ t).rank = (flatten (I := Bits) S t).rank :=
  le_antisymm (flip_le S t) (by
    have eq (A B : Finset (Fin 3)) (h : A = Bᶜ) :
        (flatten (I := Bits) A t).rank ≤ (flatten (I := Bits) B t).rank := by
      subst A
      exact flip_le B t
    exact eq S Sᶜ (compl_compl S).symm)

private theorem empty_rank (t : (Fin 3 → Fin 2) → ℚ) (a : Fin 3 → Fin 2) (ha : t a = 1) :
    (flatten (I := Bits) ∅ t).rank = 1 := by
  let r : Unit → Label Bits ∅ := fun _ q => a q.val
  let c : Unit → Label Bits (∅ : Finset (Fin 3))ᶜ := fun _ q => a q.val
  have eq : (flatten (I := Bits) ∅ t).submatrix r c = (1 : Matrix Unit Unit ℚ) := by
    ext i j
    change flatten (I := Bits) ∅ t (fun q => a q.val) (fun q => a q.val) = _
    rw [flatten_entry,ha,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
  have bound := Matrix.rank_submatrix_le (flatten (I := Bits) ∅ t) r c
  rw [eq,Matrix.rank_one,Fintype.card_unit] at bound
  have ss : Subsingleton (Label Bits ∅) := by
    constructor
    intro u v
    funext q
    exact (Finset.notMem_empty _ q.property).elim
  exact le_antisymm ((Matrix.rank_le_card_height _).trans
    (Fintype.card_le_one_iff_subsingleton.mpr ss)) bound

/-- Even the entire flattening-rank profile can agree. -/
theorem all_cuts (S : Finset (Fin 3)) :
    (flatten (I := Bits) S ghz).rank = (flatten (I := Bits) S weight).rank := by
  have small (T : Finset (Fin 3)) (ht : T.card ≤ 1) :
      (flatten (I := Bits) T ghz).rank = (flatten (I := Bits) T weight).rank := by
    rcases Nat.eq_zero_or_pos T.card with e|e
    · rw [Finset.card_eq_zero.mp e, empty_rank ghz (fun _ => 0) (by simp [ghz,ghzZ]),
        empty_rank weight ![1,0,0] (by simp [weight,weightZ,Fin.sum_univ_three])]
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (le_antisymm ht e)
    exact rank_limit.1 p
  by_cases h : S.card ≤ 1
  · exact small S h
  have low : Sᶜ.card ≤ 1 := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  exact (flip S ghz).symm.trans ((small Sᶜ low).trans (flip S weight))

theorem profile_limit :
    (∀ S : Finset (Fin 3), (flatten (I := Bits) S ghz).rank =
      (flatten (I := Bits) S weight).rank) ∧ ¬ Dyadic (I := Bits) (J := Bits) ghz weight :=
  ⟨all_cuts,not_dyadic⟩

end Eto.RankLimit

#print axioms Eto.RankLimit.profile_limit

#print axioms Eto.RankLimit.rank_limit

#print axioms Eto.RankLimit.not_dyadic
