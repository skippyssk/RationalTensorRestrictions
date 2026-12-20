import BallBase

/-! Independent copies of a signed permutation test on disjoint sets of slots. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section

variable {P : Type} {I J : P → Type} {d q s a n : ℕ}

private def blockIndex : (Fin n × Fin d) ≃ Fin (d*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

private def blockPerm (τ : Fin n → GroupAt P d) : GroupAt P (d*n) :=
  fun p => blockIndex.symm.trans ((show Equiv.Perm (Fin n × Fin d) from
    { toFun := fun x => (x.1, τ x.1 p x.2)
      invFun := fun x => (x.1, (τ x.1 p).symm x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }).trans blockIndex)

private theorem blockPerm_apply (τ : Fin n → GroupAt P d) (p : P) (i : Fin n) (j : Fin d) :
    blockPerm τ p (blockIndex (i,j)) = blockIndex (i,τ i p j) := by
  simp [blockPerm]

private theorem blockPerm_inj :
    Function.Injective (blockPerm (P:=P) (n:=n) (d:=d)) := by
  intro τ τ' h
  funext i p
  apply Equiv.ext
  intro j
  have e := congrArg (fun σ : GroupAt P (d*n) => σ p (blockIndex (i,j))) h
  simp only [blockPerm_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and] at e
  exact e

private def blockPart {X : Type} (f : Fin (d*n) → X) (i : Fin n) (j : Fin d) : X :=
  f (blockIndex (i,j))

private theorem block_act (x : Fin (d*n) → Words I q) (τ : Fin n → GroupAt P d)
    (i : Fin n) (j : Fin d) :
    act (blockPerm τ) x (blockIndex (i,j)) = act (τ i) (blockPart x i) j := by
  funext l p
  simp only [act,blockPart,blockPerm_apply]

private theorem profile_block (V : Fin (d*n) → Fin q → Entry I → ℤ)
    (x : Fin (d*n) → Words I q) (τ : Fin n → GroupAt P d) :
    profile V x (blockPerm τ) = ∏ i, profile (blockPart V i) (blockPart x i) (τ i) := by
  unfold profile
  rw [← Equiv.prod_comp (blockIndex (n:=n) (d:=d)),Fintype.prod_prod_type]
  simp only [block_act,blockPart]

private theorem row_block (t : Entry I → ℤ) (x : Fin (d*n) → Words I q)
    (τ : Fin n → GroupAt P d) :
    row t x (blockPerm τ) = ∏ i, row t (blockPart x i) (τ i) := by
  simp only [row_eq,tpow_apply]
  rw [← Equiv.prod_comp (blockIndex (n:=n) (d:=d)),Fintype.prod_prod_type]
  simp only [block_act]

variable [Fintype P] [DecidableEq P]

private def powWeights (n : ℕ) (g : GroupAt P d → ℤ) (σ : GroupAt P (d*n)) : ℤ :=
  ∑ τ : Fin n → GroupAt P d, if blockPerm τ = σ then ∏ i, g (τ i) else 0

private theorem powWeights_dot (g : GroupAt P d → ℤ) (z : GroupAt P (d*n) → ℤ)
    (v : Fin n → GroupAt P d → ℤ)
    (eq : ∀ τ : Fin n → GroupAt P d, z (blockPerm τ) = ∏ i, v i (τ i)) :
    (∑ σ, powWeights n g σ * z σ) = ∏ i, ∑ σ, g σ * v i σ := by
  simp only [powWeights,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,Fintype.prod_sum]
  simp only [Fintype.sum_ite_eq, eq, prod_mul_distrib]

private theorem powWeights_bound {g : GroupAt P d → ℤ}
    (hg : ∀ σ, |g σ| ≤ (2:ℤ)^(a*q*d)) (σ : GroupAt P (d*n)) :
    |powWeights n g σ| ≤ (2:ℤ)^(a*q*(d*n)) := by
  unfold powWeights
  by_cases e : ∃ τ : Fin n → GroupAt P d, blockPerm τ = σ
  · obtain ⟨τ,rfl⟩ := e
    rw [sum_eq_single τ,ite_eq_left rfl,abs_prod]
    · calc
        _ ≤ ∏ _i : Fin n, (2:ℤ)^(a*q*d) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hg (τ i))
        _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_assoc (a*q)]
    · intro τ' _ hn
      exact ite_eq_right (fun e => hn (blockPerm_inj e))
    · simp
  · push Not at e
    simp only [ite_eq_right (e _),sum_const_zero,abs_zero]
    positivity

private theorem cheap_part (S : Fin (d*n) → Finset (Fin q))
    (hs : 0 < s) (hn : 0 < n) (h : (∑ i, (S i).card) ≤ q*(d*n)/s) :
    ∃ i : Fin n, (∑ j, (blockPart S i j).card) ≤ q*d/s := by
  by_contra! hno
  have hl : ∀ i : Fin n, q*d < (∑ j, (blockPart S i j).card) * s :=
    fun i => (Nat.div_lt_iff_lt_mul hs).mp (hno i)
  have hn' : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have bad := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin n)) (fun i _ => hl i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_mul] at bad
  have hu := (Nat.le_div_iff_mul_le hs).mp h
  rw [← Equiv.sum_comp (blockIndex (n:=n) (d:=d)),Fintype.sum_prod_type] at hu
  exact (not_lt_of_ge (show (∑ i, ∑ j, (blockPart S i j).card) * s ≤ n * (q*d) by
    rw [Nat.mul_comm n, Nat.mul_assoc]; exact hu)) bad

variable [∀ p, Fintype (I p)] {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem BallWitness.power {g : GroupAt P d → ℤ}
    (h : BallWitness t u q (q*d/s) g) (hs : 0 < s) (hn : 0 < n)
    (hg : ∀ σ, |g σ| ≤ (2:ℤ)^(a*q*d)) :
    ∃ G : GroupAt P (d*n) → ℤ, BallWitness t u q (q*(d*n)/s) G ∧
      ∀ σ, |G σ| ≤ (2:ℤ)^(a*q*(d*n)) := by
  refine ⟨powWeights n g, ⟨?_,?_⟩, powWeights_bound hg⟩
  · intro S hS V x
    obtain ⟨i,hi⟩ := cheap_part S hs hn hS
    rw [powWeights_dot g _ (fun j => profile (blockPart (perturbed u S V) j) (blockPart x j))
      (profile_block _ _)]
    exact prod_eq_zero (mem_univ i) (h.1 (blockPart S i) hi (blockPart V i) (blockPart x i))
  · obtain ⟨x,hx⟩ := h.2
    let y : Fin (d*n) → Words I q := fun a => x (blockIndex.symm a).2
    have hy (i : Fin n) : blockPart y i = x := by
      funext j
      simp [blockPart,y]
    refine ⟨y,?_⟩
    rw [powWeights_dot g _ (fun i => row t (blockPart y i)) (row_block _ _)]
    simpa only [hy,prod_const,card_univ,Fintype.card_fin] using
      (pow_ne_zero n hx)

end
end Eto.PermTest

#print axioms Eto.PermTest.BallWitness.power

