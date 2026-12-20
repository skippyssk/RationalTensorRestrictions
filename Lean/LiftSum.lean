import OpenTrace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A sum of cycle restrictions admits one traced lift. Its path cut
ranks cost at most the sum of the individual budgets, while the root
rank is at most one independently of the number of summands. -/

namespace Eto.RingNet
open Eto.Incidence Eto.WireTree

private theorem sum_bound {D C W : Type} [Fintype D] [Fintype C]
    (A : W → Matrix D C ℚ) {b : ℕ} (h : ∀ w, (A w).rank ≤ b) (S : Finset W) :
    (∑ w ∈ S, A w).rank ≤ S.card * b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert w S hw ih =>
    rw [Finset.sum_insert hw, Finset.card_insert_of_notMem hw, Nat.succ_mul, add_comm (S.card * b)]
    apply le_trans _ (Nat.add_le_add (h w) ih)
    rw [Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable {m : ℕ} {E : Type} [Fintype E] {I : Fin (m+1) → Type}
  [∀ p,Fintype (I p)]

theorem root_rank (F : (∀ p,Opened I E p) → ℚ) :
    (flatten ((path m).below (0 : Fin (m+1))) F).rank ≤ 1 := by
  have ss : Subsingleton (Label (Opened I E) ((path m).below 0)ᶜ) := by
    constructor
    intro a b
    funext i
    exact ((Finset.mem_compl.mp i.property) ((mem_path_below 0 i.val).mpr (Fin.zero_le _))).elim
  exact (Matrix.rank_le_card_width _).trans (Fintype.card_le_one_iff_subsingleton.mpr ss)

theorem merge [DecidableEq E] [Inhabited E] {W : Type} [Fintype W]
    (X : W → (∀ p,I p) → ℚ) (h : ∀ w, Liftable E (X w)) :
    ∃ F : (∀ p,Opened I E p) → ℚ, (∀ a, (∑ w, X w a) = close F a) ∧
      ∀ p, (flatten ((path m).below p) F).rank ≤
        Fintype.card W * Fintype.card (Internal m E p) := by
  choose U fit eq using h
  refine ⟨fun a => ∑ w, U w a,?_,?_⟩
  · intro a
    simp only [eq,close]
    exact Finset.sum_comm
  · intro p
    let S := (path m).below p
    have sm : flatten S (fun a => ∑ w, U w a) = ∑ w, flatten S (U w) := by
      ext i j
      rw [Matrix.sum_apply]
      rfl
    rw [sm]
    exact (sum_bound _ (fun w => fit w p) Finset.univ).trans_eq
      (congrArg (· * Fintype.card (Internal m E p)) Finset.card_univ)

end Eto.RingNet

#print axioms Eto.RingNet.root_rank
#print axioms Eto.RingNet.merge
