import Hub
import SiteInverse
import SiteRank

/-!
# Removing unused local dimensions

A Tucker factorization through the singleton ranks has full-column
local factors. Their left inverses recover the core from the original
tensor by one rational restriction, preserving each singleton rank.
-/

noncomputable section

namespace Eto.Rebuild
open Eto.Incidence

variable {P : Type} [Fintype P] [DecidableEq P] {I : P → Type} [∀ q, Fintype (I q)]

abbrev Core (x : (∀ q, I q) → ℚ) (p : P) := Fin (flatten {p} x).rank

theorem concise (x : (∀ q, I q) → ℚ) :
    ∃ d : (∀ q, Core x q) → ℚ, OneStep x d ∧ OneStep d x ∧
      ∀ q, (flatten {q} d).rank = (flatten {q} x).rank := by
  classical
  have size (q : P) : Fintype.card (Core x q) = (flatten {q} x).rank := Fintype.card_fin _
  obtain ⟨A,d,hx⟩ := tucker (K := Core x) x (fun q => (size q).symm.le)
  have rank (q : P) : (Matrix.of (A q)).rank = Fintype.card (Core x q) := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    exact (size q).le.trans (OneStep.rank_map x d A hx q)
  choose B hB using fun q => @full_columns _ _ _ _ (fun a b => Classical.propDecidable (a = b)) _ (rank q)
  have xd : OneStep x d := ⟨A,hx⟩
  have dx : OneStep d x := OneStep.reverse_maps x d A hx (fun q => B q) hB
  refine ⟨d,xd,dx,fun q => ?_⟩
  let : Nonempty P := ⟨q⟩
  exact le_antisymm (flatten_rank_le {q} dx.dyadic) (flatten_rank_le {q} xd.dyadic)

theorem core_nonempty (x : (∀ q, I q) → ℚ) (hx : ∃ a, x a ≠ 0) (q : P) :
    Nonempty (Core x q) := by
  obtain ⟨d,⟨A,hA⟩,_⟩ := concise x
  obtain ⟨a,ha⟩ := hx
  rw [hA] at ha
  obtain ⟨b,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨b q⟩

theorem core_card (x : (∀ q, I q) → ℚ) (p : P) :
    Fintype.card (Hub.Leaves p (Core x)) =
      ∏ q : {i // i ≠ p}, (flatten {q.val} x).rank := by
  let e : ↥(({p} : Finset P)ᶜ) ≃ {i // i ≠ p} :=
    ⟨fun q => ⟨q.val,Finset.notMem_singleton.mp (Finset.mem_compl.mp q.property)⟩,
     fun q => ⟨q.val,Finset.mem_compl.mpr (Finset.notMem_singleton.mpr q.property)⟩,
     fun _ => rfl,fun _ => rfl⟩
  unfold Hub.Leaves Label
  rw [Fintype.card_pi]
  exact Fintype.prod_equiv e _ _ fun _ => Fintype.card_fin _

theorem concise_full (x : (∀ q, I q) → ℚ) (p : P)
    (h : (flatten {p} x).rank = ∏ q : {i // i ≠ p}, (flatten {q.val} x).rank) :
    ∃ d : (∀ q, Core x q) → ℚ, OneStep x d ∧ OneStep d x ∧ Hub.Full p d := by
  obtain ⟨d,xd,dx,rank⟩ := concise x
  exact ⟨d,xd,dx,(rank p).trans (h.trans (core_card x p).symm)⟩

end Eto.Rebuild

#print axioms Eto.Rebuild.concise
#print axioms Eto.Rebuild.core_nonempty
#print axioms Eto.Rebuild.concise_full
