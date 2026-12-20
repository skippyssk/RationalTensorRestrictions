import OpenTrace
import RingPort
import RingSum

/-! # One simultaneous path lift characterizes an exact cyclic restriction -/
namespace Eto.RingNet
open Eto.Incidence Eto.WireTree
open scoped Classical
noncomputable section
variable {m : ℕ} {E : Type} [Fintype E] [DecidableEq E] [Inhabited E]
    {I : Fin (m+1) → Type} [∀ p,Fintype (I p)] {x : (∀ p,I p) → ℚ}

theorem open_wire (h : OneStep (J := fun _ => E × E) x (wire m E)) : Liftable E x := by
  obtain ⟨M,hM⟩ := (wire_iff x).mp h
  let A (p) (i : Opened I E p) (j : Face m E p) := M p i.1 (pack p (i.2,j))
  let F (a : ∀ p,Opened I E p) := ∑ z : ∀ p, Internal m E p,
    ∏ p, A p (a p) (plug (path m) z p)
  have fg : OneStep F (net (path m) (Internal m E)) :=
    exact_net (path m) _ A (fun _ => rfl)
  refine ⟨F,necessary _ fg.dyadic, fun a => ?_⟩
  rw [hM,split_sum]
  simp only [close,F,A,pack_join]

theorem shut_wire (h : Liftable E x) : OneStep (J := fun _ => E × E) x (wire m E) := by
  obtain ⟨F,fit,hF⟩ := h
  obtain ⟨A,hA⟩ := build (path m) (internal_root m E) fit
  let M (p) (i : I p) (v : E × E) := A p (i,(unpack p v).1) (unpack p v).2
  refine (wire_iff x).mpr ⟨M,fun a => ?_⟩
  rw [hF,close,split_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hA,sum_net (path m) (fun b => ∏ p, A p (a p, ends m e p) (b p))]
  simp only [M,unpack_join]

theorem trace_iff :
    OneStep (J := fun _ => E × E) x (wire m E) ↔ Liftable E x :=
  ⟨open_wire,shut_wire⟩

end
end Eto.RingNet
