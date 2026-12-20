import OpenBase

/-! # Local coordinates for opening and closing a cycle

The cut edge has one common label e. At the root it supplies the incoming
port, and at the last vertex it supplies the outgoing port. The identities
below concern assignments with matching labels along the path.
-/
namespace Eto.RingNet
open Eto.WireTree
variable {m : ℕ} {E : Type} [Inhabited E]

private theorem successor (p : Fin (m+1)) (h : p ≠ Fin.last m) :
    finRotate (m+1) p ∈ (path m).kids p :=
  (mem_path_kids _ _).mpr (coe_finRotate_of_ne_last h)

private theorem child_ne_zero (p : Fin (m+1)) {q : Fin (m+1)}
    (hq : q ∈ (path m).kids p) : q ≠ 0 := by
  intro e
  have h := (mem_path_kids _ _).mp hq
  rw [e,Fin.val_zero] at h
  exact Nat.succ_ne_zero _ h.symm

def pack (p : Fin (m+1)) (v : E × Face m E p) : E × E :=
  (if p = 0 then v.1 else v.2.1.val,
   if h : p = Fin.last m then v.1
   else (v.2.2 ⟨finRotate (m+1) p,successor p h⟩).val)

def unpack (p : Fin (m+1)) (v : E × E) : E × Face m E p :=
  (if p = 0 then v.1 else if p = Fin.last m then v.2 else default,
   ⟨if p = 0 then default else v.1,fun h => ite_eq_left h⟩,
   fun q => ⟨v.2,fun h => (child_ne_zero p q.property h).elim⟩)

theorem pack_join (e : E) (z : ∀ p,Internal m E p) (p : Fin (m+1)) :
    pack p (ends m e p,plug (path m) z p) =
      (join e z p,join e z (finRotate (m+1) p)) := by
  apply Prod.ext
  · by_cases hp : p = 0 <;> simp [pack,ends,join,plug,hp]
  · by_cases h : p = Fin.last m
    · subst p
      simp only [pack,dite_true,ends,or_true,ite_true,finRotate_last,join]
    · have ne := child_ne_zero p (successor p h)
      simp only [pack,dite_eq_right h,plug,join,ite_eq_right ne]

theorem unpack_join (e : E) (z : ∀ p,Internal m E p) (p : Fin (m+1)) :
    unpack p (join e z p,join e z (finRotate (m+1) p)) =
      (ends m e p,plug (path m) z p) := by
  apply Prod.ext
  · by_cases hp : p = 0
    · simp [unpack,ends,join,hp]
    by_cases h : p = Fin.last m
    · simp only [unpack,ite_eq_right hp,ite_eq_left h,ends]
      rw [h,finRotate_last]
      simp [join]
    · simp [unpack,ends,hp,h]
  apply Prod.ext
  · apply Subtype.ext
    by_cases hp : p = 0
    · exact (ite_eq_left hp).trans ((z p).property hp).symm
    · simp [unpack,plug,join,hp]
  · funext q
    apply Subtype.ext
    have ne := child_ne_zero p q.property
    have h : p ≠ Fin.last m := by
      intro he
      have ht := (mem_path_kids p q.val).mp q.property
      exact q.val.isLt.ne (ht.trans (congrArg (fun i => i.val + 1) he))
    have eq : finRotate (m+1) p = q.val := Fin.ext
      ((coe_finRotate_of_ne_last h).trans ((mem_path_kids p q.val).mp q.property).symm)
    change join e z (finRotate (m+1) p) = (z q.val).val
    rw [eq,join,ite_eq_right ne]

end Eto.RingNet
