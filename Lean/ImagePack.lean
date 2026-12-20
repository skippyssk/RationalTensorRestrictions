import BallColor

/-! # Encoding the colors of an arbitrary length list with a small image

This is the bounded-image version of the construction in BallPack. -/

namespace Eto.PermTest
open Trains Finset
open scoped Classical

private theorem pack_budget {q d r : ℕ} (hr : 2 ≤ r) :
    d*(q/r) + d/r*q ≤ q*d/(r/2) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < r/2)).mpr
  have a : (d*(q/r) + d/r*q) * r ≤ 2*(q*d) := by
    have h₁ := Nat.mul_le_mul_left d (Nat.div_mul_le_self q r)
    have h₂ := Nat.mul_le_mul_right q (Nat.div_mul_le_self d r)
    nlinarith only [h₁,h₂]
  have b := Nat.mul_le_mul_left (d*(q/r) + d/r*q) (Nat.mul_div_le r 2)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at b
  omega

/-- Regular colors are encoded by a short prefix. Exceptions use a private
flag and a word over the full set of layers. The codes are constant on each
fiber of the original list. -/
theorem pack_image {C : Type} {m q d r : ℕ} (hr : 2 ≤ r) (hq : r ≤ q)
    (c : Fin d → C) (hd : (univ.image c).card ≤ 2^((m+2)*q)) (hc : Sparse c (2^(q/r)) (d/r)) :
    ∃ (S : Fin d → Finset (Fin q)) (z : Fin d → Fin q → Extra m),
      (∑ i, (S i).card) ≤ q*d/(r/2) ∧
      ∀ i j, c i = c j ↔ ∀ a ∈ S i, z i a = z j a := by
  obtain ⟨T,hT,hE⟩ := hc
  let E := univ.image c
  let L := Fin (2^(m+2))
  let A := univ.map (Fin.castLEEmb (Nat.div_le_self q r))
  have ha : A.card = q/r := by simp [A]
  have han : A.Nonempty := card_pos.mp (by rw [ha]; exact Nat.div_pos hq (by omega))
  have hshort : Fintype.card T ≤ Fintype.card (A → L) := by
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,ha,Fintype.card_fin]
    refine hT.trans (Nat.pow_le_pow_left ?_ _)
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlong : Fintype.card E ≤ Fintype.card (Fin q → L) := by
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
    exact hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hshort
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hlong
  let b : L := ⟨0,by positivity⟩
  let z (x : C) (a : Fin q) : Extra m :=
    if ht : x ∈ T then (false, if hw : a ∈ A then f ⟨x,ht⟩ ⟨a,hw⟩ else b)
    else (true, if he : x ∈ E then g ⟨x,he⟩ a else b)
  have em (i : Fin d) : c i ∈ E := mem_image_of_mem _ (mem_univ i)
  refine ⟨fun i => if c i ∈ T then A else univ, fun i => z (c i), ?_, ?_⟩
  · simp only [apply_ite Finset.card, ha,card_univ,Fintype.card_fin,
      Finset.sum_ite, sum_const,Nat.nsmul_eq_mul]
    have hcard : (univ.filter (fun i => c i ∈ T)).card ≤ d :=
      (card_le_univ _).trans_eq (Fintype.card_fin d)
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ hcard) (Nat.mul_le_mul_right _ hE)).trans
      (pack_budget hr)
  · intro i j
    constructor
    · intro eq a _
      exact congrArg (fun x => z x a) eq
    intro eq
    obtain ⟨a,ha₀⟩ := han
    by_cases hi : c i ∈ T
    · simp only [hi,↓reduceIte] at eq
      by_cases hj : c j ∈ T
      · suffices e : f ⟨c i,hi⟩ = f ⟨c j,hj⟩ from congrArg Subtype.val (f.injective e)
        funext l
        simpa only [z,hi,hj,l.property,↓reduceDIte] using
          congrArg Prod.snd (eq l l.property)
      · have hx := eq a ha₀
        simp [z,hi,hj] at hx
    · simp only [hi,↓reduceIte] at eq
      by_cases hj : c j ∈ T
      · have hx := eq a (mem_univ _)
        simp [z,hi,hj] at hx
      · suffices e : g ⟨c i,em i⟩ = g ⟨c j,em j⟩ from congrArg Subtype.val (g.injective e)
        funext l
        simpa only [z,hi,hj,em i,em j,↓reduceDIte] using
          congrArg Prod.snd (eq l (mem_univ _))

end Eto.PermTest

#print axioms Eto.PermTest.pack_image
