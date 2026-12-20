import RingBase
import Tree

/-! # Open a cycle between the last vertex and vertex zero -/
namespace Eto.RingNet
open Eto.WireTree
variable {m : ℕ} {E : Type} [Inhabited E]

abbrev Internal (m : ℕ) (E : Type) [Inhabited E] (p : Fin (m+1)) :=
  {e : E // p = 0 → e = default}

def ends (m : ℕ) (e : E) (p : Fin (m+1)) : E :=
  if p = 0 ∨ p = Fin.last m then e else default

def join (e : E) (z : ∀ p, Internal m E p) (p : Fin (m+1)) : E :=
  if p = 0 then e else (z p).val

abbrev Face (m : ℕ) (E : Type) [Inhabited E] := Port (path m) (Internal m E)

end Eto.RingNet
