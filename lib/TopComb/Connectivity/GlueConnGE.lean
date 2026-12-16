module

public import TopComb.Index.Conn
public import TopComb.Connectivity.Glue

@[expose] public section

/-!
# Gluing connectivity along an open cover, in the `ConnGE` form

`TopComb.connGE_of_isOpen_cover` is the gluing lemma `TopComb.isConnBelow_of_isOpen_cover`
(`Connectivity/Glue.lean`) for `ConnGE`: if `X = U ∪ V` with `U`, `V` open, `conn U ≥ c`,
`conn V ≥ c` and `conn (U ∩ V) ≥ c - 1`, then `conn X ≥ c`.
-/

open Set TopologicalSpace

namespace TopComb

/-- **The gluing lemma for open covers** in the form of `ConnGE`: if `X = U ∪ V` with `U`, `V`
open, `U` and `V` `c`-connected and `U ∩ V` `(c - 1)`-connected, then `X` is `c`-connected. -/
theorem connGE_of_isOpen_cover {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) {c : ℕ} (hU' : ConnGE U c) (hV' : ConnGE V c)
    (hUV : ConnGE ↥(U ∩ V) ((c : ℤ) - 1)) : ConnGE X c := by
  have e : ∀ (Y : Type) [TopologicalSpace Y], ConnGE Y c ↔ IsConnBelow (c + 1) Y := fun Y _ => by
    rw [← connGE_sub_one_iff]; push_cast; ring_nf
  rw [e] at hU' hV' ⊢
  exact isConnBelow_of_isOpen_cover hU hV hcov hU' hV' (connGE_sub_one_iff.mp hUV)

end TopComb
