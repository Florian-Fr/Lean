module

public import TopComb.CohenMacaulay.Basic
public import TopComb.Nerve.Generalized

/-!
# Complexes that contain all small sets of vertices

A simplicial complex on a nonempty vertex set, finite or infinite, that contains every nonempty set
of at most `m + 1` vertices is `(m - 1)`-connected
(`TopComb.isConnBelow_of_forall_card_le`), because its `m`-skeleton is that of the full simplex.
-/

@[expose] public section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

open Nerve

variable {V : Type*} [Nonempty V]

/-- A precomplex on a nonempty vertex set `V`, finite or infinite, that contains every nonempty set
of at most `m + 1` vertices has the `m`-skeleton of the full simplex on `V`, so its polyhedron is
`(m - 1)`-connected. -/
theorem isConnBelow_poly_of_forall_card_le (K : PreAbstractSimplicialComplex V) {m : ℕ}
    (hK : ∀ σ : Finset V, σ.Nonempty → σ.card ≤ m + 1 → σ ∈ K) : IsConnBelow m (Poly K) := by
  classical
  have hsk : K.skeleton m = (simplexOn (univ : Set V)).skeleton m := by
    ext σ
    change σ ∈ K.skeleton m ↔ σ ∈ (simplexOn univ).skeleton m
    rw [PreAbstractSimplicialComplex.mem_skeleton, PreAbstractSimplicialComplex.mem_skeleton]
    exact and_congr_left fun h => ⟨fun hσ => ⟨(K.isRelLowerSet_faces hσ).1, subset_univ _⟩,
      fun hσ => hK σ hσ.1 h⟩
  have hc := contractibleSpace_poly_simplexOn (V := V) (S := univ) univ_nonempty
  have h : IsConnBelow m (Poly (simplexOn (univ : Set V))) := IsConnBelow.of_contractibleSpace m
  rwa [isConnBelow_poly_iff_skeleton, ← hsk, ← isConnBelow_poly_iff_skeleton] at h

/-- A complex on a nonempty vertex set `V`, finite or infinite, that contains every nonempty set of
at most `m + 1` vertices is `(m - 1)`-connected. -/
theorem isConnBelow_of_forall_card_le (K : AbstractSimplicialComplex V) {m : ℕ}
    (hK : ∀ σ : Finset V, σ.Nonempty → σ.card ≤ m + 1 → σ ∈ K) : IsConnBelow m K.Realization :=
  (IsConnBelow.homeomorph_iff (realizationHomeomorph K) m).2
    (isConnBelow_poly_of_forall_card_le K.toPreAbstractSimplicialComplex hK)

end TopComb
