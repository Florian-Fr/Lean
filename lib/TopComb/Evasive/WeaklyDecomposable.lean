module

public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Weakly decomposable complexes

A pure simplicial complex `K` of dimension `d` is weakly `k`-decomposable if it is a `d`-simplex, or
if it has a face `τ` of dimension at most `k` such that the complex of the faces that do not contain
`τ` is again of dimension `d` and weakly `k`-decomposable. For `k = 0` these are the weakly
vertex-decomposable complexes. In contrast to vertex-decomposable complexes
(`TopComb.IsVertexDecomposable`) there is no condition on links.

* `TopComb.IsWeaklyDecomposable k d K`: the definition of J. S. Provan and L. J. Billera, with the
  dimension `d` as a parameter.
* `TopComb.IsWeaklyVertexDecomposable`: the case `k = 0`.
* `TopComb.IsWeaklyDecomposable.isPure`, `TopComb.IsWeaklyDecomposable.mono`: purity, and
  monotonicity in `k`.
* `TopComb.isWeaklyDecomposable_map_iff`: invariance under injective relabelings.
* `TopComb.isWeaklyDecomposable_simplexBoundary`: the boundary of a simplex is weakly
  vertex-decomposable.

## References

* J. A. De Loera, S. Klee, *Not all simplicial polytopes are weakly vertex-decomposable*,
  arXiv:1203.1676, Section 2.1.
* J. S. Provan, L. J. Billera, *Decompositions of simplicial complexes related to diameters of
  convex polyhedra*, Math. Oper. Res. 5 (1980), 576–594.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {ι κ : Type*}

/-- **Weakly `k`-decomposable complexes of dimension `d`**: the simplices of dimension `d`, and the
pure complexes `K` of dimension `d` with a face `τ` of dimension at most `k` such that the complex
of the faces that do not contain `τ` is weakly `k`-decomposable of dimension `d`. -/
inductive IsWeaklyDecomposable (k d : ℕ) : PreAbstractSimplicialComplex ι → Prop
  /-- Simplices are weakly decomposable. -/
  | simplex (V : Finset ι) (hV : #V = d + 1) : IsWeaklyDecomposable k d (simplex V)
  /-- The recursive step. -/
  | step {K : PreAbstractSimplicialComplex ι} (τ : Finset ι) (hτ : τ ∈ K) (hcard : #τ ≤ k + 1)
      (hpure : K.IsPure d) (hdel : IsWeaklyDecomposable k d (deletion K τ)) :
      IsWeaklyDecomposable k d K

/-- **Weakly vertex-decomposable complexes**: the weakly `0`-decomposable complexes. -/
def IsWeaklyVertexDecomposable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ d, IsWeaklyDecomposable 0 d K

variable {k l d : ℕ} {K : PreAbstractSimplicialComplex ι}

/-- Weakly decomposable complexes are pure. -/
theorem IsWeaklyDecomposable.isPure (h : IsWeaklyDecomposable k d K) : K.IsPure d := by
  cases h with
  | simplex V hV => exact isPure_simplex hV
  | step τ _ _ hpure _ => exact hpure

/-- A weakly `k`-decomposable complex is weakly `l`-decomposable for `l ≥ k`. -/
theorem IsWeaklyDecomposable.mono (h : IsWeaklyDecomposable k d K) (hkl : k ≤ l) :
    IsWeaklyDecomposable l d K := by
  induction h with
  | simplex V hV => exact .simplex V hV
  | step τ hτ hcard hpure _ ih => exact .step τ hτ (hcard.trans (by omega)) hpure ih

/-- A weakly vertex-decomposable complex is a simplex, or a vertex can be deleted. -/
theorem IsWeaklyDecomposable.eq_simplex_or_exists_vertex (h : IsWeaklyDecomposable 0 d K) :
    (∃ V, K = PreAbstractSimplicialComplex.simplex V) ∨
      ∃ v, {v} ∈ K ∧ IsWeaklyDecomposable 0 d (deletion K {v}) := by
  cases h with
  | simplex V hV => exact .inl ⟨V, rfl⟩
  | step τ hτ hcard _ hdel =>
    have h1 : #τ = 1 :=
      le_antisymm (by simpa using hcard) (card_pos.2 (K.isRelLowerSet_faces hτ).1)
    obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    exact .inr ⟨v, hτ, hdel⟩

/-- **Weak decomposability is invariant under injective relabelings.** -/
theorem isWeaklyDecomposable_map_iff [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f) :
    IsWeaklyDecomposable k d (K.map f) ↔ IsWeaklyDecomposable k d K := by
  constructor
  · intro h
    generalize hL : K.map f = L at h
    induction h generalizing K with
    | simplex V hV =>
      have hsub : ∀ x ∈ V, x ∈ Set.range f := fun x hx => by
        have h1 : ({x} : Finset κ) ∈ K.map f := by
          rw [hL]
          exact mem_simplex.2 ⟨singleton_nonempty x, singleton_subset_iff.2 hx⟩
        obtain ⟨σ, -, hσ⟩ := mem_map_iff.1 h1
        obtain ⟨y, -, hy⟩ := mem_image.1 (hσ ▸ mem_singleton_self x : x ∈ σ.image f)
        exact ⟨y, hy⟩
      obtain ⟨W, -, rfl⟩ := subset_set_image_iff.1 (show (V : Set κ) ⊆ f '' Set.univ by
        rw [Set.image_univ]
        exact hsub)
      rw [← map_simplex] at hL
      rw [map_injective hf hL]
      exact .simplex W (by rwa [card_image_of_injective _ hf] at hV)
    | step τ hτ hcard hpure _ ih =>
      subst hL
      obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 hτ
      exact .step σ hσ (by rwa [card_image_of_injective _ hf] at hcard)
        ((isPure_map_iff f hf).1 hpure) (ih (map_deletion f hf))
  · intro h
    induction h with
    | simplex V hV =>
      rw [map_simplex]
      exact .simplex _ (by rwa [card_image_of_injective _ hf])
    | step τ hτ hcard hpure _ ih =>
      refine .step (τ.image f) (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
        (by rwa [card_image_of_injective _ hf]) ((isPure_map_iff f hf).2 hpure) ?_
      rwa [← map_deletion f hf]

theorem isWeaklyVertexDecomposable_map_iff [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) :
    IsWeaklyVertexDecomposable (K.map f) ↔ IsWeaklyVertexDecomposable K :=
  exists_congr fun _ => isWeaklyDecomposable_map_iff hf

/-- The boundary of a simplex is weakly vertex-decomposable: the deletion of a vertex gives the
opposite facet. -/
theorem isWeaklyDecomposable_simplexBoundary [DecidableEq ι] {V : Finset ι} (hV : #V = d + 2) :
    IsWeaklyDecomposable 0 d (simplexBoundary V) := by
  obtain ⟨v, hv⟩ : V.Nonempty := card_pos.1 (by omega)
  have hcard : #(V.erase v) = d + 1 := by
    rw [card_erase_of_mem hv]
    omega
  refine .step {v} (singleton_mem_simplexBoundary.2 ⟨hv, ?_⟩) (by simp)
    (isPure_simplexBoundary hV) ?_
  · rintro rfl
    simp at hV
  · convert IsWeaklyDecomposable.simplex (k := 0) (V.erase v) hcard using 1
    refine SetLike.ext fun σ => ?_
    rw [mem_deletion, mem_simplexBoundary, mem_simplex, singleton_subset_iff, subset_erase,
      and_assoc]
    refine and_congr_right fun _ => and_congr_left fun hvσ => ⟨fun h => h.subset, fun h => ?_⟩
    exact ⟨h, fun h' => hvσ (h' hv)⟩

end TopComb
