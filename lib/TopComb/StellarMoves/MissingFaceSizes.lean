module

public import TopComb.StellarMoves.EdgeSubdivisions
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The sizes of the missing faces under subdivisions of edges

The missing faces of a complex are its minimal non-faces. For a complex `K` let `d(K)` be the sum of
the sizes of the missing faces with at least three vertices, so that `d(K) = 0` for flag complexes.
The two examples of this file describe the behavior of `d` under the subdivision of an edge `{a, b}`
with a vertex `v`. If `{a, x, y}` is a missing face and `{a, b, x}` and `{a, b, y}` are faces, then
`{v, x, y}` is a missing face of the subdivision, in addition to `{a, x, y}`.

* `TopComb.StellarMoves.exists_missingFaceSizeSum_lt`: the value of `d` can increase if the edge is
  contained in no missing face.
* `TopComb.StellarMoves.exists_missingFaceSizeSum_eq`: the value of `d` can remain unchanged if the
  edge is contained in a missing face with three vertices.

The value `d(K) = 0` is preserved: `TopComb.StellarMoves.IsEdgeSubdivision.isFlag`.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

/-- The sum of the sizes of the missing faces with at least three vertices of a complex. -/
noncomputable def missingFaceSizeSum {ι : Type*} (K : PreAbstractSimplicialComplex ι) : ℕ :=
  ∑ᶠ (S : Finset ι) (_ : K.IsMinimalNonFace S ∧ 2 < S.card), S.card

section Examples

/-- The complex of the nonempty subsets of the members of a list. -/
private def ofFacets {n : ℕ} (F : List (Finset (Fin n))) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {σ | σ.Nonempty ∧ ∃ f ∈ F, σ ⊆ f}
  isRelLowerSet_faces := fun _ ⟨h, f, hf, hσ⟩ => ⟨h, fun _ hτ h' => ⟨h', f, hf, hτ.trans hσ⟩⟩

private theorem mem_ofFacets {n : ℕ} {F : List (Finset (Fin n))} {σ : Finset (Fin n)} :
    σ ∈ ofFacets F ↔ σ.Nonempty ∧ ∃ f ∈ F, σ ⊆ f := Iff.rfl

private theorem isMinimalNonFace_iff_erase {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {S : Finset ι} (hS : 2 < S.card) :
    K.IsMinimalNonFace S ↔ S ∉ K ∧ ∀ x ∈ S, S.erase x ∈ K := by
  rw [isMinimalNonFace_iff]
  constructor
  · rintro ⟨-, h, h'⟩
    refine ⟨h, fun x hx => h' ?_ (Finset.erase_ssubset hx)⟩
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    omega
  · rintro ⟨h, h'⟩
    refine ⟨Finset.card_pos.1 (by omega), h, fun T hT hTS => ?_⟩
    obtain ⟨x, hx, hxT⟩ := Finset.exists_of_ssubset hTS
    exact (K.isRelLowerSet_faces (h' x hx)).2 (Finset.subset_erase.2 ⟨hTS.subset, hxT⟩) hT

private theorem missingFaceSizeSum_eq {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {M : Finset (Finset (Fin n))}
    (h : ∀ S : Finset (Fin n), 2 < S.card ∧ S ∉ K ∧ (∀ x ∈ S, S.erase x ∈ K) ↔ S ∈ M) :
    missingFaceSizeSum K = ∑ S ∈ M, S.card := by
  rw [missingFaceSizeSum, ← finsum_mem_coe_finset]
  refine finsum_congr fun S => finsum_congr_Prop (propext ?_) fun _ => rfl
  rw [Finset.mem_coe, ← h S, and_comm]
  exact and_congr_right fun hS => isMinimalNonFace_iff_erase hS

/-- **An edge in no missing face.** There is a complex with an edge `{a, b}` that is contained in no
missing face with at least three vertices, such that the sum of the sizes of these missing faces
increases from `3` to `6` under the subdivision of `{a, b}`. The complex has the facets `abx`, `aby`
and `bxy`. Compare Lemma 5.2 of F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*,
arXiv:1302.5197. -/
theorem exists_missingFaceSizeSum_lt : ∃ (K : PreAbstractSimplicialComplex (Fin 5)) (a b v : Fin 5),
    a ≠ b ∧ {a, b} ∈ K ∧ {v} ∉ K ∧
      (∀ S, K.IsMinimalNonFace S → 2 < S.card → ¬ {a, b} ⊆ S) ∧
      missingFaceSizeSum K = 3 ∧ missingFaceSizeSum (stellarSubdivision K {a, b} v) = 6 := by
  refine ⟨ofFacets [{0, 1, 2}, {0, 1, 3}, {1, 2, 3}], 0, 1, 4, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_ofFacets]; decide
  · rw [mem_ofFacets]; decide
  · intro S h hS
    rw [isMinimalNonFace_iff_erase hS] at h
    simp only [mem_ofFacets] at h
    revert S
    decide
  · rw [missingFaceSizeSum_eq (M := {{0, 2, 3}})]
    · rfl
    · simp only [mem_ofFacets]
      decide
  · rw [missingFaceSizeSum_eq (M := {{0, 2, 3}, {4, 2, 3}})]
    · rfl
    · simp only [mem_stellarSubdivision_iff, mem_ofFacets]
      decide

/-- **An edge in a missing face.** There is a complex with an edge `{a, b}` that is contained in a
missing face with three vertices, such that the sum of the sizes of the missing faces with at least
three vertices is `6` before and after the subdivision of `{a, b}`. The complex has the facets
`abx`, `aby`, `bxy`, `az` and `bz`. Compare Lemma 5.1 of F. H. Lutz, E. Nevo, *Stellar theory for
flag complexes*, arXiv:1302.5197. -/
theorem exists_missingFaceSizeSum_eq : ∃ (K : PreAbstractSimplicialComplex (Fin 6)) (a b v : Fin 6),
    a ≠ b ∧ {a, b} ∈ K ∧ {v} ∉ K ∧
      (∃ S, K.IsMinimalNonFace S ∧ 2 < S.card ∧ {a, b} ⊆ S) ∧
      missingFaceSizeSum K = 6 ∧ missingFaceSizeSum (stellarSubdivision K {a, b} v) = 6 := by
  refine ⟨ofFacets [{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 4}, {1, 4}], 0, 1, 5, by decide,
    ?_, ?_, ⟨{0, 1, 4}, ?_, by decide, by decide⟩, ?_, ?_⟩
  · rw [mem_ofFacets]; decide
  · rw [mem_ofFacets]; decide
  · rw [isMinimalNonFace_iff_erase (by decide)]
    simp only [mem_ofFacets]
    decide
  · rw [missingFaceSizeSum_eq (M := {{0, 2, 3}, {0, 1, 4}})]
    · rfl
    · simp only [mem_ofFacets]
      decide
  · rw [missingFaceSizeSum_eq (M := {{0, 2, 3}, {5, 2, 3}})]
    · rfl
    · simp only [mem_stellarSubdivision_iff, mem_ofFacets]
      decide

end Examples

end TopComb.StellarMoves
