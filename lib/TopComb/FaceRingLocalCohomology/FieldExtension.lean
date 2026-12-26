module

public import TauCeti.LinearAlgebra.Matrix.Rank
public import TopComb.FaceRing.KoszulHomology
public import TopComb.LocalHomology.Buchsbaum

/-!
# Extension of the field of coefficients

The dimension of the reduced homology of a complex on a finite set of vertices does not change if
the field of coefficients is replaced by a larger field, and a Buchsbaum complex over a field is
Buchsbaum over each larger field.

* `TopComb.FaceRingLocalCohomology.finrank_boundaries_ringHom`: the dimension of the space of the
  boundaries.
* `TopComb.FaceRingLocalCohomology.finrank_homologyOfCard_ringHom`: the dimension of the homology.
* `TopComb.IsBuchsbaum.ringHom`: Buchsbaum complexes.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.FaceRing

namespace TopComb

/-- A Buchsbaum complex over a ring is Buchsbaum over each algebra over this ring. -/
theorem IsBuchsbaum.ringHom {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (h : IsBuchsbaum A K) :
    IsBuchsbaum B K :=
  ⟨h.1, fun σ hσ τ hτ => (h.2 σ hσ τ hτ).ringHom φ⟩

namespace FaceRingLocalCohomology

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k k' : Type*} [Field k] [Field k']

/-- The matrix of the boundary operator on the chains of a set `T` of finite sets. -/
def boundaryMatrix (k : Type*) [Field k] (T : Set (Finset ι)) : Matrix (Finset ι) T k :=
  .of fun t s => bdFace k s.1 t

omit [Finite ι] in
theorem finrank_boundaries_eq_rank [Fintype ι] (T : Set (Finset ι)) [Fintype T] :
    Module.finrank k ((Finsupp.supported k k T).map (bd k)) = (boundaryMatrix k T).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Finsupp.supported_eq_span_single, Submodule.map_span]
  let e := Finsupp.linearEquivFunOnFinite k k (Finset ι)
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_span]
  rw [← Set.image_comp, ← Set.image_comp, Set.image_eq_range]
  refine congrArg (fun s : Set (Finset ι → k) => Module.finrank k (Submodule.span k s))
    (congrArg Set.range (funext fun s => funext fun t => ?_))
  change bd k (Finsupp.single s.1 1) t = bdFace k s.1 t
  rw [bd_single_one]

/-- The dimension of the space of the boundaries of the chains of a set `T` of finite sets does not
depend on the field in a tower of fields. -/
theorem finrank_boundaries_ringHom (φ : k →+* k') (T : Set (Finset ι)) :
    Module.finrank k' ((Finsupp.supported k' k' T).map (bd k')) =
      Module.finrank k ((Finsupp.supported k k T).map (bd k)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite T
  rw [finrank_boundaries_eq_rank, finrank_boundaries_eq_rank, ← Matrix.rank_map _ φ]
  congr 1
  ext t s
  simp only [boundaryMatrix, Matrix.of_apply, Matrix.map_apply, bdFace_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp [sgn]
  · rw [map_zero]

/-- The dimension of the homology in terms of the numbers of faces and the ranks of the boundary
operators. -/
theorem finrank_homologyOfCard_add {S : Set (Finset ι)} (hS : IsLowerSet S) (j : ℕ) :
    Module.finrank k (homologyOfCard k S j) +
        Module.finrank k ((Finsupp.supported k k (faces S (j + 1))).map (bd k)) +
      Module.finrank k ((Finsupp.supported k k (faces S j)).map (bd k)) = (faces S j).ncard := by
  have : Module.Finite k (cyclesOfCard k S j) := Module.Finite.of_injective _
    (Submodule.subtype_injective _)
  have : Module.Finite k (Finsupp.supported k k (faces S j)) := Module.Finite.of_injective _
    (Submodule.subtype_injective _)
  have h1 := finrank_map_add_finrank_inf_ker (cyclesOfCard k S j) (boundariesOfCard k S j).mkQ
  have h2 := finrank_map_add_finrank_inf_ker (Finsupp.supported k k (faces S j)) (bd k)
  have hle : boundariesOfCard k S j ≤ cyclesOfCard k S j := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨supp_bd k (fun s hs t hts => hS hts hs) hy, bd_bd k y⟩
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hle] at h1
  rw [finrank_supported] at h2
  change Module.finrank k (homologyOfCard k S j) +
    Module.finrank k (boundariesOfCard k S j) + _ = _
  change _ + Module.finrank k (cyclesOfCard k S j) = _ at h2
  change Module.finrank k (homologyOfCard k S j) + _ = _ at h1
  omega

/-- **Extension of the field.** The dimension of the reduced homology does not depend on the field
in a tower of fields. -/
theorem finrank_homologyOfCard_ringHom (φ : k →+* k') {S : Set (Finset ι)} (hS : IsLowerSet S)
    (j : ℕ) : Module.finrank k' (homologyOfCard k' S j) =
      Module.finrank k (homologyOfCard k S j) := by
  have h1 := finrank_homologyOfCard_add (k := k) hS j
  have h2 := finrank_homologyOfCard_add (k := k') hS j
  rw [finrank_boundaries_ringHom φ, finrank_boundaries_ringHom φ] at h2
  omega

end FaceRingLocalCohomology

end TopComb
