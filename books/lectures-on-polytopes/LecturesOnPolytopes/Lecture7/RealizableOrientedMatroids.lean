module

public import LecturesOnPolytopes.Lecture7.OrientedMatroids
public import TopComb.OrientedMatroid.Realizable
public import TopComb.PseudosphereArrangements.LinearArrangements

/-!
# Lecture 7: realizable oriented matroids and stretchable arrangements

G. M. Ziegler, *Lectures on Polytopes*, Section 7.4, pp. 209–211 and 216.

An arrangement of pseudolines in the projective plane is given here by the corresponding arrangement
of centrally symmetric pseudocircles in the unit sphere of `ℝ³`, that is, by a
`TopComb.PseudosphereArrangement I (UnitSphere 2)`; lines correspond to great circles. The
central symmetry is not assumed, and the statements hold in every dimension `n`.
-/

public section

open Module TopComb TopComb.OrientedMatroid TopComb.PseudosphereArrangements
  TopComb.VectorConfiguration

namespace LecturesOnPolytopes

/-- **Proposition 7.22** (p. 209). Let `U` be a linear subspace of `ℝ ^ n` of dimension `r`. The set
of the sign vectors of the elements of `U` is the set of the covectors of an oriented matroid of
rank `r`: it satisfies the axioms (V0)–(V3) of Definition 7.21, and the longest chains
`0 < X₁ < ⋯ < X_r` have the length `r`. -/
theorem proposition_7_22 {ι : Type*} [Finite ι] (U : Submodule ℝ (ι → ℝ)) :
    ∃ M : OrientedMatroid ι, M.covectors = {X | ∃ u ∈ U, ∀ i, SignType.sign (u i) = X i} ∧
      M.rank = finrank ℝ U ∧
      IsGreatest {r | ∃ X : Fin (r + 1) → M.Covector, StrictMono X ∧ (X 0).1 = 0}
        (finrank ℝ U) :=
  ⟨ofSubmodule U, covectors_ofSubmodule U, rank_ofSubmodule U,
    rank_ofSubmodule U ▸ definition_7_21_rank (ofSubmodule U)⟩

/-- **Realizable oriented matroids** (p. 209). The oriented matroid of a finite family `v` of
vectors belongs in the sense of Proposition 7.22 to the space of the value vectors of the linear
functionals on `v`, and its rank is the rank of the family. An oriented matroid is realizable if and
only if its covectors are the sign vectors of a linear subspace. -/
theorem page_209_realizable {ι : Type*} [Finite ι] :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (v : ι → V),
      (ofVectors ℝ v).covectors = {X | ∃ u ∈ values ℝ v, ∀ i, SignType.sign (u i) = X i} ∧
        (ofVectors ℝ v).rank = finrank ℝ (Submodule.span ℝ (Set.range v))) ∧
    ∀ M : OrientedMatroid ι, M.IsRealizable ℝ ↔ ∃ U : Submodule ℝ (ι → ℝ),
      M.covectors = {X | ∃ u ∈ U, ∀ i, SignType.sign (u i) = X i} := by
  refine ⟨fun v => ⟨?_, rank_ofVectors v⟩, fun M => isRealizable_iff_exists_submodule.trans
    (exists_congr fun U => ⟨fun h => h ▸ covectors_ofSubmodule U, fun h =>
      OrientedMatroid.ext (h.trans (covectors_ofSubmodule U).symm)⟩)⟩
  rw [ofVectors_eq_ofSubmodule]
  exact covectors_ofSubmodule _

/-- **Definition 7.27** (p. 216). An arrangement `𝒜` of pseudospheres in the sphere of dimension `n`
is stretchable if and only if it is combinatorially equivalent to an arrangement of great spheres:
up to a relabeling `π` and changes `ε` of the positive sides the two arrangements have the same
oriented matroid. This holds if and only if the oriented matroid of `𝒜` is realizable, and also if
and only if some homeomorphism of the sphere carries `𝒜` to an arrangement of great spheres. The
arrangements of pseudolines are the case `n = 2`. -/
theorem definition_7_27 {I : Type*} [Finite I] {n : ℕ}
    (𝒜 : PseudosphereArrangement I (UnitSphere n)) :
    ((∃ ℬ : PseudosphereArrangement I (UnitSphere n), ℬ.IsLinear ∧
        ∃ (π : I ≃ I) (ε : I → ℤˣ), IsSignedIso 𝒜.toOrientedMatroid ℬ.toOrientedMatroid π ε) ↔
      𝒜.toOrientedMatroid.IsRealizable ℝ) ∧
    (𝒜.IsStretchable ↔ 𝒜.toOrientedMatroid.IsRealizable ℝ) := by
  refine ⟨?_, 𝒜.isStretchable_iff_isRealizable⟩
  rw [← 𝒜.isStretchable_iff_isRealizable]
  exact exists_congr fun ℬ => and_congr_right fun _ => (page_216_uniqueness 𝒜 ℬ).symm

/-- **Combinatorially equivalent arrangements** (Definition 7.27, p. 216). Let two arrangements of
pseudospheres have the same oriented matroid up to a relabeling and changes of the positive sides.
If one of them is stretchable, then so is the other one. -/
theorem definition_7_27_equivalent {I J : Type*} [Finite I] [Finite J] {n : ℕ}
    {𝒜 : PseudosphereArrangement I (UnitSphere n)} {ℬ : PseudosphereArrangement J (UnitSphere n)}
    (h : ∃ (π : I ≃ J) (ε : I → ℤˣ),
      IsSignedIso 𝒜.toOrientedMatroid ℬ.toOrientedMatroid π ε) :
    𝒜.IsStretchable ↔ ℬ.IsStretchable := by
  obtain ⟨π, ε, h⟩ := h
  rw [𝒜.isStretchable_iff_isRealizable, ℬ.isStretchable_iff_isRealizable, h.isRealizable_iff]

end LecturesOnPolytopes
