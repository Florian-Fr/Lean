module

public import LecturesOnPolytopes.Lecture7.RealizableOrientedMatroids
public import TopComb.OrientedMatroid.NonPappus

/-!
# Lecture 7: the non-Pappus oriented matroid

G. M. Ziegler, *Lectures on Polytopes*, Section 7.4, pp. 216–217.

The configuration of Pappus is described by nine elements `0, …, 8` and the eight triples of
`TopComb.OrientedMatroid.pappusTriples`. For lines, or for the vectors that are dual to them, a
triple is dependent if the three lines have a common point. An arrangement of pseudolines is given
by the corresponding arrangement of pseudocircles in the sphere, as in Definition 7.27.
-/

public section

open TopComb TopComb.OrientedMatroid TopComb.PseudosphereArrangements

namespace LecturesOnPolytopes

/-- **The theorem of Pappus** (p. 216) for oriented matroids of rank three. Let the eight triples of
the configuration of Pappus be dependent, and let all other triples with the possible exception of
`{6, 7, 8}` be independent. If the oriented matroid is realizable, then `{6, 7, 8}` is dependent. -/
theorem page_216_pappus {M : OrientedMatroid (Fin 9)} (hr : M.rank = 3)
    (h0 : ∀ a b c, (a, b, c) ∈ pappusTriples → ¬M.Indep {a, b, c})
    (h1 : ∀ a b c : Fin 9, a < b → b < c → (a, b, c) ∉ pappusTriples → (a, b, c) ≠ (6, 7, 8) →
      M.Indep {a, b, c}) (hM : M.IsRealizable ℝ) : ¬M.Indep {6, 7, 8} := by
  intro h2
  refine not_isRealizable_of_pappusTriples hr Function.injective_id (fun t ht => h0 _ _ _ ht)
    (fun a b c hab hbc ht => ?_) ℝ hM
  by_cases h : (a, b, c) = (6, 7, 8)
  · obtain ⟨rfl, rfl, rfl⟩ : a = 6 ∧ b = 7 ∧ c = 8 := by simpa using h
    exact h2
  · exact h1 a b c hab hbc ht h

/-- **The non-Pappus oriented matroid** (Example 7.28, pp. 216–217). There is an oriented matroid
`M` of rank three on ten elements that is not realizable, and also the oriented matroid of rank
three on nine elements that remains after the deletion of the last element is not realizable. The
dependent triples of the latter are the eight triples of the configuration of Pappus. Both are the
oriented matroids of arrangements of pseudocircles in the sphere, and no arrangement with one of
these oriented matroids is stretchable. -/
theorem example_7_28 : ∃ M : OrientedMatroid (Fin 10),
    (M.rank = 3 ∧ ¬M.IsRealizable ℝ) ∧
    ((M.restrict Fin.castSucc).rank = 3 ∧ ¬(M.restrict Fin.castSucc).IsRealizable ℝ) ∧
    (∀ a b c : Fin 9, a < b → b < c →
      ((M.restrict Fin.castSucc).Indep {a, b, c} ↔ (a, b, c) ∉ pappusTriples)) ∧
    ((∃ 𝒜 : PseudosphereArrangement (Fin 10) (UnitSphere 2), 𝒜.toOrientedMatroid = M) ∧
      ∀ 𝒜 : PseudosphereArrangement (Fin 10) (UnitSphere 2), 𝒜.toOrientedMatroid = M →
        ¬𝒜.IsStretchable) ∧
    (∃ 𝒜 : PseudosphereArrangement (Fin 9) (UnitSphere 2),
      𝒜.toOrientedMatroid = M.restrict Fin.castSucc) ∧
    ∀ 𝒜 : PseudosphereArrangement (Fin 9) (UnitSphere 2),
      𝒜.toOrientedMatroid = M.restrict Fin.castSucc → ¬𝒜.IsStretchable := by
  obtain ⟨⟨𝒜, -, h1, -⟩, ℬ, -, h2, -⟩ := exists_not_isStretchable_nonPappus
  refine ⟨nonPappus, ⟨rank_nonPappus, not_isRealizable_nonPappus ℝ⟩,
    ⟨rank_nonPappusDelete, not_isRealizable_nonPappusDelete ℝ⟩,
    fun a b c hab hbc => indep_nonPappusDelete_iff hab hbc,
    ⟨⟨𝒜, h1⟩, fun 𝒞 h3 h4 => ?_⟩, ⟨ℬ, h2⟩, fun 𝒞 h3 h4 => ?_⟩
  · exact not_isRealizable_nonPappus ℝ (h3 ▸ 𝒞.isStretchable_iff_isRealizable.1 h4)
  · have h5 := 𝒞.isStretchable_iff_isRealizable.1 h4
    rw [h3] at h5
    exact not_isRealizable_nonPappusDelete ℝ h5

end LecturesOnPolytopes
