module

public import TopComb.PseudosphereArrangements.LinearArrangements
public import TopComb.PseudosphereArrangements.SphereRepresentation

/-!
# Chapter 6: Oriented matroids and pseudohyperplanes

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, p. 137.

A central arrangement of pseudohyperplanes in `ℝ^(n+1)` is represented by its intersection with the
unit sphere `UnitSphere n`, which is an arrangement of pseudospheres.
-/

public section

open Set TopComb TopComb.OrientedMatroid TopComb.PseudosphereArrangements

namespace LecturesOnDiscreteGeometry

/-- **Oriented matroids** (p. 137). A set `V` of sign vectors is the set of the covectors of an
oriented matroid if and only if it contains the zero vector, contains `-X` for each `X ∈ V`,
contains for `X, Y ∈ V` the composition, which is `X_i` where `X_i ≠ 0` and `Y_i` elsewhere, and if
for `X, Y ∈ V` and an index `j` with `X_j = -Y_j ≠ 0` there is `Z ∈ V` with `Z_j = 0` that agrees
with the composition at all `i` at which `X_i = -Y_i ≠ 0` does not hold. -/
theorem page_137_oriented_matroid {n : ℕ} (V : Set (Fin n → SignType)) :
    (∃ M : OrientedMatroid (Fin n), M.covectors = V) ↔
      0 ∈ V ∧ (∀ X ∈ V, -X ∈ V) ∧
        (∀ X ∈ V, ∀ Y ∈ V, (fun i => if X i = 0 then Y i else X i) ∈ V) ∧
        ∀ X ∈ V, ∀ Y ∈ V, ∀ j, X j ≠ 0 → X j = -Y j → ∃ Z ∈ V, Z j = 0 ∧
          ∀ i, ¬ (X i ≠ 0 ∧ X i = -Y i) → Z i = if X i = 0 then Y i else X i := by
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨M.zero_mem, fun X hX => M.neg_mem hX, fun X hX Y hY => M.comp_mem hX hY,
      fun X hX Y hY j h1 h2 => ?_⟩
    obtain ⟨Z, hZ, h3, h4⟩ := M.elim hX hY (e := j) ⟨h1, h2⟩
    exact ⟨Z, hZ, h3, fun i hi => h4 i hi⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨V, h1, fun hX => h2 _ hX, fun hX hY => h3 _ hX _ hY, fun hX hY e he => ?_⟩, rfl⟩
    obtain ⟨Z, hZ, h5, h6⟩ := h4 _ hX _ hY e he.1 he.2
    exact ⟨Z, hZ, h5, fun f hf => h6 f hf⟩

/-- **The representation theorem** (p. 137), a theorem of Lawrence. Every oriented matroid of rank
`n + 1` without loops and parallel elements is the oriented matroid of an essential arrangement of
pseudospheres in the unit sphere of `ℝ^(n+1)`. The arrangement is essentially unique: two such
arrangements are carried to each other by a homeomorphism of the sphere. An oriented matroid of rank
`n + 1` with loops and parallel elements has also a representation, in which pseudospheres may
coincide or be the whole sphere. -/
theorem page_137_representation {I : Type*} [Finite I] (M : OrientedMatroid I) {n : ℕ}
    (hr : M.rank = n + 1) :
    ((∀ i, ∃ X ∈ M.covectors, X i ≠ 0) → M.IsSimple →
      (∃ 𝒜 : PseudosphereArrangement I (UnitSphere n), 𝒜.IsEssential ∧ 𝒜.toOrientedMatroid = M) ∧
      ∀ 𝒜 ℬ : PseudosphereArrangement I (UnitSphere n), 𝒜.toOrientedMatroid = M →
        ℬ.toOrientedMatroid = M → ∃ φ : UnitSphere n ≃ₜ UnitSphere n,
          (fun S => φ '' S) '' range 𝒜.pseudosphere = range ℬ.pseudosphere) ∧
    ∃ σ : UnitSphere n → I → SignType, IsArrangement univ σ ∧
      ∀ X, (∃ x, σ x = X) ↔ X ∈ M.covectors ∧ X ≠ 0 := by
  refine ⟨fun h0 hM => ⟨exists_pseudosphereArrangement M hr h0 hM, fun 𝒜 ℬ h1 h2 => ?_⟩, ?_⟩
  · refine (𝒜.equivalent_iff_nonempty_iso ℬ).2 ?_
    rw [PseudosphereArrangement.toInvolution, PseudosphereArrangement.toInvolution,
      InvolutionOrientedMatroid.nonempty_iso_ofOrientedMatroid_iff, h1, h2]
    exact ⟨Equiv.refl I, 1, IsSignedIso.refl _⟩
  · obtain ⟨σ, h1, -, h3⟩ := exists_isArrangement M hr.le
    exact ⟨σ, h1, fun X => (h3 X).trans (by simp [hr])⟩

end LecturesOnDiscreteGeometry
