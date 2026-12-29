module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TopComb.GeometryOfNumbers.MinkowskiHlawka

/-!
# Chapter 2: The Minkowski–Hlawka theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 2.2, p. 23.

The lattice constant `Δ(C)` (`latticeConstant C`) is the infimum of the determinants of the lattices
that have no point except the origin in the interior of `C`. Star-shaped sets are star-shaped about
the origin.
-/

public section

open MeasureTheory Module
open TopComb.GeometryOfNumbers

namespace LecturesOnDiscreteGeometry

variable {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}

/-- **The Minkowski–Hlawka theorem** (p. 23). Let `C ⊆ ℝ^d`, `d ≥ 1`, be a compact star-shaped set.
For every `c > vol(C)` there is a lattice of determinant `c` that has no point except the origin in
`C`. If the origin is an interior point of `C`, then `vol(C) / Δ(C) ≥ 1`. -/
theorem page_23_minkowski_hlawka (hd : 1 ≤ d) (hC : IsCompact C) (hs : StarConvex ℝ 0 C) :
    (∀ c, volume.real C < c → ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
      (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧ ZLattice.covolume Λ = c ∧
        ∀ x ∈ Λ, x ∈ C → x = 0) ∧
      (0 ∈ interior C → 1 ≤ volume.real C / latticeConstant C) := by
  refine ⟨fun c hc => exists_lattice_of_starConvex volume (by simpa using hd) hC hs hc,
    fun h0 => ?_⟩
  rw [one_le_div (latticeConstant_pos volume hC.isBounded h0)]
  exact latticeConstant_le_measureReal volume hC hs ⟨0, interior_subset h0⟩

/-- **The Minkowski–Hlawka theorem for symmetric sets** (p. 23). Let `C ⊆ ℝ^d`, `d ≥ 2`, be a
compact star-shaped set that is symmetric about the origin. For every `c` with `2 ζ(d) c > vol(C)`,
where `ζ(d) = ∑_{n ≥ 1} n^(-d)`, there is a lattice of determinant `c` that has no point except the
origin in `C`. If the origin is an interior point of `C`, then `vol(C) / Δ(C) ≥ 2 ζ(d)`. -/
theorem page_23_minkowski_hlawka_symmetric (hd : 2 ≤ d) (hC : IsCompact C) (hs : StarConvex ℝ 0 C)
    (hsym : ∀ x ∈ C, -x ∈ C) :
    (∀ c, volume.real C < 2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ d) * c →
      ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
        (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧ ZLattice.covolume Λ = c ∧
          ∀ x ∈ Λ, x ∈ C → x = 0) ∧
      (0 ∈ interior C →
        2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ d ≤ volume.real C / latticeConstant C) := by
  have hf : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨fun c hc => exists_lattice_of_starConvex_zeta volume (by rwa [hf]) hC hs
    (Or.inr ⟨hsym, by rwa [hf]⟩), fun h0 => ?_⟩
  rw [le_div_iff₀ (latticeConstant_pos volume hC.isBounded h0)]
  have h := two_mul_zeta_mul_latticeConstant_le_measureReal volume (by rwa [hf]) hC hs hsym
  rwa [hf] at h

/-- **The Minkowski–Hlawka theorem for compact sets** (p. 23). For `d ≥ 2` the set `C` need not be
star-shaped: if `C ⊆ ℝ^d` is compact and `c > vol(C)`, there is a lattice of determinant at most `c`
that has no point except possibly the origin in `C`. -/
theorem page_23_compact_sets (hd : 2 ≤ d) (hC : IsCompact C) {c : ℝ} (hc : volume.real C < c) :
    ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)), (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ ≤ c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 :=
  exists_lattice_of_isCompact volume (by simpa using hd) hC hc

end LecturesOnDiscreteGeometry
