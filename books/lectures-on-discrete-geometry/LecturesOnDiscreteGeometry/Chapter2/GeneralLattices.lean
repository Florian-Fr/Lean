module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Chapter 2: Lattices, determinants and successive minima

J. Matoušek, *Lectures on Discrete Geometry*, Section 2.2, pp. 21–24.

A lattice in `ℝ^d` is a discrete subgroup `Λ` that spans `ℝ^d`: a `Submodule ℤ` with
`IsZLattice ℝ Λ`. Its determinant is `ZLattice.covolume Λ`.
-/

public section

open MeasureTheory Module Submodule
open scoped Pointwise

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Lattices and determinants** (p. 21). Let `z_1, …, z_d` be a basis of `ℝ^d`. The integer
combinations of the `z_i` form a lattice `Λ`; its determinant is `|det Z|`, where `Z` is the matrix
with the columns `z_i`, and this is the volume of the parallelepiped
`{∑ α_i z_i : α_i ∈ [0, 1]}`. -/
theorem page_21_determinant (z : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (∀ x, x ∈ span ℤ (Set.range z) ↔ ∃ m : Fin d → ℤ, x = ∑ i, m i • z i) ∧
      IsZLattice ℝ (span ℤ (Set.range z)) ∧
      ZLattice.covolume (span ℤ (Set.range z)) = |(Matrix.of fun i j => z j i).det| ∧
      volume {x | ∃ α : Fin d → ℝ, (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, α i • z i} =
        ENNReal.ofReal |(Matrix.of fun i j => z j i).det| := by
  have hdet : (Matrix.of fun i j => z j i).det = (Matrix.of z).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hvol := ZSpan.volume_fundamentalDomain z
  refine ⟨fun x => ?_, inferInstance, ?_, ?_⟩
  · rw [mem_span_range_iff_exists_fun]
    exact exists_congr fun m => eq_comm
  · rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain z volume), Measure.real, hvol, hdet,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  · rw [hdet, ← hvol, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped z volume)]
    congr 1
    ext x
    rw [mem_parallelepiped_iff]
    simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- **Theorem 2.2.2** (p. 22), the lattice basis theorem. Let `Λ` be a discrete subgroup of `ℝ^d`
that spans `ℝ^d`. Then there is a basis `z_1, …, z_d` of `ℝ^d` such that `Λ` consists of the integer
combinations of the `z_i`. -/
theorem theorem_2_2_2 (Λ : AddSubgroup (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y)
    (hs : span ℝ (Λ : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    ∃ z : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ x, x ∈ Λ ↔ ∃ m : Fin d → ℤ, x = ∑ i, m i • z i := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := DiscreteTopology.of_forall_le_dist hδ fun x y hxy =>
    hΛ x x.2 y y.2 fun h => hxy (Subtype.ext h)
  have : IsZLattice ℝ L := ⟨hs⟩
  obtain ⟨ι, _, _, b, hb⟩ := ZLattice.exists_basis_span_eq ℝ L
  have hc : Fintype.card ι = d := by
    rw [← finrank_eq_card_basis b, finrank_euclideanSpace_fin]
  refine ⟨b.reindex (Fintype.equivFinOfCardEq hc), fun x => ?_⟩
  have h1 : x ∈ Λ ↔ x ∈ span ℤ (Set.range (b.reindex (Fintype.equivFinOfCardEq hc))) := by
    rw [Basis.range_reindex, hb]
    exact Iff.rfl
  rw [h1, mem_span_range_iff_exists_fun]
  exact exists_congr fun m => eq_comm

/-- **Successive minima** (p. 24). Let `C` be a convex body in `ℝ^d` with the origin in its
interior. The `i`-th successive minimum of `C` with respect to the lattice `Λ` is the smallest `λ ≥
0` for which `λ C` contains `i` linearly independent points of `Λ`. (The library counts `i` from
zero.) -/
theorem page_24_successive_minima (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {C : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC : 0 ∈ interior (C : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ v : Fin (i + 1) → EuclideanSpace ℝ (Fin d), LinearIndependent ℝ v ∧
      ∀ j, v j ∈ Λ ∧ v j ∈ t • (C : Set (EuclideanSpace ℝ (Fin d)))}
      (ZLattice.successiveMin Λ C i) :=
  ZLattice.successiveMin_isLeast Λ hC i

/-- **Minkowski's second theorem** (p. 24). For a lattice `Λ` in `ℝ^d` and a convex body `C` with
the origin in its interior that is symmetric about the origin, the successive minima `λ_1, …, λ_d`
satisfy `(2^d / d!) det Λ ≤ λ_1 ⋯ λ_d vol(C) ≤ 2^d det Λ`. -/
theorem page_24_second_theorem (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {C : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC : 0 ∈ interior (C : Set (EuclideanSpace ℝ (Fin d)))) (hs : ∀ x ∈ C, -x ∈ C) :
    2 ^ d / (d.factorial : ℝ) * ZLattice.covolume Λ ≤
        (∏ i, ZLattice.successiveMin Λ C i) * volume.real (C : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∏ i, ZLattice.successiveMin Λ C i) * volume.real (C : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 ^ d * ZLattice.covolume Λ := by
  have h1 :=
    ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal Λ volume hC hs
  have h2 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ volume hs
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [show (2 : ℝ) ^ d / (d.factorial : ℝ) = 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) /
    ((finrank ℝ (EuclideanSpace ℝ (Fin d))).factorial : ℝ) by rw [hd],
    show (2 : ℝ) ^ d = 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) by rw [hd]]
  exact ⟨h1, h2⟩

end LecturesOnDiscreteGeometry
