module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TopComb.GeometryOfNumbers.LatticePackings

/-!
# Chapter 2: Mahler's theorem, the lattice constant and lattice packings

J. Matoušek, *Lectures on Discrete Geometry*, Section 2.2, p. 23.

A lattice in `ℝ^d` is a discrete subgroup `Λ` that spans `ℝ^d`: a `Submodule ℤ` with
`IsZLattice ℝ Λ`. Its determinant is `ZLattice.covolume Λ`. The lattice constant `Δ(C)`
(`latticeConstant C`) is the infimum of the determinants of the lattices that have no point except
the origin in the interior of `C`.
-/

public section

open MeasureTheory Module Filter Bornology
open scoped Pointwise Topology
open TopComb.GeometryOfNumbers

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Mahler's compactness theorem** (p. 23). Let `Λ_1, Λ_2, …` be lattices in `ℝ^d` with
determinants at most `M` such that every nonzero vector of each of them has length at least `r`, for
some `r > 0`. Then a subsequence converges to a lattice `Λ'`: it has bases that converge to a basis
of `Λ'`. The determinants of the subsequence converge to `det Λ'`. -/
theorem page_23_mahler (Λ : ℕ → Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [∀ n, DiscreteTopology (Λ n)] [∀ n, IsZLattice ℝ (Λ n)] {r M : ℝ} (hr : 0 < r)
    (hΛ : ∀ n, ∀ x ∈ Λ n, x ≠ 0 → r ≤ ‖x‖) (hM : ∀ n, ZLattice.covolume (Λ n) ≤ M) :
    ∃ (φ : ℕ → ℕ) (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin d))), StrictMono φ ∧
      (∃ _ : DiscreteTopology Λ', IsZLattice ℝ Λ') ∧ LatticeTendsto (Λ ∘ φ) atTop Λ' ∧
      Tendsto (fun n => ZLattice.covolume (Λ (φ n))) atTop (𝓝 (ZLattice.covolume Λ')) := by
  obtain ⟨φ, hφ, Λ', h⟩ := exists_latticeTendsto_subseq volume Λ hr hΛ hM
  exact ⟨φ, Λ', hφ, h.isZLattice, h, h.tendsto_covolume volume⟩

/-- **The lattice constant is attained** (p. 23). Let `C ⊆ ℝ^d` be a bounded set with the origin in
its interior. Among the lattices that have no point except the origin in the interior of `C` there
is one of least determinant, and `Δ(C)` is this determinant, a positive number. -/
theorem page_23_lattice_constant {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsBounded C)
    (h0 : 0 ∈ interior C) :
    0 < latticeConstant C ∧
      IsLeast {c : ℝ | ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
        ((∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧ ∀ x ∈ Λ, x ∈ interior C → x = 0) ∧
          ZLattice.covolume Λ = c} (latticeConstant C) :=
  ⟨latticeConstant_pos volume hC h0, isLeast_latticeConstant volume hC h0⟩

/-- **The interior is needed** (p. 23). Let `C ⊆ ℝ^d`, `d ≥ 1`, be compact. Among the lattices `Λ`
with `Λ ∩ C ⊆ {0}` there is none of least determinant. -/
theorem page_23_not_attained (hd : 1 ≤ d) {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    ¬ ∃ c, IsLeast {c : ℝ | ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
      (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧ (∀ x ∈ Λ, x ∈ C → x = 0) ∧
        ZLattice.covolume Λ = c} c := by
  have : NeZero d := ⟨by omega⟩
  rintro ⟨c, hc⟩
  exact not_isLeast_covolume volume hC c hc

/-- **The best constant** (p. 23). Let `C ⊆ ℝ^d` be a bounded star body: the origin is an interior
point, and with `x` the set `C` contains the points `t x`, `0 ≤ t < 1`, in its interior. Then
`vol(C) / Δ(C)` is the smallest number `D` such that every lattice `Λ` with `D det Λ < vol(C)` has a
point different from the origin in `C`. -/
theorem page_23_best_constant {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsBounded C)
    (h0 : 0 ∈ interior C) (hs : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t < 1 → t • x ∈ interior C) :
    IsLeast {D : ℝ | ∀ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
        (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) →
          D * ZLattice.covolume Λ < volume.real C → ∃ x ∈ Λ, x ≠ 0 ∧ x ∈ C}
      (volume.real C / latticeConstant C) :=
  isLeast_div_latticeConstant volume hC h0 hs

/-- **The density of a lattice packing** (p. 23). Let `C ⊆ ℝ^d` be a bounded convex set and `Λ` a
lattice such that the translates `v + C`, `v ∈ Λ`, have pairwise disjoint interiors. The part of the
ball of radius `r` about the origin that is covered by the translates tends to `vol(C) / det Λ` for
`r → ∞`. -/
theorem page_23_packing {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) (hb : IsBounded C)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} (h : IsLatticePacking Λ C) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball 0 r ∩ ((Λ : Set _) + C)) /
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) atTop
      (𝓝 (volume.real C / ZLattice.covolume Λ)) :=
  h.hasDensity volume hb (hC.addHaar_frontier volume)

/-- **The largest density of a lattice packing** (p. 23). Let `C ⊆ ℝ^d` be a bounded convex set with
interior points that is symmetric about the origin. The largest density of a packing by the
translates `v + C`, `v ∈ Λ`, for a lattice `Λ` is `2^(-d) vol(C) / Δ(C)`. The density is the limit
for `r → ∞` of the part of the ball of radius `r` that is covered. -/
theorem page_23_packing_density {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hb : IsBounded C) (hs : ∀ x ∈ C, -x ∈ C) (hi : (interior C).Nonempty) :
    IsGreatest {δ : ℝ | ∃ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)),
        IsLatticePacking Λ C ∧ HasDensity volume ((Λ : Set _) + C) δ}
      ((2 ^ d)⁻¹ * (volume.real C / latticeConstant C)) := by
  have h := isGreatest_density volume hC hb hs hi
  rwa [finrank_euclideanSpace_fin, mul_comm (2 ^ d), ← div_div, div_eq_inv_mul] at h

/-- **The largest density, measured in cubes** (p. 23). The same statement for the density that is
the limit for `r → ∞` of the part of the cube `(-r, r)^d` that is covered. -/
theorem page_23_packing_density_cubes {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) (hb : IsBounded C)
    (hs : ∀ x ∈ C, -x ∈ C) (hi : (interior C).Nonempty) :
    IsGreatest {δ : ℝ | ∃ Λ : Submodule ℤ (Fin d → ℝ), IsLatticePacking Λ C ∧
        Tendsto (fun r : ℝ =>
          volume.real ((Set.univ.pi fun _ => Set.Ioo (-r) r) ∩ ((Λ : Set _) + C)) /
          volume.real (Set.univ.pi fun _ : Fin d => Set.Ioo (-r) r)) atTop (𝓝 δ)}
      ((2 ^ d)⁻¹ * (volume.real C / latticeConstant C)) := by
  have h := isGreatest_density volume hC hb hs hi
  rw [finrank_fin_fun, mul_comm (2 ^ d), ← div_div, div_eq_inv_mul] at h
  have hball : ∀ r : ℝ, 0 < r →
      Metric.ball (0 : Fin d → ℝ) r = Set.univ.pi fun _ => Set.Ioo (-r) r := by
    intro r hr
    simp [ball_pi _ hr, Real.ball_eq_Ioo]
  convert h using 1
  ext δ
  refine exists_congr fun Λ => and_congr_right fun _ => tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hball r hr]

end LecturesOnDiscreteGeometry
