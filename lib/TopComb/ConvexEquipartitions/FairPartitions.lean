module

public import TopComb.ConvexEquipartitions.FairLimits
public import TopComb.ConvexSurfaceArea.Continuity

@[expose] public section

/-!
# Convex fair partitions into any number of parts

Theorems 1.1 and 7.1 of A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair partitions into an
arbitrary number of pieces* (arXiv:1804.03057v9): for `d ≥ 2`, a convex body in a Euclidean space of
dimension `d` is a union of `m` convex bodies with disjoint interiors that have equal values of
`d - 1` given measures with densities and of one given continuous function of a convex body, for
every `m ≥ 1`. The function can be the surface area, and in the plane the perimeter.

* `exists_convex_fair_partition`: Theorem 7.1, for every Euclidean space of dimension `d ≥ 2`;
* `exists_convex_fair_partition_surfaceArea`: `d - 1` measures and the surface area;
* `exists_convex_fair_partition_volume_surfaceArea`: volume and surface area;
* `exists_convex_fair_partition_plane`: one measure and one continuous function in the plane;
* `exists_convex_partition_area_perimeter`: **Theorem 1.1**, equal area and equal perimeter.

A convex body is here a nonempty compact convex set, Mathlib's `ConvexBody`; that the given body and
all parts have interior points is stated separately. The topological input is the zero property
of the configuration space for a prime number of points, `zeroProperty_of_isPrimePow`.

The proof follows the paper in the induction over the prime factors of `m` with separating sets in
the place of multivalued functions. The proof here restricts to a path of convex bodies before the
topological argument.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057).
-/

open Set MeasureTheory Module
open scoped ENNReal

namespace TopComb.ConvexEquipartitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 7.1** of A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair partitions into an
arbitrary number of pieces* (arXiv:1804.03057v9). Let `d ≥ 2`, let `μ 1, …, μ (d - 1)` be measures
with densities on a Euclidean space of dimension `d`, finite on compact sets, let `K` be a convex
body with interior points, and let `f` be a real function of a convex body that is continuous, in
the Hausdorff distance, on the convex bodies with interior points in `K`. Then for every `m ≥ 1` the
body `K` is the union of `m` convex bodies `C i` with interior points and pairwise disjoint
interiors such that all `C i` have the same measure `μ j K / m`, for every `j`, and the same value
of `f`.

The paper assumes that the measures are not zero on `K`; this is not needed. -/
theorem exists_convex_fair_partition {d : ℕ} (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (μ : Fin (d - 1) → Measure E) [∀ j, IsFiniteMeasureOnCompacts (μ j)] (hμ : ∀ j, μ j ≪ volume)
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) (f : ConvexBody E → ℝ)
    (hf : ContinuousOn f {C | (C : Set E) ⊆ K ∧ (interior (C : Set E)).Nonempty})
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Fin m → ConvexBody E,
      (∀ i, (interior (C i : Set E)).Nonempty) ∧
      ⋃ i, (C i : Set E) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set E)) (interior (C i' : Set E))) ∧
      (∀ j i, μ j (C i) = μ j K / m) ∧
      ∀ i i', f (C i) = f (C i') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  change Fin (k + 1) → Measure E at μ
  have hm' : m ≠ 0 := by omega
  by_cases h0 : μ 0 (K : Set E) = 0
  · -- the volume takes the place of the first measure
    let ν : Fin (k + 1) → Measure E := Fin.cons volume fun j => μ j.succ
    have h1 : ∀ j, IsFiniteMeasureOnCompacts (ν j) :=
      Fin.cases (inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure E)))
        fun j => inferInstanceAs (IsFiniteMeasureOnCompacts (μ j.succ))
    have h2 : ∀ j, ν j ≪ volume := Fin.cases (.refl volume) fun j => hμ j.succ
    obtain ⟨D, hD, hDf⟩ := exists_isEqualPartition_of_measure_ne_zero hE h2 K hK
      (Measure.measure_pos_of_nonempty_interior volume hK).ne' hf hm'
    refine ⟨D, hD.interior_nonempty, hD.iUnion_eq, hD.disjoint_interior, ?_, hDf⟩
    refine Fin.cases (fun i => ?_) fun j i => by simpa [ν] using hD.measure_eq j.succ i
    have h3 : μ 0 (D i : Set E) = 0 :=
      measure_mono_null ((subset_iUnion (fun i => (D i : Set E)) i).trans hD.iUnion_eq.subset) h0
    exact h3.trans (by rw [h0, ENNReal.zero_div])
  · obtain ⟨D, hD, hDf⟩ := exists_isEqualPartition_of_measure_ne_zero hE hμ K hK h0 hf hm'
    exact ⟨D, hD.interior_nonempty, hD.iUnion_eq, hD.disjoint_interior,
      fun j i => by simpa using hD.measure_eq j i, hDf⟩

/-- **Theorem 7.1 for the surface area** (A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair
partitions into an arbitrary number of pieces*, arXiv:1804.03057v9): a convex body `K` with interior
points in a Euclidean space of dimension `d ≥ 2` is, for every `m ≥ 1`, the union of `m` convex
bodies with interior points and disjoint interiors that have equal values of `d - 1` given measures
with densities and equal surface areas. -/
theorem exists_convex_fair_partition_surfaceArea {d : ℕ} (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (μ : Fin (d - 1) → Measure E) [∀ j, IsFiniteMeasureOnCompacts (μ j)] (hμ : ∀ j, μ j ≪ volume)
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Fin m → ConvexBody E,
      (∀ i, (interior (C i : Set E)).Nonempty) ∧
      ⋃ i, (C i : Set E) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set E)) (interior (C i' : Set E))) ∧
      (∀ j i, μ j (C i) = μ j K / m) ∧
      ∀ i i', ConvexSurfaceArea.surfaceArea (C i : Set E) =
        ConvexSurfaceArea.surfaceArea (C i' : Set E) := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_convex_fair_partition hd hE μ hμ K hK
    (fun C => (ConvexSurfaceArea.surfaceArea (C : Set E)).toReal)
    (ConvexSurfaceArea.continuousOn_toReal_surfaceArea_convexBody.mono fun _ h => h.2) hm
  exact ⟨C, h1, h2, h3, h4, fun i i' => (ENNReal.toReal_eq_toReal_iff'
    (ConvexSurfaceArea.surfaceArea_ne_top (C i).convex (C i).isBounded)
    (ConvexSurfaceArea.surfaceArea_ne_top (C i').convex (C i').isBounded)).1 (h5 i i')⟩

/-- **Equal volumes and equal surface areas**: a convex body with interior points in a Euclidean
space of dimension `d ≥ 2` is, for every `m ≥ 1`, the union of `m` convex bodies with disjoint
interiors, equal volumes and equal surface areas. -/
theorem exists_convex_fair_partition_volume_surfaceArea {d : ℕ} (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Fin m → ConvexBody E,
      (∀ i, (interior (C i : Set E)).Nonempty) ∧
      ⋃ i, (C i : Set E) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set E)) (interior (C i' : Set E))) ∧
      (∀ i, volume (C i : Set E) = volume (K : Set E) / m) ∧
      ∀ i i', ConvexSurfaceArea.surfaceArea (C i : Set E) =
        ConvexSurfaceArea.surfaceArea (C i' : Set E) := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_convex_fair_partition_surfaceArea hd hE
    (fun _ => volume) (fun _ => .refl volume) K hK hm
  exact ⟨C, h1, h2, h3, h4 ⟨0, by omega⟩, h5⟩

/-- **Theorem 1.1, general form** (A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair partitions
into an arbitrary number of pieces*, arXiv:1804.03057v9, with the remarks after the theorem): the
"area" can be any measure `μ` with a density, and the "perimeter" any real function `f` of a convex
body in the plane that is continuous, in the Hausdorff distance, on the convex bodies with interior
points in `K`. -/
theorem exists_convex_fair_partition_plane (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasureOnCompacts μ] (hμ : μ ≪ volume) (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (f : ConvexBody (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (hf : ContinuousOn f {C | (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K ∧
      (interior (C : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty})
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Fin m → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∀ i, (interior (C i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) ∧
      ⋃ i, (C i : Set (EuclideanSpace ℝ (Fin 2))) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set (EuclideanSpace ℝ (Fin 2))))
        (interior (C i' : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ i, μ (C i) = μ K / m) ∧ ∀ i i', f (C i) = f (C i') := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_convex_fair_partition le_rfl (by simp) (fun _ => μ)
    (fun _ => hμ) K hK f hf hm
  exact ⟨C, h1, h2, h3, h4 0, h5⟩

open scoped MeasureTheory in
/-- **Theorem 1.1** of A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair partitions into an
arbitrary number of pieces* (arXiv:1804.03057v9): **every convex body `K` in the plane can be
partitioned into `m` convex parts of equal area and equal perimeter, for every `m ≥ 1`.** The parts
are convex bodies with interior points, their union is `K`, and their interiors are pairwise
disjoint. The perimeter is the one-dimensional Hausdorff measure of the boundary, that is, the
length of the boundary curve (`ConvexSurfaceArea.surfaceArea_eq_eVariationOn`). -/
theorem exists_convex_partition_area_perimeter (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Fin m → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∀ i, (interior (C i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) ∧
      ⋃ i, (C i : Set (EuclideanSpace ℝ (Fin 2))) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set (EuclideanSpace ℝ (Fin 2))))
        (interior (C i' : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ i, volume (C i : Set (EuclideanSpace ℝ (Fin 2))) =
        volume (K : Set (EuclideanSpace ℝ (Fin 2))) / m) ∧
      ∀ i i', μH[1] (frontier (C i : Set (EuclideanSpace ℝ (Fin 2)))) =
        μH[1] (frontier (C i' : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨C, h1, h2, h3, h4, h5⟩ :=
    exists_convex_fair_partition_volume_surfaceArea le_rfl hE K hK hm
  exact ⟨C, h1, h2, h3, h4, fun i i' => by
    simpa only [ConvexSurfaceArea.surfaceArea_eq_hausdorffMeasure_one hE] using h5 i i'⟩

end TopComb.ConvexEquipartitions
