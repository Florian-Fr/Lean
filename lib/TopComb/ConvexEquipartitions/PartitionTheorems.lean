module

public import TopComb.ConvexEquipartitions.PartitionFunctions
public import TopComb.ConvexEquipartitions.PrimePowerMaps
public import TopComb.ConvexSurfaceArea.Continuity
public import TopComb.PowerDiagrams.ConvexBodyParts

@[expose] public section

/-!
# Convex partitions with parts of equal measure that equalize `d - 1` functions

Let `n` be a prime power and `d ≥ 2`. By Theorem 1.2 of arXiv:1202.5504 there is no equivariant map
from the configuration space of `n` different points of `ℝ^d` to `W_n^{⊕(d-1)} ∖ 0`
(`not_exists_isSrMap_conf_Wne`). This file has the consequences for convex partitions.

* `exists_sites_forall_eq`: a continuous equivariant map from the configuration space to `n`-tuples
  of vectors of `ℝ^(d-1)` has a value whose `n` vectors are equal;
* `exists_partition_forall_eq`: **Theorem 1.4, first half**, for equivariant functions on the space
  of partitions of `ℝ^d` into `n` convex sets of equal measure;
* `forall_exists_partition_iff_isPrimePow`: **Theorem 1.4**, both halves: for `n ≥ 2` such
  functions can always be equalized if and only if `n` is a prime power;
* `exists_partition_convexBody_forall_eq`: **Theorem 1.3**, for `d - 1` continuous functions of
  convex bodies and a measure whose support is a convex body `K`; the functions are evaluated on the
  intersections of `K` with the parts;
* `exists_convexBodies_equal_volume`: every convex body in `ℝ^d` has a partition into `n` convex
  bodies of equal volume that equalizes `d - 1` continuous functions of convex bodies;
* `exists_convexBodies_equal_area_perimeter`: **every convex body in the plane has a partition into
  `n` convex bodies of equal area and equal perimeter**, and
  `exists_convexBodies_equal_area_perimeter_polygon`: the statement for convex polygons.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77 (arXiv:1202.5504).
-/

open MeasureTheory Set
open TopComb.ConvexSurfaceArea (surfaceArea)

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-- **The test map**: if `n` is a prime power and `d ≥ 2`, then every continuous equivariant map
from the configuration space of `n` different points of `ℝ^d` to the `n`-tuples of vectors of
`ℝ^(d-1)` has a value whose `n` vectors are equal. -/
theorem exists_sites_forall_eq (hn : IsPrimePow n) (hd : 2 ≤ d)
    {g : {x : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective x} →
      Fin n → Fin (d - 1) → ℝ} (hg : Continuous g)
    (hge : ∀ (σ : Equiv.Perm (Fin n)) x, g (permuteSites σ x) = tupAct σ (g x)) :
    ∃ x, ∀ i i', g x i = g x i' := by
  classical
  by_contra! h
  refine not_exists_isSrMap_conf_Wne hn hd
    ⟨fun x => if hx : Function.Injective x then pr (g ⟨x, hx⟩) else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_pr.comp hg).congr fun x => ?_
    have hx : Function.Injective x.1 := x.2
    simp only [Function.comp_apply, domRestrict_apply, dite_eq_left hx]
  · intro x hx
    have hx : Function.Injective x := hx
    simp only [dite_eq_left hx]
    refine ⟨pr_mem_W _, fun h₀ => ?_⟩
    obtain ⟨i, i', hi⟩ := h ⟨x, hx⟩
    exact hi (pr_eq_zero_iff.1 h₀ i i')
  · intro σ x hx
    have hx : Function.Injective x := hx
    have hx' : Function.Injective (tupAct σ x) := (permuteSites σ ⟨x, hx⟩).2
    simp only [dite_eq_left hx, dite_eq_left hx']
    rw [← pr_tupAct, ← hge]
    rfl

section Measure

variable [NeZero n] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]

/-- **Theorem 1.4, first half**, of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions
via equivariant obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504). Let `d ≥ 2`, let
`n` be a prime power, let `μ` be a finite measure on `ℝ^d` with a density, and let `F j` be `d - 1`
continuous equivariant functions with values in `ℝⁿ` on the space of partitions of `ℝ^d` into `n`
convex sets of equal measure. Then some partition equalizes the components of every function `F j`.
The partition can be chosen as a power diagram. -/
theorem exists_partition_forall_eq (hn : IsPrimePow n) (hd : 2 ≤ d)
    (hμ : μ ≪ volume) {F : Fin (d - 1) → EqualMeasurePartition μ (Fin n) → Fin n → ℝ}
    (hF : ∀ j, Continuous (F j))
    (hFe : ∀ j (σ : Equiv.Perm (Fin n)) P, F j (σ • P) = tupAct σ (F j P)) :
    ∃ P : EqualMeasurePartition μ (Fin n),
      (∃ x, P = .ofSites hμ x) ∧ ∀ j i i', F j P i = F j P i' := by
  have hc := EqualMeasurePartition.continuous_ofSites (ι := Fin n) hμ
  obtain ⟨x, hx⟩ := exists_sites_forall_eq hn hd (g := fun x i j => F j (.ofSites hμ x) i)
    (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((hF j).comp hc)) fun σ x => by
    ext i j
    rw [EqualMeasurePartition.ofSites_permuteSites, hFe]
    rfl
  exact ⟨_, ⟨x, rfl⟩, fun j i i' => congrFun (hx i i') j⟩

/-- **Theorem 1.3** of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504). Let `d ≥ 2`, let `n` be a prime
power, let `μ ≠ 0` be a finite measure on `ℝ^d` with a density whose support is the convex body `K`,
and let `f j` be `d - 1` real functions that are continuous on the convex bodies in `K` with
interior points, for the Hausdorff distance. Then there is a partition of `ℝ^d` into `n` closed
convex sets `P i` of equal measure such that for every `j` the values `f j (K ∩ P i)` are equal. The
partition can be chosen as a power diagram. -/
theorem exists_partition_convexBody_forall_eq (hn : IsPrimePow n) (hd : 2 ≤ d)
    (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : μ (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hKμ : (K : Set (EuclideanSpace ℝ (Fin d))) ⊆ μ.support)
    {f : Fin (d - 1) → ConvexBody (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ∀ j, ContinuousOn (f j)
      {C | (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧ C ≤ K}) :
    ∃ P : EqualMeasurePartition μ (Fin n), (∃ x, P = .ofSites hμ x) ∧
      ∀ j i i', f j (P.interBody K hK hμ₀ i) = f j (P.interBody K hK hμ₀ i') :=
  exists_partition_forall_eq hn hd hμ (F := fun j P i => f j (P.interBody K hK hμ₀ i))
    (fun j => continuous_pi fun i => (hf j).comp_continuous
      (EqualMeasurePartition.continuous_interBody hμ K hK hKμ hμ₀ i) fun P =>
        ⟨P.interior_interBody_nonempty hμ K hK hμ₀ i, fun _ h => h.1⟩)
    fun _ _ _ => rfl

omit [NeZero n] in
/-- **Theorem 1.4** of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504), both halves. Let `d ≥ 2` and
`n ≥ 2`, and let `μ ≠ 0` be a finite measure on `ℝ^d` with a density. For all `d - 1` continuous
equivariant functions with values in `ℝⁿ` on the space of partitions of `ℝ^d` into `n` convex sets
of equal measure there is a partition that equalizes the components of every function, if and only
if `n` is a prime power. -/
theorem forall_exists_partition_iff_isPrimePow (hn : 2 ≤ n) (hd : 2 ≤ d) (hμ : μ ≪ volume)
    (hμ₀ : μ ≠ 0) :
    (∀ F : Fin (d - 1) → EqualMeasurePartition μ (Fin n) → Fin n → ℝ,
      (∀ j, Continuous (F j)) →
      (∀ j (σ : Equiv.Perm (Fin n)) P, F j (σ • P) = tupAct σ (F j P)) →
      ∃ P, ∀ j i i', F j P i = F j P i') ↔ IsPrimePow n := by
  refine ⟨fun h => ?_, fun hnp F hF hFe => ?_⟩
  · by_contra hnp
    obtain ⟨F, hF, hFe, hne⟩ := exists_functions_not_equalized hn hnp hd hμ hμ₀
    obtain ⟨P, hP⟩ := h F hF hFe
    exact hne P hP
  · have : NeZero n := ⟨hnp.ne_zero⟩
    obtain ⟨P, -, hP⟩ := exists_partition_forall_eq hnp hd hμ hF hFe
    exact ⟨P, hP⟩

end Measure

/-- **Partitions of a convex body into convex bodies of equal volume that equalize `d - 1`
functions**. Let `d ≥ 2`, let `n` be a prime power, let `K` be a convex body in `ℝ^d` with interior
points, and let `f j` be `d - 1` real functions that are continuous on the convex bodies in `K` with
interior points. Then `K` is the union of `n` convex bodies `C i` with disjoint interiors and equal
volume such that for every `j` the values `f j (C i)` are equal. This is Theorem 1.3 of P. V. M.
Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*, Israel J.
Math. 200 (2014) (arXiv:1202.5504), for the volume of `K`. -/
theorem exists_convexBodies_equal_volume (hn : IsPrimePow n) (hd : 2 ≤ d)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    {f : Fin (d - 1) → ConvexBody (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ∀ j, ContinuousOn (f j)
      {C | (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧ C ≤ K}) :
    ∃ C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin d)),
      ⋃ i, (C i : Set (EuclideanSpace ℝ (Fin d))) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set (EuclideanSpace ℝ (Fin d))))
        (interior (C i' : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ i, volume (C i : Set (EuclideanSpace ℝ (Fin d))) =
        volume (K : Set (EuclideanSpace ℝ (Fin d))) / n) ∧
      ∀ j i i', f j (C i) = f j (C i') := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using K.isCompact.measure_lt_top⟩
  have hμ : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hm := K.isClosed.measurableSet
  have hμK : μ (K : Set E)ᶜ = 0 := by simp [μ, Measure.restrict_apply hm.compl]
  have hpos : volume (K : Set E) ≠ 0 := fun h =>
    isOpen_interior.measure_ne_zero volume hK (measure_mono_null interior_subset h)
  have hμ₀ : μ ≠ 0 := Measure.restrict_eq_zero.not.2 hpos
  obtain ⟨P, -, hP⟩ := exists_partition_convexBody_forall_eq hn hd hμ hμ₀ K hμK
    (ConvexConvergence.subset_support_of_absolutelyContinuous K.convex hK (.refl _)) hf
  refine ⟨P.interBody K hμK hμ₀, ?_, fun i i' h => ?_, fun i => ?_, hP⟩
  · simp only [EqualMeasurePartition.coe_interBody, ← inter_iUnion, P.iUnion_cell, inter_univ]
  · exact (P.disjoint_interior h).mono (interior_mono inter_subset_right)
      (interior_mono inter_subset_right)
  · have h := P.measure_cell i
    rw [Measure.restrict_apply (P.isClosed_cell i).measurableSet, Measure.restrict_apply_univ,
      Fintype.card_fin, inter_comm] at h
    exact h

/-- **Every convex body in the plane has a partition into `n` convex bodies of equal area and equal
perimeter** if `n` is a prime power. This is the result announced in the abstract of P. V. M.
Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*, Israel J.
Math. 200 (2014) (arXiv:1202.5504), for every convex body instead of a polygon. -/
theorem exists_convexBodies_equal_area_perimeter (hn : IsPrimePow n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      ⋃ i, (C i : Set (EuclideanSpace ℝ (Fin 2))) = K ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set (EuclideanSpace ℝ (Fin 2))))
        (interior (C i' : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ i, volume (C i : Set (EuclideanSpace ℝ (Fin 2))) =
        volume (K : Set (EuclideanSpace ℝ (Fin 2))) / n) ∧
      ∀ i i', surfaceArea (C i : Set (EuclideanSpace ℝ (Fin 2))) =
        surfaceArea (C i' : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := exists_convexBodies_equal_volume hn le_rfl K hK
    (f := fun _ C => (surfaceArea (C : Set (EuclideanSpace ℝ (Fin 2)))).toReal) fun _ =>
      ConvexSurfaceArea.continuousOn_toReal_surfaceArea_convexBody.mono fun _ h => h.1
  exact ⟨C, h₁, h₂, h₃, fun i i' =>
    (ENNReal.toReal_eq_toReal_iff' (ConvexSurfaceArea.surfaceArea_ne_top (C i).convex
      (C i).isBounded) (ConvexSurfaceArea.surfaceArea_ne_top (C i').convex (C i').isBounded)).1
      (h₄ 0 i i')⟩

/-- **Every convex polygon has a partition into `n` convex pieces of equal area and equal
perimeter** if `n` is a prime power. The polygon is the convex hull of a finite set of points and
has interior points. This is the abstract of P. V. M. Blagojević and G. M. Ziegler, *Convex
equipartitions via equivariant obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504). -/
theorem exists_convexBodies_equal_area_perimeter_polygon (hn : IsPrimePow n)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s.Finite)
    (hi : (interior (convexHull ℝ s)).Nonempty) :
    ∃ C : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      ⋃ i, (C i : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ s ∧
      (Pairwise fun i i' => Disjoint (interior (C i : Set (EuclideanSpace ℝ (Fin 2))))
        (interior (C i' : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ i, volume (C i : Set (EuclideanSpace ℝ (Fin 2))) = volume (convexHull ℝ s) / n) ∧
      ∀ i i', surfaceArea (C i : Set (EuclideanSpace ℝ (Fin 2))) =
        surfaceArea (C i' : Set (EuclideanSpace ℝ (Fin 2))) :=
  exists_convexBodies_equal_area_perimeter hn
    ⟨convexHull ℝ s, convex_convexHull ℝ s, hs.isCompact_convexHull ℝ,
      hi.mono interior_subset⟩ hi

end TopComb.ConvexEquipartitions
