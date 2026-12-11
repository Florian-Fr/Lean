module

public import TopComb.PLMfd.Geometric

@[expose] public section

/-!
# PL spheres

## Main results

* `TopComb.isCompactPolyhedron_frontier_unitCube`: the boundary of the cube is a compact polyhedron.
* `TopComb.isPLSphere_frontier_of_mem_interior`: the frontier of a cell in `ℝ^(n+1)` with an
  interior point is a PL `n`-sphere.

## Route

A cell `Q` with an interior point is the image of the cube under a PL map `φ`, injective on the
cube, that matches interiors (`isPLBall_of_mem_interior`). Both sets are closed, so `φ` carries
`frontier = closure \ interior` of the cube onto that of `Q`, and `PLEquiv.ofInjOn` applies to the
cube's boundary, a finite union of faces of the cube.
-/

noncomputable section

open Set Geometry TauCeti PreAbstractSimplicialComplex TopComb

namespace TopComb

/-- The boundary of the cube: points of the cube with a coordinate equal to `0` or `1`. -/
theorem frontier_unitCube (k : ℕ) :
    frontier (unitCube k) = {x | x ∈ unitCube k ∧ ∃ i, x i = 0 ∨ x i = 1} := by
  rw [(isCompact_unitCube k).isClosed.frontier_eq]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq]
  rw [interior_unitCube]
  simp only [mem_pi, mem_univ, mem_Ioo, true_implies, not_forall]
  constructor
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, i, ?_⟩
    have h0 := hx.1 i
    have h1 := hx.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    by_contra h
    push Not at h
    exact hi ⟨lt_of_le_of_ne h0 (Ne.symm h.1), lt_of_le_of_ne h1 h.2⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, i, fun h => ?_⟩
    rcases hi with hi | hi <;> linarith [h.1, h.2]

/-- A face of the cube: the points of the cube with `x i = b`. -/
theorem unitCube_inter_eq_Icc (k : ℕ) (i : Fin k) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    {x | x ∈ unitCube k ∧ x i = b} =
      Icc (Function.update (0 : Fin k → ℝ) i b) (Function.update (1 : Fin k → ℝ) i b) := by
  ext x
  simp only [mem_ofPred_eq, unitCube, mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨⟨h0, h1⟩, hi⟩
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · simpa [Function.update_of_ne hj] using h0 j
    · simp [hi]
    · simpa [Function.update_of_ne hj] using h1 j
  · rintro ⟨h0, h1⟩
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using (h0 j).trans' (by simp [hb0])
      · simpa [Function.update_of_ne hj] using h0 j
    · rcases eq_or_ne j i with rfl | hj
      · have := h1 j
        simp only [Function.update_self] at this
        simpa using this.trans hb1
      · simpa [Function.update_of_ne hj] using h1 j
    · exact le_antisymm (by simpa using h1 i) (by simpa using h0 i)

/-- The boundary of the cube is a compact polyhedron. -/
theorem isCompactPolyhedron_frontier_unitCube (k : ℕ) :
    IsCompactPolyhedron (frontier (unitCube k)) := by
  have : frontier (unitCube k) = ⋃ p : Fin k × Bool,
      {x | x ∈ unitCube k ∧ x p.1 = if p.2 then 1 else 0} := by
    rw [frontier_unitCube]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Prod.exists, Bool.exists_bool, Bool.false_eq_true,
      ↓reduceIte]
    constructor
    · rintro ⟨hx, i, hi | hi⟩
      · exact ⟨i, Or.inl ⟨hx, hi⟩⟩
      · exact ⟨i, Or.inr ⟨hx, hi⟩⟩
    · rintro ⟨i, ⟨hx, hi⟩ | ⟨hx, hi⟩⟩
      · exact ⟨hx, i, Or.inl hi⟩
      · exact ⟨hx, i, Or.inr hi⟩
  rw [this]
  refine IsCompactPolyhedron.iUnion fun p => ?_
  have hb : (0 : ℝ) ≤ (if p.2 then 1 else 0) ∧ (if p.2 then (1 : ℝ) else 0) ≤ 1 := by
    cases p.2 <;> simp
  rw [unitCube_inter_eq_Icc k p.1 _ hb.1 hb.2]
  refine IsConvexCell.isCompactPolyhedron ⟨?_, isCompact_Icc⟩
  rw [← pi_univ_Icc]
  exact isConvexPolyhedron_pi_Icc _ _

/-- **The frontier of a cell in `ℝ^(n+1)` with an interior point is a PL `n`-sphere.** -/
theorem isPLSphere_frontier_of_mem_interior {n : ℕ} {Q : Set (Fin (n + 1) → ℝ)} (hQ : IsConvexCell Q)
    {c : Fin (n + 1) → ℝ} (hc : c ∈ interior Q) : IsPLSphere n (frontier Q) := by
  obtain ⟨φ, hφ, hinj, him, hint⟩ := isPLBall_of_mem_interior hQ hc
  have hfr : φ '' frontier (unitCube (n + 1)) = frontier Q := by
    rw [(isCompact_unitCube (n + 1)).isClosed.frontier_eq, hQ.2.isClosed.frontier_eq,
      hinj.image_sdiff_subset interior_subset, him, hint]
  have hsub : frontier (unitCube (n + 1)) ⊆ unitCube (n + 1) :=
    (isCompact_unitCube (n + 1)).isClosed.frontier_subset
  exact ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_frontier_unitCube (n + 1))
    (hφ.isPLOn.mono hsub) (hinj.mono hsub) hfr⟩

/-! ### The standard simplex in `ℝ^m` and its frontier -/

/-- The standard `m`-simplex `{t ≥ 0, ∑ t ≤ 1}` in `ℝ^m`. -/
def stdSimplexLE (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

theorem isCell_stdSimplexLE (m : ℕ) : IsConvexCell (stdSimplexLE m) := by
  let g : Option (Fin m) → ((Fin m → ℝ) →ᴬ[ℝ] ℝ) := fun j => match j with
    | none =>
      (∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).toContinuousAffineMap
        - ContinuousAffineMap.const ℝ (Fin m → ℝ) (1 : ℝ)
    | some i =>
      -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).toContinuousAffineMap
  have hS : stdSimplexLE m = {t | ∀ j, g j t ≤ 0} := by
    ext t
    simp only [stdSimplexLE, mem_ofPred_eq, Option.forall, g]
    simp [and_comm]
  have hpoly : IsConvexPolyhedron (stdSimplexLE m) := hS ▸ isConvexPolyhedron_setOf_forall g
  refine ⟨hpoly, (isCompact_unitCube m).of_isClosed_subset hpoly.isClosed fun t ht => ?_⟩
  refine ⟨fun i => ht.1 i, fun i => ?_⟩
  calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    _ ≤ 1 := ht.2

/-- The interior of the standard simplex. -/
theorem interior_stdSimplexLE (m : ℕ) (hm : 0 < m) :
    interior (stdSimplexLE m) = {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
    have hmem : ∀ v : Fin m → ℝ, ‖v‖ < ε → t + v ∈ stdSimplexLE m := fun v hv =>
      hball (by simpa [dist_eq_norm] using hv)
    have hnorm : ∀ (i : Fin m) (a : ℝ), |a| < ε → ‖(Pi.single i a : Fin m → ℝ)‖ < ε :=
      fun i a ha => by rwa [Pi.norm_single, Real.norm_eq_abs]
    have hε1 : |-(ε / 2)| < ε := by
      rw [abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hε2 : |ε / 2| < ε := by
      rw [abs_of_pos (half_pos hε)]
      linarith
    refine ⟨fun i => ?_, ?_⟩
    · have h := (hmem _ (hnorm i (-(ε / 2)) hε1)).1 i
      simp only [Pi.add_apply, Pi.single_eq_same] at h
      linarith
    · have h := (hmem _ (hnorm ⟨0, hm⟩ (ε / 2) hε2)).2
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at h
      simp only [Finset.mem_univ, ↓reduceIte] at h
      linarith
  · refine interior_maximal (fun t ht => ⟨fun i => (ht.1 i).le, ht.2.le⟩) ?_
    have h1 : IsOpen {t : Fin m → ℝ | ∀ i, 0 < t i} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_apply i : Continuous fun t : Fin m → ℝ => t i)
    have h2 : IsOpen {t : Fin m → ℝ | ∑ i, t i < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ =>
        (continuous_apply i : Continuous fun t : Fin m → ℝ => t i)) continuous_const
    exact h1.inter h2

theorem frontier_stdSimplexLE (m : ℕ) (hm : 0 < m) :
    frontier (stdSimplexLE m) =
      {t | t ∈ stdSimplexLE m ∧ ((∃ i, t i = 0) ∨ ∑ i, t i = 1)} := by
  rw [(isCell_stdSimplexLE m).2.isClosed.frontier_eq, interior_stdSimplexLE m hm]
  ext t
  simp only [mem_sdiff, mem_ofPred_eq, not_and_or, not_forall, not_lt]
  constructor
  · rintro ⟨ht, ⟨i, hi⟩ | h⟩
    · exact ⟨ht, Or.inl ⟨i, le_antisymm hi (ht.1 i)⟩⟩
    · exact ⟨ht, Or.inr (le_antisymm ht.2 h)⟩
  · rintro ⟨ht, ⟨i, hi⟩ | h⟩
    · exact ⟨ht, Or.inl ⟨i, hi.le⟩⟩
    · exact ⟨ht, Or.inr h.ge⟩

theorem mem_interior_stdSimplexLE (m : ℕ) (hm : 0 < m) :
    (fun _ : Fin m => (1 : ℝ) / (m + 1)) ∈ interior (stdSimplexLE m) := by
  rw [interior_stdSimplexLE m hm]
  refine ⟨fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-- The boundary of the standard simplex is a PL sphere. -/
theorem isPLSphere_frontier_stdSimplexLE (n : ℕ) :
    IsPLSphere n (frontier (stdSimplexLE (n + 1))) :=
  isPLSphere_frontier_of_mem_interior (isCell_stdSimplexLE _)
    (mem_interior_stdSimplexLE _ (Nat.succ_pos n))

/-! ### Simplex boundaries and combinatorial spheres -/

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (v : Fin (n + 2) ↪ ι)

/-- The affine map from `ℝ^(n+1)` onto the affine span of the coordinate vectors `v 0, …, v (n+1)`,
`t ↦ (1 - ∑ t) e_{v 0} + ∑ⱼ tⱼ e_{v (j+1)}`. -/
def simplexChart : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
  (∑ j : Fin (n + 1),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).smulRight
    ((Pi.single (v j.succ) (1 : ℝ) : ι → ℝ) - Pi.single (v 0) 1)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin (n + 1) → ℝ) (Pi.single (v 0) (1 : ℝ) : ι → ℝ)

omit [Fintype ι] in
theorem simplexChart_apply (t : Fin (n + 1) → ℝ) (i : ι) :
    simplexChart v t i = ∑ j, t j * ((Pi.single (v j.succ) (1 : ℝ) : ι → ℝ) i -
      (Pi.single (v 0) (1 : ℝ) : ι → ℝ) i) + (Pi.single (v 0) (1 : ℝ) : ι → ℝ) i := by
  simp [simplexChart, Finset.sum_apply]

omit [Fintype ι] in
theorem simplexChart_apply_zero (t : Fin (n + 1) → ℝ) :
    simplexChart v t (v 0) = 1 - ∑ j, t j := by
  rw [simplexChart_apply]
  simp
  ring

omit [Fintype ι] in
theorem simplexChart_apply_succ (t : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    simplexChart v t (v k.succ) = t k := by
  rw [simplexChart_apply]
  have h0 : (Pi.single (v 0) (1 : ℝ) : ι → ℝ) (v k.succ) = 0 :=
    Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero k (v.injective h)) _
  have hj : ∀ j : Fin (n + 1), (Pi.single (v j.succ) (1 : ℝ) : ι → ℝ) (v k.succ) =
      if j = k then 1 else 0 := fun j => by
    rw [Pi.single_apply]
    by_cases hjk : j = k
    · simp [hjk]
    · rw [ite_eq_right fun h => hjk (Fin.succ_injective _ (v.injective h)).symm,
        ite_eq_right hjk]
  simp [hj]

omit [Fintype ι] in
theorem simplexChart_apply_of_notMem (t : Fin (n + 1) → ℝ) {i : ι} (hi : i ∉ range v) :
    simplexChart v t i = 0 := by
  rw [simplexChart_apply]
  have h : ∀ j, (Pi.single (v j) (1 : ℝ) : ι → ℝ) i = 0 := fun j =>
    Pi.single_eq_of_ne (fun h => hi ⟨j, h.symm⟩) _
  simp [h]

omit [DecidableEq ι] in
/-- The sum of the coordinates over `ι` is the sum over the vertices `v j`. -/
theorem sum_eq_sum_fin {z : ι → ℝ} (hz : ∀ i ∉ range v, z i = 0) :
    ∑ i, z i = z (v 0) + ∑ k : Fin (n + 1), z (v k.succ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map v)) fun i _ hi =>
    hz i fun ⟨j, hj⟩ => hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩), Finset.sum_map,
    Fin.sum_univ_succ]

omit [Fintype ι] in
theorem injective_simplexChart : Function.Injective (simplexChart v) := fun t t' h => by
  funext k
  rw [← simplexChart_apply_succ v t k, ← simplexChart_apply_succ v t' k, h]

/-- The chart carries the boundary of the standard simplex onto the coordinate image of the
boundary of the simplex on `v 0, …, v (n+1)`. -/
theorem image_simplexChart_frontier :
    simplexChart v '' frontier (stdSimplexLE (n + 1)) =
      realizedCoords (simplexBoundary (Finset.univ.map v)) := by
  rw [frontier_stdSimplexLE _ (Nat.succ_pos n)]
  ext z
  rw [mem_realizedCoords_iff, mem_simplexBoundary]
  constructor
  · rintro ⟨t, ⟨⟨ht0, ht1⟩, hbd⟩, rfl⟩
    have hoff : ∀ i ∉ range v, simplexChart v t i = 0 := fun i hi =>
      simplexChart_apply_of_notMem v t hi
    have hnn : ∀ i, 0 ≤ simplexChart v t i := by
      intro i
      by_cases hi : i ∈ range v
      · obtain ⟨j, rfl⟩ := hi
        cases j using Fin.cases with
        | zero => rw [simplexChart_apply_zero]; linarith
        | succ k => rw [simplexChart_apply_succ]; exact ht0 k
      · rw [hoff i hi]
    have hsum : ∑ i, simplexChart v t i = 1 := by
      rw [sum_eq_sum_fin v hoff, simplexChart_apply_zero]
      simp only [simplexChart_apply_succ]
      ring
    refine ⟨hnn, hsum, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      simp only [Finset.mem_univ, not_not, true_implies] at hemp
      simp [hemp] at hsum
    · refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun heq => ?_⟩
      · by_contra hiV
        exact (Finset.mem_filter.1 hi).2 (hoff i fun ⟨j, hj⟩ =>
          hiV (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩))
      · have hmem : ∀ j, v j ∈ Finset.univ.filter fun i => simplexChart v t i ≠ 0 := fun j =>
          heq ▸ Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
        rcases hbd with ⟨k, hk⟩ | h1
        · have := (Finset.mem_filter.1 (hmem k.succ)).2
          rw [simplexChart_apply_succ, hk] at this
          exact this rfl
        · have := (Finset.mem_filter.1 (hmem 0)).2
          rw [simplexChart_apply_zero, h1, sub_self] at this
          exact this rfl
  · rintro ⟨hnn, hsum, -, hsub⟩
    have hoff : ∀ i ∉ range v, z i = 0 := fun i hi => by
      by_contra hz
      have := Finset.ssubset_iff_subset_ne.1 hsub |>.1
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hz⟩)
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 this
      exact hi ⟨j, hj⟩
    have hsum' := (sum_eq_sum_fin v hoff).symm.trans hsum
    refine ⟨fun k => z (v k.succ), ⟨⟨fun k => hnn _, ?_⟩, ?_⟩, ?_⟩
    · linarith [hnn (v 0)]
    · obtain ⟨y, hyV, hyz⟩ := Finset.exists_of_ssubset hsub
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hyV
      have hzj : z (v j) = 0 := by
        by_contra h
        exact hyz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      cases j using Fin.cases with
      | zero => exact Or.inr (by linarith)
      | succ k => exact Or.inl ⟨k, hzj⟩
    · funext i
      by_cases hi : i ∈ range v
      · obtain ⟨j, rfl⟩ := hi
        cases j using Fin.cases with
        | zero => rw [simplexChart_apply_zero]; linarith
        | succ k => rw [simplexChart_apply_succ]
      · rw [simplexChart_apply_of_notMem v _ hi, hoff i hi]

/-- **The boundary of a simplex is a PL sphere** (coordinate model). -/
theorem isPLSphere_realizedCoords_simplexBoundary {V : Finset ι} (hV : V.card = n + 2) :
    IsPLSphere n (realizedCoords (simplexBoundary V)) := by
  let v : Fin (n + 2) ↪ ι :=
    ⟨fun j => (V.equivFin.symm (Fin.cast hV.symm j) : ι), fun j j' h =>
      Fin.cast_injective _ (V.equivFin.symm.injective (Subtype.ext h))⟩
  have hVv : Finset.univ.map v = V := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      exact (V.equivFin.symm _).2
    · refine Finset.mem_map.2 ⟨Fin.cast hV (V.equivFin ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
      change ((V.equivFin.symm (Fin.cast hV.symm (Fin.cast hV (V.equivFin ⟨x, hx⟩))) : V) : ι) = x
      simp
  obtain ⟨e⟩ := isPLSphere_frontier_stdSimplexLE n
  have hpoly : IsCompactPolyhedron (frontier (stdSimplexLE (n + 1))) :=
    e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  rw [← hVv]
  exact ⟨e.trans (PLEquiv.ofInjOn' hpoly (isPLOn_continuousAffineMap _ _)
    (injective_simplexChart v).injOn (image_simplexChart_frontier v))⟩

end Boundary

/-- **Combinatorial spheres are PL spheres** (on a finite vertex type). -/
theorem isPLSphere_realizedCoords_of_isCombinatorialSphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : PreAbstractSimplicialComplex ι} {n : ℕ} (h : A.IsCombinatorialSphere n) :
    IsPLSphere n (realizedCoords A) := by
  obtain ⟨V, hV, hst⟩ := isCombinatorialSphere_iff.1 h
  obtain ⟨e⟩ := PLHomeomorphic.nonempty_plEquiv hst.plHomeomorphic
  obtain ⟨e₀⟩ := isPLSphere_realizedCoords_simplexBoundary hV
  exact ⟨e₀.trans e.symm⟩

/-- **Combinatorial spheres are PL spheres**: if the abstract complex of a triangulation of `X` is a
combinatorial `n`-sphere, then `X` is a PL `n`-sphere. -/
theorem Triangulates.isPLSphere_of_isCombinatorialSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
    {X : Set E} (hK : Triangulates K X) {n : ℕ}
    (h : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) : IsPLSphere n X := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := hK.nonempty_plEquiv
  rw [← map_vertexComplex, isCombinatorialSphere_map_iff Subtype.val_injective] at h
  obtain ⟨e₀⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere h
  exact ⟨e₀.trans e⟩

end TopComb
