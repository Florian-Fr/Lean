module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TopComb.ManyMeasures.CommonEquipartition
public import TopComb.MassPartition.TestMap

/-!
# Balanced partitions into convex cones, and measures on the sphere

P. Soberón, *Balanced convex partitions of measures in `ℝ^d`*, Mathematika 58 (2012), 71–76
(arXiv:1010.6191), proves that `d` measures on `ℝ^d` with the total mass `k` have a common partition
into `k` convex parts of measure `1`. The theorem for all fractions is
`exists_isConvexPartition_forall_measure_eq`. This file has the form of the paper and its corollary
for the sphere.

* `exists_isConvexPartition_measure_eq_one`: **Theorem 1**;
* `exists_properCone_partition`: for `d` finite measures with densities on `ℝ^(d+1)` there is a
  partition of the space into `k` closed convex cones with apex `0`, all with the fraction `1 / k`
  of every measure;
* `exists_properCone_partition_sphere`: the statement for measures on the unit sphere with a density
  with respect to the surface measure;
* `exists_properCone_partition_sphere_eq_one`: **Corollary 1**, for the total mass `k`.

The corollary is proved by approximation, as proposed in the paper: the given measures and the
volume of a small ball around the origin have a common convex equipartition. Every two parts are
separated by a hyperplane that meets the ball. If the radius of the ball converges to `0`, then
these hyperplanes converge, for a subsequence, to hyperplanes through the origin.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Module
open scoped Topology RealInnerProductSpace ENNReal

namespace TopComb.ManyMeasures

variable {d k : ℕ}

/-- **Balanced convex partitions** (P. Soberón, *Balanced convex partitions of measures in `ℝ^d`*,
Mathematika 58 (2012), 71–76, arXiv:1010.6191, Theorem 1): if `d ≥ 1` finite measures on `ℝ^d` with
densities have the total mass `k ≥ 1`, then there is a partition of `ℝ^d` into `k` closed convex
sets with disjoint interiors that have measure `1` for every one of the measures. A bounded support
and positive measure of the open subsets of the support are not needed. -/
theorem exists_isConvexPartition_measure_eq_one (hd : 1 ≤ d) (hk : 1 ≤ k)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) (hμ : ∀ j, μ j ≪ volume)
    (hμk : ∀ j, μ j univ = k) :
    ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧ ∀ i j, μ j (C i) = 1 := by
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j => ⟨by simp [hμk]⟩
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_forall_measure_eq hd hk (by simp) μ hμ
  refine ⟨C, hC, fun i j => ?_⟩
  rw [h, hμk]
  exact ENNReal.div_self (by simp; omega) (ENNReal.natCast_ne_top k)

section Separation

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two parts of a convex partition are separated by a hyperplane with a unit normal. -/
theorem IsConvexPartition.exists_norm_eq_one_separation {C : ι → Set E} (hC : IsConvexPartition C)
    {i j : ι} (hij : i ≠ j) : ∃ u : E, ‖u‖ = 1 ∧ ∃ t : ℝ,
      (∀ y ∈ C i, t ≤ ⟪u, y⟫) ∧ ∀ y ∈ C j, ⟪u, y⟫ ≤ t := by
  obtain ⟨f, t, h₁, h₂⟩ := geometric_hahn_banach_open_open (hC.convex j).interior
    isOpen_interior (hC.convex i).interior isOpen_interior (hC.disjoint_interior hij.symm)
  obtain ⟨y, hy⟩ := hC.interior_nonempty j
  obtain ⟨z, hz⟩ := hC.interior_nonempty i
  have hcl (l : ι) : C l ⊆ closure (interior (C l)) := by
    rw [(hC.convex l).closure_interior_eq_closure_of_nonempty_interior (hC.interior_nonempty l)]
    exact subset_closure
  let a := (InnerProductSpace.toDual ℝ E).symm f
  have hf (y : E) : ⟪a, y⟫ = f y := by simp [a]
  have ha : a ≠ 0 := fun h => by
    have hy' := h₁ y hy
    have hz' := h₂ z hz
    rw [← hf, h, inner_zero_left] at hy' hz'
    exact lt_asymm hy' hz'
  have ha' : 0 < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ha)
  have ha1 : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  refine ⟨‖a‖⁻¹ • a, ha1, ‖a‖⁻¹ * t, fun y hy => ?_, fun y hy => ?_⟩
  · rw [real_inner_smul_left, hf]
    have : t ≤ f y := closure_minimal (fun p hp => (h₂ p hp).le)
      (isClosed_Ici.preimage f.continuous) (hcl i hy)
    gcongr
  · rw [real_inner_smul_left, hf]
    have : f y ≤ t := closure_minimal (fun p hp => (h₁ p hp).le)
      (isClosed_Iic.preimage f.continuous) (hcl j hy)
    gcongr

/-- The closed convex cone of the points on the positive side of the hyperplanes with the normals
`U i j` and on the negative side of the hyperplanes with the normals `U j i`, for `j ≠ i`. -/
def separationCone (U : ι → ι → E) (i : ι) : ProperCone ℝ E where
  carrier := {y | ∀ j, j ≠ i → 0 ≤ ⟪U i j, y⟫ ∧ ⟪U j i, y⟫ ≤ 0}
  add_mem' {x y} hx hy j hj := by
    rw [inner_add_right, inner_add_right]
    exact ⟨add_nonneg (hx j hj).1 (hy j hj).1, add_nonpos (hx j hj).2 (hy j hj).2⟩
  zero_mem' j _ := by simp
  smul_mem' c x hx j hj := by
    have h (u : E) : ⟪u, c • x⟫ = (c : ℝ) * ⟪u, x⟫ := real_inner_smul_right _ _ _
    rw [h, h]
    exact ⟨mul_nonneg c.2 (hx j hj).1, mul_nonpos_of_nonneg_of_nonpos c.2 (hx j hj).2⟩
  isClosed' := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const)

omit [CompleteSpace E] in
theorem mem_separationCone {U : ι → ι → E} {i : ι} {y : E} :
    y ∈ separationCone U i ↔ ∀ j, j ≠ i → 0 ≤ ⟪U i j, y⟫ ∧ ⟪U j i, y⟫ ≤ 0 := Iff.rfl

end Separation

local notation "𝔼" => EuclideanSpace ℝ (Fin (d + 1))

/-- **Balanced partitions into convex cones**: `d` finite measures on `ℝ^(d+1)` with densities have,
for every `k ≥ 1`, a common equipartition into `k` closed convex cones with apex at the origin. The
cones cover the space and have pairwise disjoint interiors. -/
theorem exists_properCone_partition (hk : 1 ≤ k) (ν : Fin d → Measure 𝔼)
    [∀ j, IsFiniteMeasure (ν j)] (hν : ∀ j, ν j ≪ volume) :
    ∃ K : Fin k → ProperCone ℝ 𝔼, ⋃ i, (K i : Set 𝔼) = univ ∧
      (Pairwise fun i j => Disjoint (interior (K i : Set 𝔼)) (interior (K j : Set 𝔼))) ∧
      ∀ i j, ν j (K i : Set 𝔼) = ν j univ / k := by
  -- equipartitions of the measures and of the volume of a small ball
  have h1 : ∀ n : ℕ, ∃ C : Fin k → Set 𝔼, IsConvexPartition C ∧
      (∀ i, ∃ x ∈ C i, ‖x‖ < 1 / ((n : ℝ) + 1)) ∧ ∀ i j, ν j (C i) = ν j univ / k := fun n => by
    set B : Set 𝔼 := ball 0 (1 / ((n : ℝ) + 1))
    have hB : 0 < volume B := measure_ball_pos _ _ (by positivity)
    let ν' : Fin (d + 1) → Measure 𝔼 := Fin.cons (volume.restrict B) ν
    have hfin : ∀ j, IsFiniteMeasure (ν' j) :=
      Fin.cases (show IsFiniteMeasure (volume.restrict B) from
        ⟨by simpa [B] using measure_ball_lt_top⟩) fun j => inferInstanceAs (IsFiniteMeasure (ν j))
    obtain ⟨C, hC, h⟩ := exists_isConvexPartition_forall_measure_eq (by omega) hk (by simp) ν'
      (Fin.cases Measure.restrict_le_self.absolutelyContinuous hν)
    refine ⟨C, hC, fun i => ?_, fun i j => h i j.succ⟩
    have h0 : volume.restrict B (C i) ≠ 0 := by
      have := h i 0
      simp only [ν', Fin.cons_zero, Measure.restrict_apply_univ] at this
      rw [this]
      exact ENNReal.div_ne_zero.2 ⟨hB.ne', ENNReal.natCast_ne_top k⟩
    rw [Measure.restrict_apply (hC.isClosed i).measurableSet] at h0
    obtain ⟨x, hx, hxB⟩ := nonempty_of_measure_ne_zero h0
    exact ⟨x, hx, by simpa [B] using hxB⟩
  choose C hC hx hCν using h1
  -- the separating hyperplanes
  have h2 : ∀ (n : ℕ) (i j : Fin k), ∃ u : 𝔼, ‖u‖ = 1 ∧ ∃ t : ℝ, |t| ≤ 1 / ((n : ℝ) + 1) ∧
      (i ≠ j → (∀ y ∈ C n i, t ≤ ⟪u, y⟫) ∧ ∀ y ∈ C n j, ⟪u, y⟫ ≤ t) := fun n i j => by
    by_cases hij : i = j
    · obtain ⟨u, hu⟩ := exists_norm_eq 𝔼 zero_le_one
      exact ⟨u, hu, 0, by rw [abs_zero]; positivity, fun h => (h hij).elim⟩
    · obtain ⟨u, hu, t, h3, h4⟩ := (hC n).exists_norm_eq_one_separation hij
      refine ⟨u, hu, t, abs_le.2 ⟨?_, ?_⟩, fun _ => ⟨h3, h4⟩⟩
      · obtain ⟨x, hx, hx'⟩ := hx n j
        have := (abs_le.1 (abs_real_inner_le_norm u x)).1
        rw [hu, one_mul] at this
        linarith [h4 x hx]
      · obtain ⟨x, hx, hx'⟩ := hx n i
        have := (abs_le.1 (abs_real_inner_le_norm u x)).2
        rw [hu, one_mul] at this
        linarith [h3 x hx]
  choose u hu t ht hsep using h2
  have hcomp : IsCompact (univ.pi fun _ : Fin k => univ.pi fun _ : Fin k => sphere (0 : 𝔼) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_sphere 0 1
  obtain ⟨U, hU, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := u) fun n i _ j _ => by simp [hu]
  have hU' : ∀ i j, U i j ≠ 0 := fun i j h => by
    simpa [h] using hU i (mem_univ i) j (mem_univ j)
  have hin : ∀ i j y, Tendsto (fun n => ⟪u (φ n) i j, y⟫ - t (φ n) i j) atTop (𝓝 ⟪U i j, y⟫) :=
    fun i j y => by
      have h3 : Tendsto (fun n => t (φ n) i j) atTop (𝓝 0) :=
        (squeeze_zero_norm (f := fun n => t n i j) (fun n => ht n i j)
          tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
      have h4 : Tendsto (fun n => u (φ n) i j) atTop (𝓝 (U i j)) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
      simpa using (h4.inner tendsto_const_nhds).sub h3
  -- almost all points are not on the limits of the hyperplanes
  let G : Set 𝔼 := {y | ∀ i j, ⟪U i j, y⟫ ≠ 0}
  have hG : ∀ᵐ y : 𝔼, y ∈ G := by
    simp only [G, mem_ofPred_eq, ae_all_iff]
    intro i j
    rw [ae_iff]
    simpa using MassPartition.volume_setOf_inner_eq (hU' i j) 0
  have hGd : Dense G := Measure.dense_of_ae hG
  have hiff : ∀ y ∈ G, ∀ i, ∀ᶠ n in atTop, y ∈ C (φ n) i ↔ y ∈ separationCone U i := by
    intro y hy i
    by_cases hyi : y ∈ separationCone U i
    · have h3 : ∀ᶠ n in atTop, ∀ j, j ≠ i → 0 < ⟪u (φ n) i j, y⟫ - t (φ n) i j := by
        refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
        exact (hin i j y).eventually_const_lt ((hyi j hj).1.lt_of_ne (hy i j).symm)
      filter_upwards [h3] with n hn
      refine iff_of_true ?_ hyi
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hC (φ n)).iUnion_eq ▸ mem_univ y)
      by_cases hji : j = i
      · exact hji ▸ hj
      · linarith [hn j hji, (hsep (φ n) i j (Ne.symm hji)).2 y hj]
    · obtain ⟨j, hj, h3⟩ : ∃ j, j ≠ i ∧ (0 ≤ ⟪U i j, y⟫ → 0 < ⟪U j i, y⟫) := by
        simpa [mem_separationCone] using hyi
      rcases lt_or_ge ⟪U i j, y⟫ 0 with h4 | h4
      · filter_upwards [(hin i j y).eventually_lt_const h4] with n hn
        exact iff_of_false (fun h => by linarith [(hsep (φ n) i j hj.symm).1 y h]) hyi
      · filter_upwards [(hin j i y).eventually_const_lt (h3 h4)] with n hn
        exact iff_of_false (fun h => by linarith [(hsep (φ n) j i hj).2 y h]) hyi
  refine ⟨separationCone U, ?_, fun i j hij => ?_, fun i j => ?_⟩
  · have hcl : IsClosed (⋃ i, (separationCone U i : Set 𝔼)) :=
      isClosed_iUnion_of_finite fun i => (separationCone U i).isClosed
    refine (hGd.mono fun y hy => ?_).closure_eq.symm.trans hcl.closure_eq |>.symm
    obtain ⟨n, hn⟩ := (eventually_all.2 (hiff y hy)).exists
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hC (φ n)).iUnion_eq ▸ mem_univ y)
    exact mem_iUnion.2 ⟨i, (hn i).1 hi⟩
  · refine disjoint_iff_inter_eq_empty.2 ?_
    by_contra h
    obtain ⟨y, hy, hyG⟩ := hGd.inter_open_nonempty _ (isOpen_interior.inter isOpen_interior)
      (nonempty_iff_ne_empty.2 h)
    exact hyG i j (le_antisymm ((interior_subset hy.2 : y ∈ separationCone U j) i hij).2
      ((interior_subset hy.1 : y ∈ separationCone U i) j hij.symm).1)
  · have hG' : ∀ᵐ y ∂ν j, y ∈ G := (hν j).ae_le hG
    have h3 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := ν j) atTop
      (separationCone U i).isClosed.measurableSet
      (As := fun n => C (φ n) i) (fun n => ((hC (φ n)).isClosed i).measurableSet)
      (hG'.mono fun y hy => hiff y hy i)
    simp only [hCν] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds

/-! ### Measures on the sphere -/

/-- **Balanced partitions of measures on the sphere**: `d` finite measures on the unit sphere of
`ℝ^(d+1)` with densities with respect to the surface measure have, for every `k ≥ 1`, a common
equipartition into the intersections of the sphere with `k` closed convex cones, which cover the
space and have pairwise disjoint interiors. -/
theorem exists_properCone_partition_sphere (hk : 1 ≤ k) (μ : Fin d → Measure (sphere (0 : 𝔼) 1))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ (volume : Measure 𝔼).toSphere) :
    ∃ K : Fin k → ProperCone ℝ 𝔼, ⋃ i, (K i : Set 𝔼) = univ ∧
      (Pairwise fun i j => Disjoint (interior (K i : Set 𝔼)) (interior (K j : Set 𝔼))) ∧
      ∀ i j, μ j ((↑) ⁻¹' (K i : Set 𝔼)) = μ j univ / k := by
  -- the radial extension of the measures to the unit ball
  let n := finrank ℝ 𝔼 - 1
  let I : Set (Ioi (0 : ℝ)) := Iio ⟨1, mem_Ioi.2 one_pos⟩
  let ρ : Measure (Ioi (0 : ℝ)) := (Measure.volumeIoiPow n).restrict I
  have hρ : ρ univ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    simp [ρ, I, Measure.volumeIoiPow_apply_Iio]
  have hρ0 : ρ univ ≠ 0 := by rw [hρ, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hρt : ρ univ ≠ ∞ := by rw [hρ]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ρ := ⟨hρt.lt_top⟩
  let g : sphere (0 : 𝔼) 1 × Ioi (0 : ℝ) → 𝔼 := fun p => ((homeomorphUnitSphereProd 𝔼).symm p : 𝔼)
  have hgm : Measurable g :=
    measurable_subtype_coe.comp (homeomorphUnitSphereProd 𝔼).symm.measurable
  have hg : ∀ p, g p = p.2.1 • p.1.1 := fun p => rfl
  let ν : Fin d → Measure 𝔼 := fun j => ((μ j).prod ρ).map g
  have hνapp : ∀ j (K : ProperCone ℝ 𝔼), ν j (K : Set 𝔼) = μ j ((↑) ⁻¹' (K : Set 𝔼)) * ρ univ := by
    intro j K
    have h1 : g ⁻¹' (K : Set 𝔼) = ((↑) ⁻¹' (K : Set 𝔼) : Set (sphere (0 : 𝔼) 1)) ×ˢ univ := by
      ext ⟨x, r⟩
      simp only [mem_preimage, hg, mem_prod, mem_univ, and_true, SetLike.mem_coe]
      refine ⟨fun h => ?_, fun h => K.smul_mem h (le_of_lt r.2)⟩
      have h2 := K.smul_mem h (inv_nonneg.2 (le_of_lt r.2))
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt r.2), one_smul] at h2
    rw [Measure.map_apply hgm K.isClosed.measurableSet, h1, Measure.prod_prod]
  have hνuniv : ∀ j, ν j univ = μ j univ * ρ univ := fun j => by
    rw [Measure.map_apply hgm .univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod]
  have hν : ∀ j, ν j ≪ volume := fun j => by
    have h1 : (μ j).prod ρ ≪ (volume : Measure 𝔼).toSphere.prod (Measure.volumeIoiPow n) :=
      (hμ j).prod Measure.restrict_le_self.absolutelyContinuous
    refine (h1.map hgm).trans ?_
    have h2 := (volume : Measure 𝔼).measurePreserving_homeomorphUnitSphereProd.symm
      (homeomorphUnitSphereProd 𝔼).toMeasurableEquiv
    have h3 : Measure.map g ((volume : Measure 𝔼).toSphere.prod (Measure.volumeIoiPow n)) =
        Measure.map (↑) ((volume : Measure 𝔼).comap ((↑) : ({0}ᶜ : Set 𝔼) → 𝔼)) := by
      rw [← h2.map_eq, Measure.map_map measurable_subtype_coe h2.measurable]
      rfl
    rw [h3, map_comap_subtype_coe (measurableSet_singleton _).compl]
    exact Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨K, h1, h2, h3⟩ := exists_properCone_partition hk ν hν
  refine ⟨K, h1, h2, fun i j => ?_⟩
  have h4 := h3 i j
  rw [hνapp, hνuniv, ENNReal.mul_div_right_comm] at h4
  exact (ENNReal.mul_left_inj hρ0 hρt).1 h4

/-- **Balanced partitions of measures on the sphere** (P. Soberón, *Balanced convex partitions of
measures in `ℝ^d`*, Mathematika 58 (2012), 71–76, arXiv:1010.6191, Corollary 1, for the dimension
`d + 1` in place of `d`): if `d ≥ 1` measures on the unit sphere `S^d` with densities have the total
mass `k ≥ 1`, then there is a partition of `ℝ^(d+1)` into `k` closed convex cones with interior
points and disjoint interiors such that every cone has measure `1` for every one of the measures. -/
theorem exists_properCone_partition_sphere_eq_one (hd : 1 ≤ d) (hk : 1 ≤ k)
    (μ : Fin d → Measure (sphere (0 : 𝔼) 1)) (hμ : ∀ j, μ j ≪ (volume : Measure 𝔼).toSphere)
    (hμk : ∀ j, μ j univ = k) :
    ∃ K : Fin k → ProperCone ℝ 𝔼, IsConvexPartition (fun i => (K i : Set 𝔼)) ∧
      ∀ i j, μ j ((↑) ⁻¹' (K i : Set 𝔼)) = 1 := by
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j => ⟨by simp [hμk]⟩
  obtain ⟨K, h1, h2, h3⟩ := exists_properCone_partition_sphere hk μ hμ
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simp; omega
  have h4 : ∀ i j, μ j ((↑) ⁻¹' (K i : Set 𝔼)) = 1 := fun i j => by
    rw [h3, hμk, ENNReal.div_self hk0 (ENNReal.natCast_ne_top k)]
  refine ⟨K, ⟨fun i => (K i).isClosed, fun i => (K i).convex, fun i => ?_, h1, h2⟩, h4⟩
  -- a cone without interior points meets the sphere in a null set
  by_contra hi
  have h5 : volume (K i : Set 𝔼) = 0 := by
    by_contra h
    exact hi (interior_nonempty_of_measure_ne_zero .rfl (K i).convex h)
  have h6 : (volume : Measure 𝔼).toSphere ((↑) ⁻¹' (K i : Set 𝔼)) = 0 := by
    rw [Measure.toSphere_apply' _ (measurable_subtype_coe (K i).isClosed.measurableSet)]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_ h5)
    rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact (K i).smul_mem hx hr.1.le
  simpa [hμ _ h6] using h4 i ⟨0, hd⟩

end TopComb.ManyMeasures
