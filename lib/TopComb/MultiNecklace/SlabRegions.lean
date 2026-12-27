module

public import TopComb.Necklace.JoinModel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Dividing a cube by successive slabs

A point `z` of the `r`-fold deleted join `J r N` of the simplex `Δ_N` and a sequence
`dir 0, …, dir N` of coordinate directions determine a division of the cube `(0, 1)^ι` among `r`
persons: for `v = 0, …, N` a slab `{x | x (dir v) < slabCut dir z v}` is cut off from what is left
of the cube, and it goes to the person `i` with `z i v ≠ 0`. The cut has the position
`min 1 ((N + 1) * ∑ w u)`, where the sum is over the `u ≤ v` with `dir u = dir v`, and `w u` is the
weight of the vertex `u` in `z`. So the slab `v` is empty if `w v = 0`, and as some weight is at
least `1 / (N + 1)`, nothing is left of the cube at the end.

* `slabRegion dir z i`: the part of the person `i`.
* `existsUnique_mem_slabRegion`: every point of the open cube belongs to exactly one person.
* `continuousOn_setIntegral_slabRegion`: for a measure for which the hyperplanes perpendicular to
  the axes are null sets, the integral of a function over `slabRegion dir z i` depends continuously
  on `z`.
* `slabRegion_tupAct`: permuting the persons permutes the parts.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open TopComb.Necklace (joinWeights joinWeights_tupAct join_support_unique)

namespace TopComb.MultiNecklace

/-- The open unit cube `(0, 1)^ι`. -/
def openCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 < x i ∧ x i < 1}

variable {ι : Type*} {r N : ℕ} (dir : Fin (N + 1) → ι)

open Classical in
/-- The position of the cut with the number `v`, which is perpendicular to the direction `dir v`. -/
def slabCut (z : Fin r → Fin (N + 1) → ℝ) (v : Fin (N + 1)) : ℝ :=
  min 1 ((N + 1) * ∑ u with u ≤ v ∧ dir u = dir v, joinWeights z u)

/-- The slab with the number `v` is the first one that contains `x`. -/
def IsFirstSlab (z : Fin r → Fin (N + 1) → ℝ) (x : ι → ℝ) (v : Fin (N + 1)) : Prop :=
  x (dir v) < slabCut dir z v ∧ ∀ u < v, slabCut dir z u ≤ x (dir u)

/-- The part of the person `i`: the points whose first slab belongs to `i`. -/
def slabRegion (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) : Set (ι → ℝ) :=
  {x | ∃ v, z i v ≠ 0 ∧ IsFirstSlab dir z x v}

variable {dir}

theorem slabCut_le_one (z : Fin r → Fin (N + 1) → ℝ) (v : Fin (N + 1)) : slabCut dir z v ≤ 1 :=
  min_le_left _ _

theorem slabCut_nonneg {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) (v : Fin (N + 1)) :
    0 ≤ slabCut dir z v := by
  have h : ∀ u, 0 ≤ joinWeights z u := fun u => Finset.sum_nonneg fun i _ => hz.1 i u
  exact le_min zero_le_one (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => h u))

theorem continuous_slabCut (v : Fin (N + 1)) :
    Continuous fun z : Fin r → Fin (N + 1) → ℝ => slabCut dir z v := by
  unfold slabCut joinWeights
  fun_prop

theorem slabCut_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (N + 1) → ℝ) :
    slabCut dir (tupAct π z) = slabCut dir z := by
  funext v
  simp only [slabCut, joinWeights_tupAct]

/-- One of the cuts is at the end of the unit interval. -/
theorem exists_slabCut_eq_one {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) :
    ∃ v, slabCut dir z v = 1 := by
  classical
  have h0 : ∀ u, 0 ≤ joinWeights z u := fun u => Finset.sum_nonneg fun i _ => hz.1 i u
  have h1 : ∑ v, joinWeights z v = 1 := by
    rw [← hz.2.1]
    exact Finset.sum_comm
  obtain ⟨v, hv⟩ : ∃ v, 1 ≤ ((N : ℝ) + 1) * joinWeights z v := by
    by_contra! h
    have h2 : ∑ v, ((N : ℝ) + 1) * joinWeights z v < ∑ _v : Fin (N + 1), (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => h v
    rw [← Finset.mul_sum, h1] at h2
    simp at h2
  refine ⟨v, min_eq_left (hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  exact Finset.single_le_sum (f := joinWeights z) (fun u _ => h0 u) (by simp)

/-- A slab of weight `0` contains only points of the preceding slabs. -/
theorem slabCut_le_of_joinWeights_eq_zero {z : Fin r → Fin (N + 1) → ℝ} {v : Fin (N + 1)}
    (hv : joinWeights z v = 0) {x : ι → ℝ} (h0 : 0 ≤ x (dir v))
    (hx : ∀ u < v, slabCut dir z u ≤ x (dir u)) : slabCut dir z v ≤ x (dir v) := by
  classical
  rcases (Finset.univ.filter fun u => u < v ∧ dir u = dir v).eq_empty_or_nonempty with h | h
  · have h1 : (Finset.univ.filter fun u => u ≤ v ∧ dir u = dir v) = {v} := by
      ext u
      have h2 := Finset.ext_iff.1 h u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, Finset.mem_singleton] at h2 ⊢
      refine ⟨fun h3 => ?_, fun h3 => by simp [h3]⟩
      by_contra hne
      exact h2 (lt_of_le_of_ne h3.1 hne) h3.2
    rw [slabCut, h1, Finset.sum_singleton, hv, mul_zero]
    exact (min_le_right _ _).trans h0
  · set w := (Finset.univ.filter fun u => u < v ∧ dir u = dir v).max' h with hw
    have hwm := Finset.max'_mem _ h
    rw [← hw] at hwm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwm
    have h1 : (Finset.univ.filter fun u => u ≤ v ∧ dir u = dir v) =
        insert v (Finset.univ.filter fun u => u ≤ w ∧ dir u = dir w) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hwm.2]
      constructor
      · rintro ⟨h2, h3⟩
        rcases h2.eq_or_lt with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨Finset.le_max' _ u (by simp [h2, h3]), h3⟩
      · rintro (rfl | h2)
        · exact ⟨le_rfl, rfl⟩
        · exact ⟨h2.1.trans hwm.1.le, h2.2⟩
    have h2 : slabCut dir z v = slabCut dir z w := by
      rw [slabCut, h1, Finset.sum_insert (by simp [hwm.1.not_ge]), hv, zero_add]
      rfl
    rw [h2, ← hwm.2]
    exact hx w hwm.1

theorem IsFirstSlab.eq {z : Fin r → Fin (N + 1) → ℝ} {x : ι → ℝ} {v v' : Fin (N + 1)}
    (h : IsFirstSlab dir z x v) (h' : IsFirstSlab dir z x v') : v = v' := by
  rcases lt_trichotomy v v' with hv | hv | hv
  · exact absurd h.1 (h'.2 v hv).not_gt
  · exact hv
  · exact absurd h'.1 (h.2 v' hv).not_gt

theorem exists_isFirstSlab {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) {x : ι → ℝ}
    (hx : x ∈ openCube ι) : ∃ v, IsFirstSlab dir z x v := by
  obtain ⟨w, hw⟩ := exists_slabCut_eq_one (dir := dir) hz
  obtain ⟨v, hv, hmin⟩ := wellFounded_lt.has_min {v | x (dir v) < slabCut dir z v}
    ⟨w, by rw [mem_ofPred_eq, hw]; exact (hx _).2⟩
  exact ⟨v, hv, fun u hu => not_lt.1 fun h => hmin u h hu⟩

/-- The parts of different persons are disjoint. -/
theorem eq_of_mem_slabRegion {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) {x : ι → ℝ}
    {i j : Fin r} (hi : x ∈ slabRegion dir z i) (hj : x ∈ slabRegion dir z j) : i = j := by
  obtain ⟨v, hv, hfv⟩ := hi
  obtain ⟨w, hw, hfw⟩ := hj
  obtain rfl := hfv.eq hfw
  exact join_support_unique hz hv hw

theorem exists_ne_zero_of_isFirstSlab {z : Fin r → Fin (N + 1) → ℝ} {x : ι → ℝ}
    (hx : x ∈ openCube ι) {v : Fin (N + 1)} (hv : IsFirstSlab dir z x v) : ∃ i, z i v ≠ 0 := by
  by_contra! h
  exact absurd hv.1 (slabCut_le_of_joinWeights_eq_zero (Finset.sum_eq_zero fun i _ => h i)
    (hx _).1.le hv.2).not_gt

/-- Every point of the open cube belongs to the part of some person. -/
theorem exists_mem_slabRegion {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) {x : ι → ℝ}
    (hx : x ∈ openCube ι) : ∃ i, x ∈ slabRegion dir z i := by
  obtain ⟨v, hv⟩ := exists_isFirstSlab (dir := dir) hz hx
  obtain ⟨i, hi⟩ := exists_ne_zero_of_isFirstSlab hx hv
  exact ⟨i, v, hi, hv⟩

/-- Every point of the open cube belongs to the part of exactly one person. -/
theorem existsUnique_mem_slabRegion {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) {x : ι → ℝ}
    (hx : x ∈ openCube ι) : ∃! i, x ∈ slabRegion dir z i := by
  obtain ⟨i, hi⟩ := exists_mem_slabRegion (dir := dir) hz hx
  exact ⟨i, hi, fun j hj => eq_of_mem_slabRegion hz hj hi⟩

theorem slabRegion_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) :
    slabRegion dir (tupAct π z) i = slabRegion dir z (π.symm i) := by
  simp only [slabRegion, IsFirstSlab, slabCut_tupAct]
  rfl

theorem measurableSet_slabRegion (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) :
    MeasurableSet (slabRegion dir z i) := by
  have h : slabRegion dir z i = ⋃ v, {x | z i v ≠ 0} ∩ ({x | x (dir v) < slabCut dir z v} ∩
      ⋂ u, ⋂ _ : u < v, {x | slabCut dir z u ≤ x (dir u)}) := by
    ext x
    simp [slabRegion, IsFirstSlab]
  rw [h]
  refine MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter ((measurableSet_lt
    (measurable_pi_apply _) measurable_const).inter (MeasurableSet.iInter fun u =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _)))

/-- For a point `x` that is not on a cut of the division `z₀`, the person who gets `x` does not
change near `z₀`. -/
theorem eventually_mem_slabRegion_iff {z₀ : Fin r → Fin (N + 1) → ℝ} (hz₀ : z₀ ∈ J r N)
    {x : ι → ℝ} (hx : x ∈ openCube ι) (hne : ∀ v, x (dir v) ≠ slabCut dir z₀ v) (i : Fin r) :
    ∀ᶠ z in 𝓝[J r N] z₀, (x ∈ slabRegion dir z i ↔ x ∈ slabRegion dir z₀ i) := by
  obtain ⟨v, hv⟩ := exists_isFirstSlab (dir := dir) hz₀ hx
  obtain ⟨j, hj⟩ := exists_ne_zero_of_isFirstSlab hx hv
  have hc (u : Fin (N + 1)) : Tendsto (fun z : Fin r → Fin (N + 1) → ℝ => slabCut dir z u)
      (𝓝[J r N] z₀) (𝓝 (slabCut dir z₀ u)) :=
    (continuous_slabCut u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ z in 𝓝[J r N] z₀, x (dir v) < slabCut dir z v := (hc v).eventually_const_lt hv.1
  have h2 : ∀ᶠ z in 𝓝[J r N] z₀, ∀ u < v, slabCut dir z u < x (dir u) :=
    eventually_all.2 fun u => by
      by_cases hu : u < v
      · exact ((hc u).eventually_lt_const ((hv.2 u hu).lt_of_ne' (hne u))).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hu
  have h3 : ∀ᶠ z in 𝓝[J r N] z₀, z j v ≠ 0 :=
    (((continuous_apply v).comp (continuous_apply j)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne hj
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with z h1 h2 h3 hz
  have h4 : x ∈ slabRegion dir z j := ⟨v, h3, h1, fun u hu => (h2 u hu).le⟩
  have h5 : x ∈ slabRegion dir z₀ j := ⟨v, hj, hv⟩
  constructor
  · intro h
    rwa [eq_of_mem_slabRegion hz h h4]
  · intro h
    rwa [eq_of_mem_slabRegion hz₀ h h5]

/-- The integral of a function over the part of a person depends continuously on the point of the
deleted join, if the hyperplanes perpendicular to the axes are null sets. -/
theorem continuousOn_setIntegral_slabRegion {μ : Measure (ι → ℝ)}
    (hcube : ∀ᵐ x ∂μ, x ∈ openCube ι) (hμ : ∀ i c, μ {x | x i = c} = 0) {f : (ι → ℝ) → ℝ}
    (hf : Integrable f μ) (i : Fin r) :
    ContinuousOn (fun z => ∫ x in slabRegion dir z i, f x ∂μ) (J r N) := by
  intro z₀ hz₀
  simp only [ContinuousWithinAt, ← integral_indicator (measurableSet_slabRegion _ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun z =>
      hf.aestronglyMeasurable.indicator (measurableSet_slabRegion z i))
    (Eventually.of_forall fun z => Eventually.of_forall fun x => norm_indicator_le_norm_self f x)
    hf.norm ?_
  have hne : ∀ᵐ x ∂μ, ∀ v, x (dir v) ≠ slabCut dir z₀ v :=
    ae_all_iff.2 fun v => by simpa [ae_iff] using hμ (dir v) (slabCut dir z₀ v)
  filter_upwards [hcube, hne] with x hx hxne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_slabRegion_iff hz₀ hx hxne i] with z hz
  classical
  simp only [indicator_apply, hz]

/-- The integrals over the parts of all persons add up to the integral over the cube. -/
theorem sum_setIntegral_slabRegion {μ : Measure (ι → ℝ)}
    (hcube : ∀ᵐ x ∂μ, x ∈ openCube ι) {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f μ) :
    ∑ i, ∫ x in slabRegion dir z i, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_iUnion_fintype (measurableSet_slabRegion (dir := dir) z)
    (fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (eq_of_mem_slabRegion hz hi hj))
    fun i => hf.integrableOn]
  refine (setIntegral_congr_set (eventuallyEqSet_univ.2 ?_)).trans setIntegral_univ
  filter_upwards [hcube] with x hx
  exact mem_iUnion.2 (exists_mem_slabRegion hz hx)

end TopComb.MultiNecklace
