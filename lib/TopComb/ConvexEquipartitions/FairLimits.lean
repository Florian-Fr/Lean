module

public import Mathlib.Analysis.Convex.Body
public import TopComb.ConvexEquipartitions.FairPrimeFactors
public import TopComb.MetricConvergence.HausdorffLimits

@[expose] public section

/-!
# Limits of partitions into convex bodies

* `isCompact_setOf_convexBody_subset`: **Blaschke's selection theorem** for `ConvexBody`: the convex
  bodies in a compact set form a compact space for the Hausdorff distance;
* `iUnion_eq_of_tendsto`, `disjoint_interior_of_tendsto`: if the parts of partitions of a closed set
  `C` into finitely many convex bodies converge, then the limits cover `C` and have disjoint
  interiors;
* `exists_isEqualPartition_of_measure_ne_zero`: fair partitions for measures whose densities may
  vanish on part of the body, as the limits of partitions for the measures `μ + ε vol`.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057), Introduction.
-/

open Filter Set MeasureTheory Metric Module TopologicalSpace
open scoped Topology ENNReal symmDiff

namespace TopComb.ConvexEquipartitions

/-! ### Blaschke's selection theorem for convex bodies -/

/-- **Blaschke's selection theorem**: the convex bodies in a compact subset of a Banach space form a
compact set for the Hausdorff distance. -/
theorem isCompact_setOf_convexBody_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact {C : ConvexBody E | (C : Set E) ⊆ K} := by
  let F : ConvexBody E → NonemptyCompacts E := fun C => ⟨⟨C, C.isCompact⟩, C.nonempty⟩
  have hF : Isometry F := Isometry.of_dist_eq fun A B => TopologicalSpace.NonemptyCompacts.dist_eq
  rw [hF.isEmbedding.isCompact_iff]
  convert MetricConvergence.isCompact_setOf_convex_subset_nonemptyCompacts hK using 1
  ext A
  refine ⟨?_, fun h => ⟨⟨A, h.1, A.isCompact, A.nonempty⟩, h.2, rfl⟩⟩
  rintro ⟨C, hC, rfl⟩
  exact ⟨C.convex, hC⟩

/-! ### Limits of partitions -/

section Limits

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter α} [l.NeBot]
  {D : α → ι → ConvexBody E} {L : ι → ConvexBody E} {C : Set E}

/-- The limit of convex bodies in a closed set lies in this set. -/
theorem subset_of_tendsto_convexBody {A : α → ConvexBody E} {B : ConvexBody E}
    (h : Tendsto A l (𝓝 B)) (hC : IsClosed C) (hA : ∀ᶠ a in l, (A a : Set E) ⊆ C) :
    (B : Set E) ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x hxC
  obtain ⟨a, ha, haC⟩ := ((h.eventually_mem (ball_mem_nhds B hr)).and hA).exists
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx
    (show hausdorffDist (B : Set E) (A a) < r by
      rw [ConvexBody.hausdorffDist_coe, dist_comm]; exact ha) ConvexBody.hausdorffEDist_ne_top
  exact hrC (mem_ball'.2 hxy) (haC hy)

/-- **The limits of the parts cover the set.** -/
theorem iUnion_eq_of_tendsto [Finite ι] (h : ∀ i, Tendsto (fun a => D a i) l (𝓝 (L i)))
    (hC : IsClosed C) (hD : ∀ a, ⋃ i, (D a i : Set E) = C) : ⋃ i, (L i : Set E) = C := by
  refine Subset.antisymm (iUnion_subset fun i => subset_of_tendsto_convexBody (h i) hC
    (.of_forall fun a => (subset_iUnion (fun i => (D a i : Set E)) i).trans (hD a).subset)) ?_
  intro x hx
  by_contra hxL
  simp only [mem_iUnion, not_exists] at hxL
  have h1 : ∀ᶠ a in l, ∀ i, x ∉ (D a i : Set E) := eventually_all.2 fun i => by
    have hpos : 0 < infDist x (L i : Set E) :=
      ((L i).isClosed.notMem_iff_infDist_pos (L i).nonempty).1 (hxL i)
    filter_upwards [h i (ball_mem_nhds (L i) hpos)] with a ha hxa
    exact (infDist_le_hausdorffDist_of_mem hxa ConvexBody.hausdorffEDist_ne_top).not_gt ha
  obtain ⟨a, ha⟩ := h1.exists
  rw [← hD a] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact ha i hi

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Limits of convex bodies with disjoint interiors have disjoint interiors.** -/
theorem disjoint_interior_of_tendsto {A A' : α → ConvexBody E} {B B' : ConvexBody E}
    (h : Tendsto A l (𝓝 B)) (h' : Tendsto A' l (𝓝 B'))
    (hA : ∀ᶠ a in l, Disjoint (interior (A a : Set E)) (interior (A' a : Set E))) :
    Disjoint (interior (B : Set E)) (interior (B' : Set E)) := by
  have h0 : volume ((B : Set E) ∩ B') = 0 := by
    have h1 : Tendsto (fun a => volume ((A a : Set E) ∆ B) + volume ((A' a : Set E) ∆ B')) l
        (𝓝 0) := by
      simpa using ((ConvexConvergence.tendsto_measure_symmDiff .rfl B).comp h).add
        ((ConvexConvergence.tendsto_measure_symmDiff .rfl B').comp h')
    refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
    filter_upwards [hA] with a ha
    have h2 : (B : Set E) ∩ B' ⊆ ((A a : Set E) ∆ B) ∪ ((A' a : Set E) ∆ B') ∪ (A a ∩ A' a) := by
      intro x hx
      by_cases h3 : x ∈ (A a : Set E)
      · by_cases h4 : x ∈ (A' a : Set E)
        · exact .inr ⟨h3, h4⟩
        · exact .inl (.inr (.inr ⟨hx.2, h4⟩))
      · exact .inl (.inl (.inr ⟨hx.1, h3⟩))
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [measure_inter_eq_zero_of_disjoint_interior .rfl (A a).convex (A' a).convex ha, add_zero]
    exact measure_union_le _ _
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  exact (isOpen_interior.inter isOpen_interior).measure_ne_zero volume
    (nonempty_iff_ne_empty.2 hne)
    (measure_mono_null (inter_subset_inter interior_subset interior_subset) h0)

end Limits

/-! ### Densities with zeros -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Fair partitions for measures whose densities may vanish on part of the body.** Let
`μ 0, …, μ k` be measures with densities on a Euclidean space of dimension `k + 2`, let `K` be a
convex body with interior points and `μ 0 K ≠ 0`, and let `f` be a real function that is continuous
on the convex bodies with interior points in `K`. For every `m ≥ 1` the body `K` has a partition
into `m` convex bodies with equal values of all measures and of `f`. -/
theorem exists_isEqualPartition_of_measure_ne_zero {k : ℕ} (hE : finrank ℝ E = k + 2)
    {μ : Fin (k + 1) → Measure E} [∀ j, IsFiniteMeasureOnCompacts (μ j)] (hμ : ∀ j, μ j ≪ volume)
    (K : ConvexBody E) (hKi : (interior (K : Set E)).Nonempty) (hK : μ 0 (K : Set E) ≠ 0)
    {f : ConvexBody E → ℝ}
    (hf : ContinuousOn f {C | (C : Set E) ⊆ K ∧ (interior (C : Set E)).Nonempty})
    {m : ℕ} (hm : m ≠ 0) :
    ∃ D : Fin m → ConvexBody E, IsEqualPartition μ (K : Set E) D ∧ ∀ i j, f (D i) = f (D j) := by
  -- partitions for the measure `μ 0 + ε n • volume` in the place of `μ 0`
  let ε : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε0 : ∀ n, ε n ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hεt : ∀ n, ε n ≠ ∞ := fun n => ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)
  have hε : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  let ν : ℕ → Fin (k + 1) → Measure E := fun n =>
    Fin.cons (μ 0 + ε n • volume) fun j => μ j.succ
  have key : ∀ n, ∃ D : Fin m → ConvexBody E, IsEqualPartition (ν n) (K : Set E) D ∧
      ∀ i j, f (D i) = f (D j) := fun n => by
    have h1 : ∀ j, IsFiniteMeasureOnCompacts (ν n j) := by
      refine Fin.cases ⟨fun C hC => ?_⟩ fun j => inferInstanceAs
        (IsFiniteMeasureOnCompacts (μ j.succ))
      simp only [ν, Fin.cons_zero, add_apply, smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.2 ⟨hC.measure_lt_top,
        ENNReal.mul_lt_top (hεt n).lt_top hC.measure_lt_top⟩
    have h2 : ∀ j, ν n j ≪ volume := by
      refine Fin.cases ?_ fun j => hμ j.succ
      exact .add_left (hμ 0) Measure.smul_absolutelyContinuous
    refine exists_isEqualPartition_of_subset_support hE h2 K hKi (fun x _ => ?_) hf hm
    refine (Measure.mem_support_iff_forall x).2 fun U hU => ?_
    simp only [ν, Fin.cons_zero, add_apply, smul_apply, smul_eq_mul]
    exact (ENNReal.mul_pos (hε0 n) (Measure.measure_pos_of_mem_nhds volume hU).ne').trans_le
      le_add_self
  choose D hD hDf using key
  -- a convergent subsequence
  have hsub : ∀ n i, (D n i : Set E) ⊆ K := fun n i =>
    (subset_iUnion (fun i => (D n i : Set E)) i).trans (hD n).iUnion_eq.subset
  obtain ⟨L, hLK, φ, hφ, hL⟩ :=
    (isCompact_univ_pi fun _ : Fin m =>
      isCompact_setOf_convexBody_subset K.isCompact).tendsto_subseq (x := D) fun n i _ => hsub n i
  have hLi : ∀ i, Tendsto (fun n => D (φ n) i) atTop (𝓝 (L i)) := tendsto_pi_nhds.1 hL
  have hmeas {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ] (hρ : ρ ≪ volume) (i : Fin m) :
      Tendsto (fun n => ρ (D (φ n) i : Set E)) atTop (𝓝 (ρ (L i : Set E))) :=
    (ConvexConvergence.tendsto_measure_convexBody hρ (L i)).comp (hLi i)
  have hm' : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h0 : ∀ i, μ 0 (L i : Set E) = μ 0 (K : Set E) / Fintype.card (Fin m) := fun i => by
    have hz {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 a)) (ha : a ≠ ∞) :
        Tendsto (fun n => ε (φ n) * u n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul (hε.comp hφ.tendsto_atTop) (.inr ha) hu
        (.inr ENNReal.zero_ne_top)
    have h1 := (hmeas (hμ 0) i).add
      (hz (hmeas (ρ := volume) .rfl i) (L i).isCompact.measure_lt_top.ne)
    have h2 := ENNReal.Tendsto.div_const (b := (m : ℝ≥0∞)) ((tendsto_const_nhds (x := μ 0 K)).add
      (hz (tendsto_const_nhds (x := volume (K : Set E))) K.isCompact.measure_lt_top.ne)) (.inr hm')
    rw [add_zero] at h1 h2
    rw [Fintype.card_fin]
    refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
    have h3 := (hD (φ n)).measure_eq 0 i
    simpa only [ν, Fin.cons_zero, add_apply, smul_apply, smul_eq_mul,
      Fintype.card_fin] using h3
  have hint : ∀ i, (interior (L i : Set E)).Nonempty := fun i => by
    refine ConvexConvergence.interior_nonempty_of_measure_ne_zero (hμ 0) (L i).convex ?_
    rw [h0]
    exact ENNReal.div_ne_zero.2 ⟨hK, ENNReal.natCast_ne_top _⟩
  refine ⟨L, ⟨hint, iUnion_eq_of_tendsto hLi K.isClosed fun n => (hD (φ n)).iUnion_eq,
    fun i j hij => disjoint_interior_of_tendsto (hLi i) (hLi j)
      (.of_forall fun n => (hD (φ n)).disjoint_interior hij), ?_⟩, fun i j => ?_⟩
  · refine Fin.cases h0 fun j i => ?_
    refine tendsto_nhds_unique (hmeas (hμ j.succ) i)
      (tendsto_const_nhds.congr fun n => ((hD (φ n)).measure_eq j.succ i).symm)
  · have hfi : ∀ i, Tendsto (fun n => f (D (φ n) i)) atTop (𝓝 (f (L i))) := fun i =>
      (hf (L i) ⟨hLK i (mem_univ i), hint i⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hLi i, .of_forall fun n => ⟨hsub _ i, (hD (φ n)).interior_nonempty i⟩⟩)
    exact tendsto_nhds_unique (hfi i) ((hfi j).congr fun n => hDf (φ n) j i)

end TopComb.ConvexEquipartitions
