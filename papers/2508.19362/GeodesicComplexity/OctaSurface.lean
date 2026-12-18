module

public import GeodesicComplexity.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import TauCeti.Topology.MetricSpace.Length.Proper

@[expose] public section

/-! # Intrinsic geometry of the octahedron

The surface in Section 3.3 of arXiv:2508.19362 is the boundary of an octahedron of side
`2√3`. The intrinsic distance agrees with the ambient chord on each face. Near any fixed
point, every sufficiently close point belongs to a common face with it.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter TauCeti
open scoped Topology ENNReal unitInterval

/-- Ambient Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The ordinary subspace with chordal distance. -/
abbrev Chord := {x : E // ∑ i, |x i| = Real.sqrt 6}

/-- The surface of the regular octahedron with its intrinsic distance. -/
def Surface := {x : E // ∑ i, |x i| = Real.sqrt 6}

/-- Position in Euclidean three-space. -/
def pos (x : Surface) : E := x.val

lemma sum_abs_pos (x : Surface) : ∑ i, |pos x i| = Real.sqrt 6 := x.property

lemma abs_line {x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 0 ≤ x * y) :
    |(1 - t) * x + t * y| = (1 - t) * |x| + t * |y| := by
  rcases mul_nonneg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)),
      abs_of_nonneg hx, abs_of_nonneg hy]
  · rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hx)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hy)), abs_of_nonpos hx, abs_of_nonpos hy]
    ring

/-- On a segment contained in a set, intrinsic and ambient distances agree. -/
theorem intrinsicEDist_eq_of_lineMap {S : Set E} (x y : S)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x.val y.val t ∈ S) :
    intrinsicEDist x y = edist x y := by
  refine le_antisymm ?_ (edist_le_intrinsicEDist x y)
  let f (t : ℝ) : S := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨AffineMap.lineMap x.val y.val t, hmem t ht⟩ else x
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (f t).val = AffineMap.lineMap x.val y.val t := by simp only [f, dite_eq_left ht]
  have hg : IsGeodesicSegment f x y := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht => ?_⟩
    · rw [hf 0 (by simp), AffineMap.lineMap_apply_zero]
    · rw [hf 1 (by simp), AffineMap.lineMap_apply_one]
    · rw [Subtype.dist_eq, hf s hs, hf t ht]
      exact (isGeodesicSegment_lineMap x.val y.val).dist_eq s hs t ht
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  exact iInf₂_le_of_le f hg.isCurveJoining hg.eVariationOn_eq.le

private theorem intrinsic_same (x y : Chord) (h : ∀ i, 0 ≤ x.val i * y.val i) :
    intrinsicEDist x y = edist x y := by
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∑ i, |AffineMap.lineMap x.val y.val t i| = Real.sqrt 6 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      abs_line ht (h _), ← Finset.mul_sum, Finset.sum_add_distrib, x.property, y.property]
    ring
  exact intrinsicEDist_eq_of_lineMap (S := {v : E | ∑ i, |v i| = Real.sqrt 6}) x y hmem

private def vertex (x : Chord) (i : Fin 3) : Chord :=
  ⟨EuclideanSpace.single i (if 0 ≤ x.val i then Real.sqrt 6 else -Real.sqrt 6), by
    simp [PiLp.single_apply, apply_ite abs, Real.sqrt_nonneg]⟩

private lemma vertex_same (x : Chord) (i j : Fin 3) : 0 ≤ x.val j * (vertex x i).val j := by
  by_cases e : j = i
  · subst j
    simp only [vertex, PiLp.single_eq_same]
    split
    · exact mul_nonneg ‹_› (Real.sqrt_nonneg _)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ‹_›) (neg_nonpos.mpr (Real.sqrt_nonneg _))
  · simp [vertex, e]

theorem intrinsic_finite (x y : Chord) : intrinsicEDist x y ≠ ⊤ := by
  have h (j : Fin 3) : 0 ≤ (vertex x 0).val j * (vertex y 1).val j := by
    fin_cases j <;> simp [vertex]
  apply ne_top_of_le_ne_top _ (intrinsicEDist_triangle x (vertex x 0) y)
  apply ENNReal.add_ne_top.mpr
  constructor
  · rw [intrinsic_same _ _ (vertex_same x 0)]
    exact edist_ne_top _ _
  · apply ne_top_of_le_ne_top _ (intrinsicEDist_triangle _ (vertex y 1) _)
    rw [intrinsic_same _ _ h, intrinsicEDist_comm (vertex y 1) y,
      intrinsic_same _ _ (vertex_same y 1)]
    exact ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩

instance : MetricSpace Surface :=
  @EMetricSpace.toMetricSpace Chord intrinsicEMetricSpace fun x y =>
    (intrinsicEMetricSpace_edist x y).trans_ne (intrinsic_finite x y)

/-- The distance of Section 2.3.1 of arXiv:2508.19362 is measured along the surface. -/
theorem edist_surface (x y : Surface) :
    edist x y = intrinsicEDist (X := Chord) x y :=
  intrinsicEMetricSpace_edist (X := Chord) x y

/-- Euclidean chords give lower bounds on intrinsic distances. -/
lemma dist_pos_le (x y : Surface) : dist (pos x) (pos y) ≤ dist x y := by
  rw [dist_edist, dist_edist, edist_surface]
  apply ENNReal.toReal_mono (intrinsic_finite x y)
  exact edist_le_intrinsicEDist (X := Chord) x y

@[continuity, fun_prop]
lemma continuous_pos : Continuous pos :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using dist_pos_le x y).continuous

/-- Points in a common closed face are joined by their Euclidean chord. -/
lemma dist_eq_of_same (x y : Surface) (h : ∀ i, 0 ≤ pos x i * pos y i) :
    dist x y = dist (pos x) (pos y) := by
  rw [dist_edist, dist_edist, edist_surface, intrinsic_same x y h]
  rfl

/-- Lifting a continuous family of positions to the intrinsic surface preserves continuity. -/
lemma continuous_of_pos {X : Type*} [TopologicalSpace X] {f : X → Surface}
    (h : Continuous (fun x => pos (f x))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsame : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ pos (f y) i * pos (f x) i := by
    refine eventually_all.mpr fun i => ?_
    by_cases e : pos (f x) i = 0
    · simp [e]
    have hc : Continuous (fun y => pos (f y) i * pos (f x) i) :=
      ((PiLp.continuous_apply 2 _ i).comp h).mul continuous_const
    exact (hc.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr e))).mono fun y hy => hy.le
  filter_upwards [hsame, Metric.tendsto_nhds.mp (h.tendsto x) ε hε] with y hy he
  rwa [dist_eq_of_same _ _ hy]

/-- The identity from the subspace metric to the intrinsic metric. -/
def ofChord (x : Chord) : Surface := x

lemma continuous_ofChord : Continuous ofChord := continuous_of_pos continuous_subtype_val

instance : CompactSpace Surface := by
  have hc : IsCompact {x : E | ∑ i, |x i| = Real.sqrt 6} := by
    refine (isCompact_closedBall (0 : E) (Real.sqrt 6)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    change ∑ i, |x i| = Real.sqrt 6 at hx
    rw [← hx, ← sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have : CompactSpace Chord := isCompact_iff_compactSpace.mp hc
  have hs : Function.Surjective ofChord := fun x => ⟨x, rfl⟩
  exact ⟨hs.range_eq ▸ _root_.isCompact_range continuous_ofChord⟩

/-- Measuring a curve with intrinsic distances preserves its length. -/
theorem variation_ofChord (γ : ℝ → Chord) (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) :
    eVariationOn (ofChord ∘ γ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu, hi⟩ => ?_
    calc
      _ ≤ ∑ i ∈ Finset.range n, eVariationOn γ (Icc (u i) (u (i + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        change edist (ofChord (γ (u (i + 1)))) (ofChord (γ (u i))) ≤ _
        rw [edist_comm, edist_surface]
        exact intrinsicEDist_le_eVariationOn_Icc (hu (Nat.le_succ i))
          (hγ.mono (Icc_subset_Icc (hi i).1 (hi (i + 1)).2))
      _ ≤ _ := by
        rw [eVariationOn.sum' γ hu]
        exact eVariationOn.mono _ (Icc_subset_Icc (hi _).1 (hi _).2)
  · refine iSup_le fun p => le_iSup_of_le p ?_
    apply Finset.sum_le_sum
    intro i _
    rw [edist_surface]
    exact edist_le_intrinsicEDist _ _

theorem isLengthSpace_surface : IsLengthSpace Surface := by
  apply IsLengthSpace.of_exists_eVariationOn_lt
  intro x y c hc
  rw [edist_surface, intrinsicEDist_eq_iInf_isCurveJoining (X := Chord) x y] at hc
  simp only [iInf_lt_iff, exists_prop] at hc
  obtain ⟨γ, hγ, hlt⟩ := hc
  refine ⟨ofChord ∘ γ, ⟨continuous_ofChord.comp_continuousOn hγ.continuousOn,
    congrArg ofChord hγ.source, congrArg ofChord hγ.target⟩, ?_⟩
  rwa [variation_ofChord γ hγ.continuousOn]

instance : IsGeodesicSpace Surface := by
  have := isLengthSpace_surface
  exact isGeodesicSpace_of_properSpace

/-- Each pair on the octahedron of Section 3.3 of arXiv:2508.19362 admits a shortest path. -/
theorem exists_geodesic (x y : Surface) : ∃ γ : GX Surface, π γ = (x, y) := by
  obtain ⟨γ, hγ, hx, hy⟩ := IsGeodesicSpace.exists_mem_geodesicPaths x y
  refine ⟨⟨γ, dist (γ 0) (γ 1), fun s t =>
    ((mem_geodesicPaths_iff.mp hγ) s t).trans (mul_comm _ _)⟩, ?_⟩
  exact Prod.ext hx hy

end GeodesicComplexity.Octahedron
