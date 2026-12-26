module

public import TopComb.MetricVolume.HomotopyParity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.SmoothApprox

/-!
# The degree modulo 2

For a smooth map from a compact manifold `M` to a connected manifold `N` of the same dimension, the
number of points of the fibre over a regular value has a parity that does not depend on the regular
value: the degree modulo 2. No orientation is needed. Both manifolds may have boundary and corners;
the maps then map the boundary to the boundary, and the regular values are taken in the interior of
`N`.

## Main definitions

* `TopComb.MetricVolume.degreeModTwo`: the degree modulo 2 of a map.

## Main results

* `TopComb.MetricVolume.ncard_fibre_modEq_two`: the parity of the number of points of a fibre does
  not depend on the regular value.
* `TopComb.MetricVolume.degreeModTwo_eq_of_isRegularValue`: the degree modulo 2 is computed at any
  regular value.
* `TopComb.MetricVolume.degreeModTwo_eq_of_homotopy`: homotopy invariance, for continuous
  homotopies.
* `TopComb.MetricVolume.surjective_of_degreeModTwo_ne_zero`: a continuous map joined to a smooth map
  of nonzero degree modulo 2 is surjective.
* `TopComb.MetricVolume.exists_contMDiff_homotopic_and_existsUnique_degreeModTwo`: the degree modulo
  2 of a continuous map between closed manifolds.

## Implementation notes

The proofs work directly on manifolds with boundary, without the doubling of a manifold. In a chart
of the target the problem becomes a question about the zeros of a vector valued function on the
interior of `M`, see `TopComb.MetricVolume.DegreeModTwo.even_ncard_zeros_add_ncard_zeros`. An
integer valued degree for oriented manifolds without boundary is `TauCeti.degree`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, 1965, Section 4.
-/

@[expose] public section

open Function Manifold Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace TopComb.MetricVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace DegreeModTwo

omit [IsManifold I ∞ M] in
/-- The parity of the number of solutions along a homotopy, near a point of the target. The manifold
`W` is a copy of the interior of `M`. -/
theorem exists_mem_nhds_even_ncard_of_interior {W : Type*} [TopologicalSpace W] [ChartedSpace E W]
    [IsManifold 𝓘(ℝ, E) ∞ W] [SecondCountableTopology W] [CompactSpace M] [T2Space M] [T2Space N]
    {ι : W → M} (hι : IsOpenEmbedding ι) (hιs : ContMDiff 𝓘(ℝ, E) I ∞ ι)
    (hιr : ∀ w, IsRegularPoint 𝓘(ℝ, E) I ι w) (hιM : range ι = I.interior M)
    (hdim : finrank ℝ E = finrank ℝ E') {F : M × ℝ → N} (hF : Continuous F)
    (hb : ∀ x ∈ I.boundary M, ∀ t ∈ Icc (0 : ℝ) 1, F (x, t) ∈ J.boundary N) {p : N} {V : Set N}
    (hV : V ∈ 𝓝 p) (h0 : ∀ x, F (x, 0) ∈ V → ContMDiffAt I J ∞ (fun x ↦ F (x, 0)) x)
    (h1 : ∀ x, F (x, 1) ∈ V → ContMDiffAt I J ∞ (fun x ↦ F (x, 1)) x) :
    ∃ V' ∈ 𝓝 p, ∀ y ∈ V' ∩ J.interior N, ∀ z ∈ V' ∩ J.interior N,
      IsRegularValue I J (fun x ↦ F (x, 0)) y → IsRegularValue I J (fun x ↦ F (x, 1)) z →
        Even ({x | F (x, 0) = y}.ncard + {x | F (x, 1) = z}.ncard) := by
  have : T2Space W := hι.isEmbedding.t2Space
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  let φ := extChartAt J p
  have hφs : IsOpen φ.source := isOpen_extChartAt_source p
  -- A ball in the chart that lies over `V`.
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, Metric.ball (φ p) ρ ∩ range J ⊆ φ.target ∩ φ.symm ⁻¹' V := by
    have h2 : φ.target ∩ φ.symm ⁻¹' V ∈ 𝓝[range J] φ p := by
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin p) ?_
      rw [← map_extChartAt_nhds]
      refine Filter.mem_map.2 ?_
      filter_upwards [hV, extChartAt_source_mem_nhds (I := J) p] with y hy hy'
      change φ.symm (φ y) ∈ V
      rwa [φ.left_inv hy']
    exact Metric.mem_nhdsWithin_iff.1 h2
  let G : Set E' := Metric.ball (φ p) ρ ∩ interior (range J)
  have hG : IsOpen G := Metric.isOpen_ball.inter isOpen_interior
  have hGc : Convex ℝ G := (convex_ball _ _).inter J.convex_range.interior
  have hGT : G ⊆ φ.target ∩ φ.symm ⁻¹' V := fun v hv ↦ hball ⟨hv.1, interior_subset hv.2⟩
  have hint (y : N) (hy : y ∈ φ.source) : J.IsInteriorPoint y ↔ φ y ∈ interior (range J) :=
    ModelWithCorners.isInteriorPoint_iff_mem_interior_range (k := 1) one_ne_zero
      (IsManifold.chart_mem_maximalAtlas p) (by rwa [extChartAt_source] at hy)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) ρ, Filter.inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)),
    fun y hy z hz hyr hzr ↦ ?_⟩
  have hyG : φ y ∈ G := ⟨hy.1.2, (hint y hy.1.1).1 hy.2⟩
  have hzG : φ z ∈ G := ⟨hz.1.2, (hint z hz.1.1).1 hz.2⟩
  -- The segment from `φ y` to `φ z`, and a compact neighbourhood of it.
  let c : ℝ → E' := fun t ↦ (1 - t) • φ y + t • φ z
  have hc : Continuous c := by fun_prop
  have hcG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ G :=
    hGc hyG hzG (by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨r, hr, hrG⟩ := (isCompact_Icc.image hc).exists_cthickening_subset_open hG
    (by rintro _ ⟨t, ht, rfl⟩; exact hcG t ht)
  let S : Set E' := Metric.cthickening r (c '' Icc (0 : ℝ) 1)
  have hS : IsCompact S := (isCompact_Icc.image hc).cthickening
  let Q : Set N := φ.symm '' S
  have hQ : IsCompact Q := hS.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono fun v hv ↦ (hGT (hrG hv)).1)
  have hQs : Q ⊆ φ.source ∩ φ ⁻¹' G := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨φ.map_target (hGT (hrG hv)).1, ?_⟩
    change φ (φ.symm v) ∈ G
    rw [φ.right_inv (hGT (hrG hv)).1]
    exact hrG hv
  have hQi : Q ⊆ J.interior N := fun v hv ↦ (hint v (hQs hv).1).2 (hQs hv).2.2
  -- The equation in the chart.
  let O : Set (W × ℝ) := {z | F (ι z.1, z.2) ∈ φ.source ∩ φ ⁻¹' G}
  have hFι : Continuous fun z : W × ℝ ↦ F (ι z.1, z.2) :=
    hF.comp ((hι.continuous.comp continuous_fst).prodMk continuous_snd)
  have hO : IsOpen O :=
    ((continuousOn_extChartAt p).isOpen_inter_preimage hφs hG).preimage hFι
  let Φ : W × ℝ → E' := fun z ↦ φ (F (ι z.1, z.2)) - c z.2
  have hΦ : ContinuousOn Φ O :=
    ((continuousOn_extChartAt p).comp hFι.continuousOn (t := φ.source)
      fun z (hz : z ∈ O) ↦ hz.1).sub
      (hc.comp continuous_snd).continuousOn
  have hK : IsCompact {z | z ∈ O ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ ‖Φ z‖ ≤ r} := by
    let C₁ : Set (M × ℝ) := (univ ×ˢ Icc (0 : ℝ) 1) ∩ F ⁻¹' Q
    have hC₁ : IsCompact C₁ := (isCompact_univ.prod isCompact_Icc).inter_right
      (hQ.isClosed.preimage hF)
    have hcont : ContinuousOn (fun z : M × ℝ ↦ φ (F z) - c z.2) C₁ :=
      ((continuousOn_extChartAt p).comp hF.continuousOn (t := φ.source)
        fun z (hz : z ∈ C₁) ↦ (hQs hz.2).1).sub
        (hc.comp continuous_snd).continuousOn
    have hC : IsCompact (C₁ ∩ (fun z : M × ℝ ↦ φ (F z) - c z.2) ⁻¹' Metric.closedBall 0 r) :=
      hC₁.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hC₁.isClosed
        Metric.isClosed_closedBall) inter_subset_left
    have hj : IsOpenEmbedding (Prod.map ι (id : ℝ → ℝ)) := hι.prodMap .id
    convert hj.isInducing.isCompact_preimage' hC ?_ using 1
    · ext z
      constructor
      · rintro ⟨hzO, ht, hzr⟩
        refine ⟨⟨⟨mem_univ _, ht⟩, φ (F (ι z.1, z.2)), ?_, φ.left_inv hzO.1⟩, ?_⟩
        · refine Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem c ht) ?_
          rwa [dist_eq_norm]
        · exact mem_closedBall_zero_iff.2 hzr
      · rintro ⟨⟨⟨-, ht⟩, hzQ⟩, hzr⟩
        exact ⟨hQs hzQ, ht, mem_closedBall_zero_iff.1 hzr⟩
    · rintro ⟨x, t⟩ ⟨⟨⟨-, ht⟩, hzQ⟩, -⟩
      have hx : x ∈ range ι := by
        rw [hιM]
        by_contra hx
        have h2 : x ∈ I.boundary M := by
          rw [← ModelWithCorners.compl_interior]
          exact hx
        have h3 := hb x h2 t ht
        rw [← ModelWithCorners.compl_interior] at h3
        exact h3 (hQi hzQ)
      obtain ⟨w, rfl⟩ := hx
      exact ⟨(w, t), rfl⟩
  -- The solutions at one end.
  have hend (t : ℝ) (y : N) (hy : y ∈ φ.source) (hyG : φ y ∈ G) (hct : c t = φ y)
      (ht : t ∈ Icc (0 : ℝ) 1)
      (hs : ∀ x, F (x, t) ∈ V → ContMDiffAt I J ∞ (fun x ↦ F (x, t)) x)
      (hyr : IsRegularValue I J (fun x ↦ F (x, t)) y) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun w ↦ Φ (w, t)) {w | (w, t) ∈ O} ∧
      (∀ w, (w, t) ∈ O → Φ (w, t) = 0 →
        IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, E') (fun w ↦ Φ (w, t)) w) ∧
      {w | (w, t) ∈ O ∧ Φ (w, t) = 0}.ncard = {x | F (x, t) = y}.ncard := by
    have hs' (w : W) (hw : (w, t) ∈ O) : ContMDiffAt 𝓘(ℝ, E) J ∞ (fun w ↦ F (ι w, t)) w := by
      have h2 : F (ι w, t) ∈ V := by
        have h3 : φ.symm (φ (F (ι w, t))) ∈ V := (hGT hw.2).2
        rwa [φ.left_inv hw.1] at h3
      exact (hs (ι w) h2).comp w (hιs w)
    have hs'' (w : W) (hw : (w, t) ∈ O) :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun w ↦ φ (F (ι w, t))) w :=
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source J]; exact hw.1)).comp w (hs' w hw)
    have hsol (w : W) (hw : (w, t) ∈ O) : Φ (w, t) = 0 ↔ F (ι w, t) = y := by
      change φ (F (ι w, t)) - c t = 0 ↔ _
      rw [hct, sub_eq_zero]
      exact ⟨fun h ↦ φ.injOn hw.1 hy h, fun h ↦ congrArg φ h⟩
    refine ⟨fun w hw ↦ ((hs'' w hw).sub (contMDiffAt_const (c := c t))).contMDiffWithinAt,
      fun w hw hw0 ↦ ?_, ?_⟩
    · refine isRegularPoint_sub_const ((hs'' w hw).mdifferentiableAt (by simp)) ?_ (c t)
      have h2 : IsRegularPoint J 𝓘(ℝ, E') φ (F (ι w, t)) :=
        isRegularPoint_iff.2 (isInvertible_mfderiv_extChartAt hw.1).surjective
      have h3 : IsRegularPoint 𝓘(ℝ, E) J (fun w ↦ F (ι w, t)) w :=
        (isRegularValue_iff.1 hyr _ ((hsol w hw).1 hw0)).comp (g := ι) (hιr w)
      exact h2.comp (g := fun w ↦ F (ι w, t)) h3
    · rw [← ncard_image_of_injective _ hι.injective]
      congr 1
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hsol w hw.1).1 hw.2
      · intro hx
        have hx' : x ∈ range ι := by
          rw [hιM]
          by_contra hcon
          have h2 : x ∈ I.boundary M := by
            rw [← ModelWithCorners.compl_interior]
            exact hcon
          have h3 := hb x h2 t ht
          rw [← ModelWithCorners.compl_interior] at h3
          have h4 : F (x, t) = y := hx
          exact h3 (h4 ▸ (hint y hy).2 hyG.2)
        obtain ⟨w, rfl⟩ := hx'
        have hx2 : F (ι w, t) = y := hx
        have hw : (w, t) ∈ O := by
          change F (ι w, t) ∈ φ.source ∩ φ ⁻¹' G
          rw [hx2]
          exact ⟨hy, hyG⟩
        exact ⟨w, ⟨hw, (hsol w hw).2 hx2⟩, rfl⟩
  obtain ⟨a0, b0, n0⟩ := hend 0 y hy.1.1 hyG (by simp [c]) (by simp) h0 hyr
  obtain ⟨a1, b1, n1⟩ := hend 1 z hz.1.1 hzG (by simp [c]) (by simp) h1 hzr
  have h2 := even_ncard_zeros_add_ncard_zeros hdim hO hΦ hr hK a0 a1 b0 b1
  rwa [n0, n1] at h2

variable [CompactSpace M] [T2Space M] [T2Space N]

/-- **Local constancy of the parity.** Let `F` be a homotopy of maps from a compact manifold `M` to
a manifold `N` of the same dimension that map the boundary to the boundary, and let the two end maps
be smooth where they take values in a neighbourhood `V` of a point `p` of `N`. If `y` and `z` are
interior points of `N` that are sufficiently close to `p`, and `y` is a regular value of the first
end map and `z` one of the last end map, then the fibres over `y` and `z` have numbers of points of
the same parity. -/
theorem exists_mem_nhds_even_ncard (hdim : finrank ℝ E = finrank ℝ E') {F : M × ℝ → N}
    (hF : Continuous F)
    (hb : ∀ x ∈ I.boundary M, ∀ t ∈ Icc (0 : ℝ) 1, F (x, t) ∈ J.boundary N) {p : N} {V : Set N}
    (hV : V ∈ 𝓝 p) (h0 : ∀ x, F (x, 0) ∈ V → ContMDiffAt I J ∞ (fun x ↦ F (x, 0)) x)
    (h1 : ∀ x, F (x, 1) ∈ V → ContMDiffAt I J ∞ (fun x ↦ F (x, 1)) x) :
    ∃ V' ∈ 𝓝 p, ∀ y ∈ V' ∩ J.interior N, ∀ z ∈ V' ∩ J.interior N,
      IsRegularValue I J (fun x ↦ F (x, 0)) y → IsRegularValue I J (fun x ↦ F (x, 1)) z →
        Even ({x | F (x, 0) = y}.ncard + {x | F (x, 1) = z}.ncard) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let U : TopologicalSpace.Opens M := ⟨I.interior M, I.isOpen_interior (n := 1) one_ne_zero⟩
  have : BoundarylessManifold I U := ⟨fun x ↦
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  let _ : ChartedSpace E (BoundarylessModel I U) := BoundarylessModel.interiorChartedSpace I
  have : IsManifold 𝓘(ℝ, E) ∞ (BoundarylessModel I U) :=
    BoundarylessModel.instIsManifoldInteriorChartedSpace I
  let e := BoundarylessModel.interiorDiffeomorph I (M := U) ∞
  have : SecondCountableTopology (BoundarylessModel I U) :=
    e.symm.toHomeomorph.isInducing.secondCountableTopology
  refine exists_mem_nhds_even_ncard_of_interior (ι := fun w ↦ ((e.symm w : U) : M))
    (U.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.toHomeomorph.isOpenEmbedding)
    (contMDiff_subtype_val.comp e.symm.contMDiff) (fun w ↦ ?_) ?_ hdim hF hb hV h0 h1
  · refine (isRegularPoint_subtype_val (I := I) (e.symm w)).comp (g := e.symm) ?_
    exact isRegularPoint_iff.2
      ((e.symm.isLocalDiffeomorph w).isInvertible_mfderiv (by simp)).surjective
  · ext x
    refine ⟨?_, fun hx ↦ ⟨e ⟨x, hx⟩, ?_⟩⟩
    · rintro ⟨w, rfl⟩
      exact (e.symm w).2
    · simp

omit [T2Space M] [T2Space N] in
/-- Regular values in the interior of the target are dense, also for two maps at once. -/
theorem dense_isRegularValue_inter (hdim : finrank ℝ E = finrank ℝ E') {f g : M → N}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) :
    Dense {y | y ∈ J.interior N ∧ IsRegularValue I J f y ∧ IsRegularValue I J g y} := by
  borelize E'
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  refine ((isNullSet_boundary (I := J) (M := N)).union
    ((isNullSet_image_criticalPoints hdim (hf.mdifferentiable (by simp))).union
      (isNullSet_image_criticalPoints hdim (hg.mdifferentiable (by simp))))).dense_compl.mono ?_
  intro y hy
  simp only [mem_compl_iff, mem_union, not_or, ← isRegularValue_iff_notMem_image] at hy
  refine ⟨?_, hy.2.1, hy.2.2⟩
  rw [← ModelWithCorners.compl_boundary]
  exact hy.1

end DegreeModTwo

variable [CompactSpace M] [T2Space M] [T2Space N]

open DegreeModTwo

/-- **The parity of a fibre over a regular value.** For a smooth map `f` from a compact manifold `M`
to a connected manifold `N` of the same dimension, both possibly with boundary and corners, that
maps the boundary of `M` to the boundary of `N`, the numbers of points of the fibres over any two
regular values in the interior of `N` have the same parity. -/
theorem ncard_fibre_modEq_two [PreconnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hb : MapsTo f (I.boundary M) (J.boundary N)) {y z : N}
    (hy : y ∈ J.interior N) (hyr : IsRegularValue I J f y) (hz : z ∈ J.interior N)
    (hzr : IsRegularValue I J f z) : (f ⁻¹' {y}).ncard ≡ (f ⁻¹' {z}).ncard [MOD 2] := by
  have hloc (p : N) : ∃ V ∈ 𝓝 p, ∀ y ∈ V ∩ J.interior N, ∀ z ∈ V ∩ J.interior N,
      IsRegularValue I J f y → IsRegularValue I J f z →
        Even ((f ⁻¹' {y}).ncard + (f ⁻¹' {z}).ncard) :=
    exists_mem_nhds_even_ncard (F := fun z ↦ f z.1) hdim (hf.continuous.comp continuous_fst)
      (fun x hx _ _ ↦ hb hx) (Filter.univ_mem (f := 𝓝 p)) (fun x _ ↦ hf x) fun x _ ↦ hf x
  let A : Set N := {p | ∀ᶠ q in 𝓝 p, q ∈ J.interior N → IsRegularValue I J f q →
    Even ((f ⁻¹' {q}).ncard + (f ⁻¹' {y}).ncard)}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hA' : IsOpen Aᶜ := by
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    obtain ⟨V, hV, hVe⟩ := hloc p
    have hp' : ∃ᶠ q in 𝓝 p, ¬ (q ∈ J.interior N → IsRegularValue I J f q →
      Even ((f ⁻¹' {q}).ncard + (f ⁻¹' {y}).ncard)) :=
      Filter.not_eventually.1 hp
    obtain ⟨q, hq, hqV⟩ := (hp'.and_eventually hV).exists
    push Not at hq
    filter_upwards [eventually_mem_nhds_iff.2 hV] with p' hp' hp'A
    obtain ⟨q', ⟨hqi, hqr, -⟩, hqV', hqA⟩ :=
      (dense_isRegularValue_inter hdim hf hf).inter_nhds_nonempty (Filter.inter_mem hp' hp'A)
    have h1 := hVe q ⟨hqV, hq.1⟩ q' ⟨hqV', hqi⟩ hq.2.1 hqr
    have h2 := hqA hqi hqr
    have h3 := hq.2.2
    rw [Nat.odd_iff] at h3
    rw [Nat.even_iff] at h1 h2
    omega
  have hyA : y ∈ A := by
    obtain ⟨V, hV, hVe⟩ := hloc y
    filter_upwards [hV] with q hqV hq hqr
    exact hVe q ⟨hqV, hq⟩ y ⟨mem_of_mem_nhds hV, hy⟩ hqr hyr
  have hzA : z ∈ A := by
    rw [IsClopen.eq_univ ⟨⟨hA'⟩, hA⟩ ⟨y, hyA⟩]
    exact mem_univ z
  have h := Nat.even_iff.1 (hzA.self_of_nhds hz hzr)
  change _ % 2 = _ % 2
  omega

variable (I J) in
open scoped Classical in
/-- The **degree modulo 2** of a map `f` between manifolds: the number of points of the fibre over a
regular value in the interior of the target, modulo 2. The value is meaningful for a smooth map of a
compact manifold to a connected manifold of the same dimension that maps the boundary to the
boundary, since it does not depend on the regular value then (see
`degreeModTwo_eq_of_isRegularValue`). If there is no such regular value, the value is `0`. -/
noncomputable def degreeModTwo (f : M → N) : ZMod 2 :=
  if h : ∃ y ∈ J.interior N, IsRegularValue I J f y then ((f ⁻¹' {h.choose}).ncard : ZMod 2) else 0

/-- The degree modulo 2 is the number of points modulo 2 of the fibre over any regular value in the
interior of the target. -/
theorem degreeModTwo_eq_of_isRegularValue [PreconnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E')
    {f : M → N} (hf : ContMDiff I J ∞ f) (hb : MapsTo f (I.boundary M) (J.boundary N)) {y : N}
    (hy : y ∈ J.interior N) (hyr : IsRegularValue I J f y) :
    degreeModTwo I J f = ((f ⁻¹' {y}).ncard : ZMod 2) := by
  have h : ∃ y ∈ J.interior N, IsRegularValue I J f y := ⟨y, hy, hyr⟩
  rw [degreeModTwo, dite_eq_left h]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2
    (ncard_fibre_modEq_two hdim hf hb h.choose_spec.1 h.choose_spec.2 hy hyr)

/-- The local constancy of the parity, for a homotopy parametrized by the unit interval. -/
theorem DegreeModTwo.exists_mem_nhds_modEq_of_homotopy (hdim : finrank ℝ E = finrank ℝ E')
    {f g : C(M, N)} (h : f.Homotopy g)
    (hb : ∀ t, ∀ x ∈ I.boundary M, h (t, x) ∈ J.boundary N) {p : N} {V : Set N} (hV : V ∈ 𝓝 p)
    (hf : ∀ x, f x ∈ V → ContMDiffAt I J ∞ f x) (hg : ∀ x, g x ∈ V → ContMDiffAt I J ∞ g x) :
    ∃ V' ∈ 𝓝 p, ∀ y ∈ V' ∩ J.interior N, ∀ z ∈ V' ∩ J.interior N,
      IsRegularValue I J f y → IsRegularValue I J g z →
        Even ((f ⁻¹' {y}).ncard + (g ⁻¹' {z}).ncard) := by
  let F : M × ℝ → N := fun z ↦ h (projIcc 0 1 zero_le_one z.2, z.1)
  have hF0 : (fun x ↦ F (x, 0)) = f := by
    funext x
    simp [F]
  have hF1 : (fun x ↦ F (x, 1)) = g := by
    funext x
    simp [F]
  have hF : Continuous F :=
    h.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  obtain ⟨V', hV', H⟩ := exists_mem_nhds_even_ncard (F := F) hdim hF (fun x hx t _ ↦ hb _ x hx) hV
    (by rw [hF0]; exact fun x hx ↦ hf x (congrFun hF0 x ▸ hx))
    (by rw [hF1]; exact fun x hx ↦ hg x (congrFun hF1 x ▸ hx))
  rw [hF0, hF1] at H
  refine ⟨V', hV', fun y hy z hz hyr hzr ↦ ?_⟩
  have h1 := H y hy z hz hyr hzr
  have h2 : {x | F (x, 0) = y} = f ⁻¹' {y} := by
    ext x
    exact iff_of_eq (congrArg (· = y) (congrFun hF0 x))
  have h3 : {x | F (x, 1) = z} = g ⁻¹' {z} := by
    ext x
    exact iff_of_eq (congrArg (· = z) (congrFun hF1 x))
  rwa [h2, h3] at h1

/-- **Homotopy invariance of the degree modulo 2.** If two smooth maps from a compact manifold to a
connected manifold of the same dimension are joined by a continuous homotopy of maps that map the
boundary to the boundary, then their degrees modulo 2 are equal. -/
theorem degreeModTwo_eq_of_homotopy [ConnectedSpace N] (hdim : finrank ℝ E = finrank ℝ E')
    {f g : C(M, N)} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) (h : f.Homotopy g)
    (hb : ∀ t, ∀ x ∈ I.boundary M, h (t, x) ∈ J.boundary N) :
    degreeModTwo I J f = degreeModTwo I J g := by
  obtain ⟨p, hp, hpf, hpg⟩ := (dense_isRegularValue_inter hdim hf hg).nonempty
  obtain ⟨V, hV, H⟩ := exists_mem_nhds_modEq_of_homotopy hdim h hb (Filter.univ_mem (f := 𝓝 p))
    (fun x _ ↦ hf x) fun x _ ↦ hg x
  have h1 := Nat.even_iff.1
    (H p ⟨mem_of_mem_nhds hV, hp⟩ p ⟨mem_of_mem_nhds hV, hp⟩ hpf hpg)
  rw [degreeModTwo_eq_of_isRegularValue hdim hf (fun x hx ↦ by simpa using hb 0 x hx) hp hpf,
    degreeModTwo_eq_of_isRegularValue hdim hg (fun x hx ↦ by simpa using hb 1 x hx) hp hpg]
  refine (ZMod.natCast_eq_natCast_iff _ _ _).2 ?_
  change _ % 2 = _ % 2
  omega

/-- **Maps of nonzero degree modulo 2 are onto.** Let `f` be a continuous map from a compact
manifold to a connected manifold of the same dimension, joined to a smooth map `g` by a homotopy of
maps that map the boundary to the boundary. If the degree modulo 2 of `g` is not zero, then `f` is
surjective. -/
theorem surjective_of_degreeModTwo_ne_zero [PreconnectedSpace N]
    (hdim : finrank ℝ E = finrank ℝ E') {f g : C(M, N)} (hg : ContMDiff I J ∞ g)
    (h : f.Homotopy g) (hb : ∀ t, ∀ x ∈ I.boundary M, h (t, x) ∈ J.boundary N)
    (hdeg : degreeModTwo I J g ≠ 0) : Surjective f := by
  intro p
  by_contra hp
  have hV : (range f)ᶜ ∈ 𝓝 p := (isCompact_range f.continuous).isClosed.isOpen_compl.mem_nhds hp
  obtain ⟨V, hV', H⟩ := exists_mem_nhds_modEq_of_homotopy hdim h hb hV
    (fun x hx ↦ (hx (mem_range_self x)).elim) fun x _ ↦ hg x
  obtain ⟨y, ⟨hy, hyg, -⟩, hyV, hyr⟩ := (dense_isRegularValue_inter hdim hg hg).inter_nhds_nonempty
    (Filter.inter_mem hV' hV)
  have h1 := H y ⟨hyV, hy⟩ y ⟨hyV, hy⟩ (isRegularValue_of_notMem_range hyr) hyg
  have h2 : f ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ hyr ⟨x, hx⟩
  rw [h2, ncard_empty, zero_add] at h1
  refine hdeg ?_
  rw [degreeModTwo_eq_of_isRegularValue hdim hg (fun x hx ↦ by simpa using hb 1 x hx) hy hyg]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h1.two_dvd

/-- **The degree modulo 2 of a continuous map.** Every continuous map from a compact manifold
without boundary to a compact connected manifold without boundary of the same dimension is homotopic
to a smooth map, and all smooth maps in its homotopy class have the same degree modulo 2. -/
theorem exists_contMDiff_homotopic_and_existsUnique_degreeModTwo [CompactSpace N]
    [ConnectedSpace N] [J.Boundaryless] [BoundarylessManifold I M]
    (hdim : finrank ℝ E = finrank ℝ E') (f : C(M, N)) :
    (∃ g : C(M, N), ContMDiff I J ∞ g ∧ f.Homotopic g) ∧
      ∃! d : ZMod 2, ∀ g : C(M, N), ContMDiff I J ∞ g → f.Homotopic g → degreeModTwo I J g = d := by
  obtain ⟨g, hg, hfg⟩ := f.exists_contMDiff_homotopic (I := I) (J := J) (⊤ : ℕ∞)
  refine ⟨⟨g, hg, hfg⟩, degreeModTwo I J g, fun g' hg' hfg' ↦ ?_, fun d hd ↦ (hd g hg hfg).symm⟩
  obtain ⟨h⟩ := hfg'.symm.trans hfg
  refine degreeModTwo_eq_of_homotopy hdim hg' hg h fun t x hx ↦ ?_
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.elim

end TopComb.MetricVolume
