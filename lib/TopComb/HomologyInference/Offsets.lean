module

public import TopComb.MetricThickening.Reach
public import TopComb.Morse.FreePair
public import TopComb.Nerve.TwoOutOfThree
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Offsets of sets of positive reach

Let `X ⊆ ℝᵈ` be a set of reach at least `τ`. The nearest-point projection of the open
`τ`-neighbourhood moves every point along a segment to `X`. Hence every set `U` between `X` and this
neighbourhood that contains with a point the segment to its nearest point deformation retracts to
`X`.

* `TopComb.HomologyInference.deformsOnto_of_segment_subset`: this criterion.
* `TopComb.HomologyInference.deformsOnto_thickening`: the open offset of radius `r` deformation
  retracts to `X` for `0 < r ≤ τ`.
* `TopComb.HomologyInference.deformsOnto_cthickening`: so does the closed offset of radius `r` for
  `0 ≤ r < τ`.
* `TopComb.HomologyInference.exists_homotopyEquiv_inclusion`: if two sets deformation retract to
  the same subset, then the inclusion of one into the other is a homotopy equivalence. In particular
  the inclusions between offsets of radius less than `τ` are homotopy equivalences.

The reach is due to H. Federer, *Curvature measures* (1959).
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped unitInterval ContinuousMap

namespace TopComb.HomologyInference

variable {d : ℕ} {X U : Set (EuclideanSpace ℝ (Fin d))} {τ r : ℝ}

/-- The points of the segment from `y` to its nearest point `p` in a set are at most as far from
the set as `y`, and they are at distance `t * dist y p` from `p`. -/
theorem dist_lineMap_proj (y p : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    dist (AffineMap.lineMap p y t) p = t * dist y p := by
  rw [dist_lineMap_left, Real.norm_of_nonneg ht, dist_comm p y]

/-- **Deformation along the nearest-point projection.** Let `X` have reach at least `τ`, and let `U`
be a set between `X` and the open `τ`-neighbourhood of `X`. If `U` contains with every point the
segment to its nearest point in `X`, then `X` is a strong deformation retract of `U`. -/
theorem deformsOnto_of_segment_subset (h : HasReachAtLeast X τ) (hXU : X ⊆ U)
    (hU : U ⊆ thickening τ X)
    (hseg : ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (h.proj u) u t ∈ U) :
    DeformsOnto U X := by
  have hpc : Continuous fun u : U => h.proj u :=
    h.continuousOn_proj.comp_continuous continuous_subtype_val fun u => hU u.2
  refine ⟨hXU, ⟨fun p => ⟨AffineMap.lineMap (h.proj p.2) (p.2 : EuclideanSpace ℝ (Fin d))
    (1 - (p.1 : ℝ)), hseg _ p.2.2 _ ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩⟩, ?_⟩,
    fun z => ?_, fun z => ?_, fun t z hz => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    have := hpc.comp (continuous_snd (X := I))
    have h1 : Continuous fun p : I × U => h.proj p.2 := this
    fun_prop
  · exact Subtype.ext (by simp)
  · simpa using h.proj_mem (hU z.2)
  · have hτ : 0 < τ := by
      obtain ⟨p, -, hp⟩ := mem_thickening_iff.1 (hU z.2)
      exact dist_nonneg.trans_lt hp
    exact Subtype.ext (by simp [h.proj_eq_self hτ hz])

/-- **Open offsets.** For a set `X` of reach at least `τ` and `0 < r ≤ τ`, the open offset of `X` of
radius `r` deformation retracts to `X`. -/
theorem deformsOnto_thickening (h : HasReachAtLeast X τ) (hr : 0 < r) (hrτ : r ≤ τ) :
    DeformsOnto (thickening r X) X := by
  have hsub := thickening_mono hrτ X
  refine deformsOnto_of_segment_subset h (self_subset_thickening hr X) hsub fun u hu t ht => ?_
  obtain ⟨p, hp, hpu⟩ := mem_thickening_iff.1 hu
  refine mem_thickening_iff.2 ⟨h.proj u, h.proj_mem (hsub hu), ?_⟩
  rw [dist_lineMap_proj _ _ ht.1]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt
    ((h.proj_dist_le (hsub hu) hp).trans_lt hpu)

/-- The nearest point of a point of the closed offset of radius `r < τ` is at distance at most
`r`. -/
theorem dist_proj_le_of_mem_cthickening (h : HasReachAtLeast X τ) (hr : 0 ≤ r) (hrτ : r < τ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ cthickening r X) : dist u (h.proj u) ≤ r := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  obtain ⟨p, hp, hpu⟩ := mem_thickening_iff.1
    (cthickening_subset_thickening' (hr.trans_lt hs) hs X hu)
  exact (h.proj_dist_le (cthickening_subset_thickening' (hr.trans_lt hrτ) hrτ X hu) hp).trans
    hpu.le

/-- **Closed offsets.** For a set `X` of reach at least `τ` and `0 ≤ r < τ`, the closed offset of
`X` of radius `r` deformation retracts to `X`. -/
theorem deformsOnto_cthickening (h : HasReachAtLeast X τ) (hr : 0 ≤ r) (hrτ : r < τ) :
    DeformsOnto (cthickening r X) X := by
  have hsub := cthickening_subset_thickening' (hr.trans_lt hrτ) hrτ X
  refine deformsOnto_of_segment_subset h (self_subset_cthickening X) hsub fun u hu t ht => ?_
  refine mem_cthickening_of_dist_le _ (h.proj u) _ _ (h.proj_mem (hsub hu)) ?_
  rw [dist_lineMap_proj _ _ ht.1]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans
    (dist_proj_le_of_mem_cthickening h hr hrτ hu)

/-- If two subsets `U ⊆ V` of a space deformation retract to the same set `Y`, then the inclusion
`U → V` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_inclusion {Z : Type*} [TopologicalSpace Z] {Y U V : Set Z}
    (hU : DeformsOnto U Y) (hV : DeformsOnto V Y) (hUV : U ⊆ V) :
    ∃ e : U ≃ₕ V, e.toFun = ContinuousMap.inclusion hUV :=
  Nerve.exists_homotopyEquiv_of_comp_right hU.exists_homotopyEquiv
    (g := ContinuousMap.inclusion hUV) hV.exists_homotopyEquiv

/-- **Inclusions between offsets.** For a set `X` of reach at least `τ` and `0 < r ≤ s ≤ τ`, the
inclusion of the open offset of radius `r` into that of radius `s` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_thickening (h : HasReachAtLeast X τ) {s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (hs : s ≤ τ) :
    ∃ e : thickening r X ≃ₕ thickening s X,
      e.toFun = ContinuousMap.inclusion (thickening_mono hrs X) :=
  exists_homotopyEquiv_inclusion (deformsOnto_thickening h hr (hrs.trans hs))
    (deformsOnto_thickening h (hr.trans_le hrs) hs) _

/-- For a set `X` of reach at least `τ` and `0 ≤ r ≤ s < τ`, the inclusion of the closed offset of
radius `r` into that of radius `s` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_cthickening (h : HasReachAtLeast X τ) {s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hs : s < τ) :
    ∃ e : cthickening r X ≃ₕ cthickening s X,
      e.toFun = ContinuousMap.inclusion (cthickening_mono hrs X) :=
  exists_homotopyEquiv_inclusion (deformsOnto_cthickening h hr (hrs.trans_lt hs))
    (deformsOnto_cthickening h (hr.trans hrs) hs) _

end TopComb.HomologyInference
