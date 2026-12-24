module

public import TopComb.Cech.DoubleCoverSimplyConnected
public import TopComb.Cech.DoubleCoverOrientation
public import TopComb.Manifold.WithBoundary

@[expose] public section

/-!
# Double covers of the interior of a manifold with boundary

If a manifold with boundary `X` has only trivial double covers, then so has its interior
(`Cech.TrivialDoubleCoversOn.compl_manifoldBoundary`): every point has arbitrarily small open
neighbourhoods whose interior points form an open half ball, or a ball. So the interior of a
Hausdorff manifold with boundary that has only trivial double covers is orientable
(`Cech.TrivialDoubleCoversOn.isOrientable_compl_manifoldBoundary`).
-/

noncomputable section

open Set Filter Topology

open scoped Manifold

namespace TopComb.Cech

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- **Half balls**: a point of a manifold with boundary has arbitrarily small open neighbourhoods
whose interior points form the image of a nonempty convex open set under an open embedding. -/
theorem exists_isOpenEmbedding_compl_manifoldBoundary (h : IsManifoldWithBoundaryOfDim X k) (x : X)
    {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ (V : Set X) (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) (j : S → X), IsOpen V ∧ x ∈ V ∧
      V ⊆ N ∧ IsOpen S ∧ Convex ℝ S ∧ S.Nonempty ∧ IsOpenEmbedding j ∧
      range j = V ∩ (manifoldBoundary X k)ᶜ := by
  obtain ⟨c, hx⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x
  have hT : c.target ∩ c.symm ⁻¹' interior N ∈ 𝓝 (c x) :=
    (c.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
      ⟨c.map_source hx, by simpa [c.left_inv hx] using mem_interior_iff_mem_nhds.2 hN⟩
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace (k + 1) → _) := ⟨rfl⟩
  rw [hind.nhds_eq_comap] at hT
  obtain ⟨T, hT, hTsub⟩ := mem_comap.1 hT
  obtain ⟨r, hr, hrT'⟩ := Metric.mem_nhds_iff.1 hT
  have hrT : ∀ q : EuclideanHalfSpace (k + 1), q.1 ∈ Metric.ball (c x).1 r →
      q ∈ c.target ∩ c.symm ⁻¹' interior N := fun q hq => hTsub (hrT' hq)
  let S : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball (c x).1 r ∩ {p | 0 < p 0}
  have hSo : IsOpen S := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).continuous)
  have hSc : Convex ℝ S := (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).isLinear 0)
  have hSn : S.Nonempty := by
    refine ⟨(c x).1 + (r / 2) • EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [abs_of_pos hr, hr]
    · have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) 0 = 1 := by simp
      have h2 : 0 ≤ (c x).1 0 := (c x).2
      change 0 < (c x).1 0 + r / 2 * (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) 0
      rw [h1, mul_one]
      exact add_pos_of_nonneg_of_pos h2 (half_pos hr)
  let j₀ : S → EuclideanHalfSpace (k + 1) := fun p => ⟨p.1, p.2.2.le⟩
  have hj₀ : IsOpenEmbedding j₀ := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val .subtypeVal, ?_⟩
    have : range j₀ = Subtype.val ⁻¹' S := by
      ext q
      exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hq => ⟨⟨q.1, hq⟩, rfl⟩⟩
    rw [this]
    exact hSo.preimage continuous_subtype_val
  have hj₀T : ∀ p : S, j₀ p ∈ c.target ∩ c.symm ⁻¹' interior N := fun p => hrT _ p.2.1
  have hj : IsOpenEmbedding fun p : S => c.symm (j₀ p) :=
    c.symm.isOpenEmbedding_restrict.comp (f := fun p : S => (⟨j₀ p, (hj₀T p).1⟩ : c.target))
      (.of_comp _ c.open_target.isOpenEmbedding_subtypeVal hj₀)
  refine ⟨c.source ∩ c ⁻¹' (Subtype.val ⁻¹' Metric.ball (c x).1 r), S, _,
    c.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨hx, Metric.mem_ball_self hr⟩, ?_, hSo, hSc, hSn, hj, ?_⟩
  · rintro y ⟨hy, hyr⟩
    have := (hrT _ hyr).2
    rw [mem_preimage, c.left_inv hy] at this
    exact interior_subset this
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      have h1 := c.map_target (hj₀T p).1
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · rw [mem_preimage, c.right_inv (hj₀T p).1]
        exact p.2.1
      · rw [mem_compl_iff, mem_manifoldBoundary_iff_of_chart h c h1, c.right_inv (hj₀T p).1]
        exact p.2.2.ne'
    · rintro ⟨⟨hy, hyr⟩, hyb⟩
      rw [mem_compl_iff, mem_manifoldBoundary_iff_of_chart h c hy] at hyb
      exact ⟨⟨(c y).1, hyr, lt_of_le_of_ne (c y).2 (Ne.symm hyb)⟩, c.left_inv hy⟩

/-- **The interior of a manifold with boundary with only trivial double covers** has only trivial
double covers. -/
theorem TrivialDoubleCoversOn.compl_manifoldBoundary (hT : TrivialDoubleCoversOn (univ : Set X))
    (h : IsManifoldWithBoundaryOfDim X k) : TrivialDoubleCoversOn (manifoldBoundary X k)ᶜ := by
  refine .of_extension (isClosed_manifoldBoundary h).isOpen_compl isOpen_univ (subset_univ _)
    (fun x _ N hN => ?_) hT
  obtain ⟨V, S, j, hV, hxV, hVN, hSo, hSc, ⟨s, hs⟩, hj, hjV⟩ :=
    exists_isOpenEmbedding_compl_manifoldBoundary h x hN
  refine ⟨V, hV, hxV, hVN, ?_, ?_⟩
  · have := isConnected_iff_connectedSpace.1 (hSc.isConnected ⟨s, hs⟩)
    rw [← hjV]
    exact isConnected_range hj.continuous
  · have h1 : TrivialDoubleCoversOn (univ : Set S) := by
      refine .of_image hSo.isOpenEmbedding_subtypeVal ?_
      rw [image_univ, Subtype.range_coe]
      exact trivialDoubleCoversOn_of_starConvex hSo hs (hSc.starConvex hs)
    rw [← hjV, ← image_univ]
    exact h1.image hj

/-- The interior of a manifold with boundary of dimension `k + 1` is locally Euclidean. -/
theorem isLocallyEuclidean_compl_manifoldBoundary (h : IsManifoldWithBoundaryOfDim X k) :
    IsLocallyEuclidean (k + 1) ((manifoldBoundary X k)ᶜ : Set X) := by
  refine isLocallyEuclidean_iff.2 fun ⟨x, hx⟩ => ?_
  have ho := (isClosed_manifoldBoundary h).isOpen_compl
  refine .of_map ho.isOpenEmbedding_subtypeVal ?_
  obtain ⟨V, S, j, hV, hxV, hVN, hSo, hSc, hs, hj, hjV⟩ :=
    exists_isOpenEmbedding_compl_manifoldBoundary h x univ_mem
  obtain ⟨p, hp⟩ : x ∈ range j := hjV ▸ ⟨hxV, hx⟩
  change IsLocallyEuclideanAt x (k + 1)
  rw [← hp]
  exact IsLocallyEuclideanAt.map hj
    (.of_map hSo.isOpenEmbedding_subtypeVal (isLocallyEuclideanAt_euclideanSpace _))

/-- **The interior of a Hausdorff manifold with boundary with only trivial double covers is
orientable.** -/
theorem TrivialDoubleCoversOn.isOrientable_compl_manifoldBoundary [T2Space X]
    (hT : TrivialDoubleCoversOn (univ : Set X)) (h : IsManifoldWithBoundaryOfDim X k) :
    IsOrientable ℤ (k + 1) ((manifoldBoundary X k)ᶜ : Set X) := by
  have hE := isLocallyEuclidean_compl_manifoldBoundary h
  have := hE.locallyCompactSpace
  refine TrivialDoubleCoversOn.isOrientable ?_ hE
  refine .of_image (isClosed_manifoldBoundary h).isOpen_compl.isOpenEmbedding_subtypeVal ?_
  rw [image_univ, Subtype.range_coe]
  exact hT.compl_manifoldBoundary h

end TopComb.Cech
