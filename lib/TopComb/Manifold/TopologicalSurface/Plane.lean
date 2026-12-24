module

public import TopComb.Manifold.TopologicalSurface.Ends
public import TopComb.Manifold.TopologicalSurface.Neighborhoods
public import TopComb.Manifold.TopologicalSurface.PlaneUnion
public import TopComb.Manifold.TopologicalSurface.SphereDisk
public import TopComb.TransformationGroups.ConeModels
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCollar

/-!
# Noncompact surfaces without first cohomology

**Theorem** (`TopComb.Surface.nonempty_homeomorph_plane_of_subsingleton_cohomology_one`). A
connected second countable Hausdorff surface `M` without boundary that is not compact and has
`Ȟ¹(M; ℤ₂) = 0` is homeomorphic to the plane.

Every compact subset of `M` lies in the interior of a compact connected surface `Q ⊆ M` with
connected complement (`TopComb.Surface.exists_filling`). Then `Ȟ¹(Q; ℤ₂) = 0`
(`TopComb.Surface.trivialDoubleCoversOn_of_isPreconnected_compl`), so that `Q` is a disc
(`TopComb.Surface.exists_isOpenEmbedding_of_hasHalfCharts`). Hence every compact subset of `M` lies
in an open set homeomorphic to the plane, and `M` is homeomorphic to the plane by
`TopComb.Surface.nonempty_homeomorph_complex_of_forall_isCompact`.
-/

@[expose] public section

open Set Topology Function Filter

noncomputable section

universe u

namespace TopComb.Surface

/-- The plane is a surface. -/
theorem isManifoldWithBoundaryOfDim_complex : IsManifoldWithBoundaryOfDim ℂ 1 :=
  (isManifoldWithBoundaryOfDim_congr Complex.orthonormalBasisOneI.repr.toHomeomorph).2
    isManifoldWithBoundaryOfDim_euclideanSpace

/-- **The half-plane.** The set `{z | im z ≤ 0}` is homeomorphic to `EuclideanHalfSpace 2`. -/
def lowerHalfPlane : {z : ℂ | z.im ≤ 0} ≃ₜ EuclideanHalfSpace 2 where
  toFun z := ⟨!₂[-(z : ℂ).im, (z : ℂ).re], by simpa using neg_nonneg.2 z.2⟩
  invFun v := ⟨⟨v.1 1, -v.1 0⟩, neg_nonpos.2 v.2⟩
  left_inv z := by ext; simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Complex.continuous_im.comp continuous_subtype_val).neg
    · exact Complex.continuous_re.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ i, Continuous fun v : EuclideanHalfSpace 2 => v.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact continuous_mkPair.comp ((h 1).prodMk (h 0).neg)

section Charts

variable {M : Type u} [TopologicalSpace M]

/-- **Invariance of domain in surfaces.** A continuous injection of the plane into a surface without
boundary is an open embedding. -/
theorem isOpenEmbedding_of_injective (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) {f : ℂ → M} (hf : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hi (isOpenMap_iff_nhds_le.2 fun z => ?_)
  obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart h (x := f z) (by simp [hb]) isOpen_univ (mem_univ _)
  let W : Set ℂ := f ⁻¹' range φ
  have hW : IsOpen W := h1.isOpen_range.preimage hf
  have hzW : z ∈ W := ⟨0, h2⟩
  choose! g hg using fun w (hw : w ∈ W) => (hw : ∃ y, φ y = f w)
  have hgc : ContinuousOn g W := by
    rw [h1.isEmbedding.isInducing.continuousOn_iff]
    exact hf.continuousOn.congr hg
  have hgi : InjOn g W := fun a ha b hb hab => hi (by rw [← hg a ha, ← hg b hb, hab])
  intro S hS
  obtain ⟨T, hT, hTo, hzT⟩ := mem_nhds_iff.1 hS
  have h3 := (hTo.inter hW).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    (hgc.mono inter_subset_right) (hgi.mono inter_subset_right) rfl
  refine mem_of_superset ((h1.isOpenMap _ h3).mem_nhds ⟨g z, ⟨z, ⟨hzT, hzW⟩, rfl⟩, hg z hzW⟩) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [hg w hw.2]
  exact hT hw.1

/-- A closed subset with half-plane charts of a surface without boundary is a surface with
boundary. -/
theorem HasHalfCharts.isManifoldWithBoundaryOfDim (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) {Q : Set M} (hQ : HasHalfCharts Q) :
    IsManifoldWithBoundaryOfDim Q 1 := by
  have key : ∀ {ψ : ℂ → M}, IsOpenEmbedding ψ → IsManifoldWithBoundaryOfDim (ψ ⁻¹' Q) 1 →
      ∀ x : Q, (x : M) ∈ range ψ → ∃ U : Set Q, IsOpen U ∧ x ∈ U ∧
        IsManifoldWithBoundaryOfDim U 1 := by
    intro ψ hψ hY x hx
    have h1 : IsOpenEmbedding (Q.restrictPreimage ψ) := hψ.restrictPreimage Q
    refine ⟨range (Q.restrictPreimage ψ), h1.isOpen_range, ?_,
      (isManifoldWithBoundaryOfDim_congr h1.isEmbedding.toHomeomorph).1 hY⟩
    obtain ⟨z, hz⟩ := hx
    exact ⟨⟨z, by rw [mem_preimage, hz]; exact x.2⟩, Subtype.ext hz⟩
  refine isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun x => ?_
  by_cases hx : (x : M) ∈ interior Q
  · obtain ⟨φ, h1, h2, h3, -⟩ := exists_planeChart h (x := (x : M)) (by simp [hb])
      isOpen_interior hx
    refine key h1 ?_ x ⟨0, h2⟩
    have h4 : φ ⁻¹' Q = univ := eq_univ_of_forall fun z =>
      (interior_subset (h3 ⟨z, rfl⟩) : φ z ∈ Q)
    rw [h4]
    exact isManifoldWithBoundaryOfDim_complex.subtype isOpen_univ
  · obtain ⟨ψ, h1, h2, h3⟩ := hQ x ⟨subset_closure x.2, hx⟩
    refine key h1 ?_ x ⟨0, h2⟩
    have h4 : ψ ⁻¹' Q = {z | z.im ≤ 0} := Set.ext h3
    rw [h4]
    exact (isManifoldWithBoundaryOfDim_congr lowerHalfPlane).2
      isManifoldWithBoundaryOfDim_euclideanHalfSpace

/-- **Discs in surfaces.** Let `M` be a connected surface without boundary, not compact, and `Q ⊆ M`
a nonempty compact connected set with half-plane charts that has only trivial double covers. Then
the interior of `Q` is contained in an open subset of `M` homeomorphic to the plane. -/
theorem exists_isOpenEmbedding_of_hasHalfCharts [T2Space M] [ConnectedSpace M] [NoncompactSpace M]
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : manifoldBoundary M 1 = ∅) {Q : Set M}
    (hQ : HasHalfCharts Q) (hc : IsCompact Q) (hp : IsPreconnected Q) (hne : Q.Nonempty)
    (hT : Cech.TrivialDoubleCoversOn (univ : Set Q)) :
    ∃ χ : ℂ → M, IsOpenEmbedding χ ∧ interior Q ⊆ range χ := by
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 ⟨hne, hp⟩
  have hm := hQ.isManifoldWithBoundaryOfDim h hb
  rcases disk_or_sphere_of_trivialDoubleCovers hm hT with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨k, hk, hkr⟩ : ∃ k : ℂ → ℂ, IsOpenEmbedding k ∧ range k = Metric.ball 0 1 :=
      ⟨OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl,
        by rw [← image_univ]; exact OpenPartialHomeomorph.univUnitBall.image_source_eq_target⟩
    have hk1 : ∀ z, k z ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
      Metric.ball_subset_closedBall (hkr.subset ⟨z, rfl⟩)
    let χ : ℂ → M := fun z => (e.symm ⟨k z, hk1 z⟩ : M)
    refine ⟨χ, isOpenEmbedding_of_injective h hb (continuous_subtype_val.comp
      (e.symm.continuous.comp (hk.continuous.subtype_mk _))) fun a b hab => hk.injective
        (congrArg Subtype.val (e.symm.injective (Subtype.ext hab))), fun x hx => ?_⟩
    obtain ⟨φ, h1, h2, h3, -⟩ := exists_planeChart h (x := x) (by simp [hb]) isOpen_interior hx
    let f : ℂ → ℂ := fun z => (e ⟨φ z, interior_subset (h3 ⟨z, rfl⟩)⟩ : ℂ)
    have hf : Continuous f := continuous_subtype_val.comp (e.continuous.comp
      (h1.continuous.subtype_mk _))
    have hfi : Injective f := fun a b hab => h1.injective
      (congrArg Subtype.val (e.injective (Subtype.ext hab)))
    have hfo := (hf.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ) hfi rfl).isOpen_range
    have hsub : range f ⊆ Metric.ball 0 1 := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      exact interior_maximal (by rintro _ ⟨z, rfl⟩; exact (e _).2) hfo
    obtain ⟨z, hz⟩ := hkr.symm.subset (hsub ⟨0, rfl⟩)
    refine ⟨z, ?_⟩
    have h4 : (⟨k z, hk1 z⟩ : Disk) = e ⟨φ 0, interior_subset (h3 ⟨0, rfl⟩)⟩ := Subtype.ext hz
    change (e.symm ⟨k z, hk1 z⟩ : M) = x
    rw [h4, e.symm_apply_apply]
    exact h2
  · -- `Q` is open and closed
    exfalso
    have hbQ := manifoldBoundary_eq_empty_of_sphere e
    have ho : IsOpen Q := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart hm (x := ⟨x, hx⟩) (by simp [hbQ]) isOpen_univ
        (mem_univ _)
      have h3 := isOpenEmbedding_of_injective h hb (continuous_subtype_val.comp h1.continuous)
        (Subtype.val_injective.comp h1.injective)
      refine mem_of_superset (h3.isOpen_range.mem_nhds ⟨0, by simp [h2]⟩) ?_
      rintro _ ⟨z, rfl⟩
      exact (φ z).2
    exact noncompact_univ M ((IsClopen.eq_univ ⟨hc.isClosed, ho⟩ hne) ▸ hc)

/-- A surface without boundary is locally Euclidean of dimension two. -/
theorem isLocallyEuclidean_of_manifoldBoundary_eq_empty (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) : Cech.IsLocallyEuclidean 2 M :=
  Cech.isLocallyEuclidean_iff.2 fun x => by
    obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart h (x := x) (by simp [hb]) isOpen_univ
      (mem_univ _)
    let e := Complex.orthonormalBasisOneI.repr.toHomeomorph
    exact ⟨φ ∘ e.symm, h1.comp e.symm.isOpenEmbedding, e 0, by simp [h2]⟩

end Charts

/-- The plane, for spaces in the lowest universe. -/
theorem nonempty_homeomorph_complex_aux {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : manifoldBoundary M 1 = ∅)
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) : Nonempty (M ≃ₜ ℂ) := by
  have hX := isLocallyEuclidean_of_manifoldBoundary_eq_empty h hb
  have := hX.locallyCompactSpace
  have := hX.locallyConnectedSpace
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isLocallyEuclideanAt (Cech.isLocallyEuclidean_iff.1 hX)
  refine nonempty_homeomorph_complex_of_forall_isCompact fun A hA => ?_
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_compact_neighborhood h hb hA
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_filling (fun K V R hK hV hR hVR hu =>
    exists_isCompact_of_trivialDoubleCovers_onePoint (trivialDoubleCoversOn_onePoint hT) hK
      hK.isClosed hV hR hVR hu) p1 p2 p3
  obtain ⟨χ, h1, h2⟩ := exists_isOpenEmbedding_of_hasHalfCharts h hb
    (p5.of_filling p1.isClosed q1 q2.isClosed q5) q2 q3 (p3.mono q1)
    (trivialDoubleCoversOn_of_isPreconnected_compl hT q2 q4)
  exact ⟨χ, h1, (p4.trans (interior_mono q1)).trans h2⟩

section Plane

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [NoncompactSpace M]

/-- **Recognition of the plane by double covers.** A connected second countable Hausdorff surface
without boundary that is not compact and has only trivial double covers is homeomorphic to the
plane. -/
theorem nonempty_homeomorph_complex_of_trivialDoubleCovers (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Nonempty (M ≃ₜ ℂ) := by
  let b := TopologicalSpace.countableBasis M
  have hbi : Injective fun x : M => {n : b | x ∈ (n : Set M)} := fun x y hxy => by
    by_contra hne
    obtain ⟨U, V, hU, -, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨n, hn, hxn, hnU⟩ :=
      (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hxU hU
    have h1 : y ∈ n := (Set.ext_iff.1 hxy ⟨n, hn⟩).1 hxn
    exact disjoint_left.1 hUV (hnU h1) hyV
  have : Small.{0} M := small_of_injective hbi
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  have : NoncompactSpace (Shrink.{0} M) := by
    rw [← not_compactSpace_iff]
    intro h'
    exact not_compactSpace_iff.2 ‹NoncompactSpace M› e.compactSpace
  obtain ⟨k⟩ := nonempty_homeomorph_complex_aux ((isManifoldWithBoundaryOfDim_congr e).2 h)
    (by rw [← preimage_manifoldBoundary_of_homeomorph e, hb, preimage_empty])
    (Word.trivialDoubleCoversOn_congr e.symm hT)
  exact ⟨e.symm.trans k⟩

/-- **The plane.** A connected second countable Hausdorff surface `M` without boundary that is not
compact and has `Ȟ¹(M; ℤ₂) = 0` is homeomorphic to the plane (used in Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.8.5 (p. 208)). -/
theorem nonempty_homeomorph_plane_of_subsingleton_cohomology_one
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : manifoldBoundary M 1 = ∅)
    (hM : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have := (isLocallyEuclidean_of_manifoldBoundary_eq_empty h hb).locallyCompactSpace
  obtain ⟨e⟩ := nonempty_homeomorph_complex_of_trivialDoubleCovers h hb
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one hM)
  exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph⟩

end Plane

end TopComb.Surface
