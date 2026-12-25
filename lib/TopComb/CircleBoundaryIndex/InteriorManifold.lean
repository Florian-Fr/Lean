module

public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleBoundaryIndex.EquivariantCollar
public import TauCeti.Geometry.Manifold.ModelTransport.Interior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

@[expose] public section

/-!
# The interior of a manifold with boundary

* `TopComb.exists_interiorManifold`: the interior of a compact smooth `G`-manifold `W` with boundary
  `S` is a smooth `G`-manifold modelled on a vector space, and an equivariant smooth collar of `W`
  gives an equivariant smooth open collar of the interior over `S`.
-/

noncomputable section

open Set Function Manifold Topology Module Filter TauCeti
open TopComb.Whitney

open scoped ContDiff Manifold

namespace TopComb

/-- A continuous map `f` into a manifold is smooth if `e ∘ f` is smooth for a local diffeomorphism
`e`. -/
theorem contMDiffWithinAt_of_comp_isLocalDiffeomorphAt {E E' F H H' K A M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace K] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {J : ModelWithCorners ℝ F K} [TopologicalSpace A] [ChartedSpace K A] [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {e : M → N} {f : A → M} {s : Set A}
    {a : A} (he : IsLocalDiffeomorphAt I I' ∞ e (f a)) (hf : ContinuousWithinAt f s a)
    (h : ContMDiffWithinAt J I' ∞ (e ∘ f) s a) : ContMDiffWithinAt J I ∞ f s a := by
  have h1 : ContMDiffWithinAt J I ∞ (he.localInverse ∘ (e ∘ f)) s a :=
    ContMDiffAt.comp_contMDiffWithinAt a he.contMDiffAt_localInverse h
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hf.eventually he.localInverse_eventuallyEq_left] with b hb
    exact hb.symm
  · exact he.localInverse_eventuallyEq_left.self_of_nhds.symm

variable {EG HG G : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W]
  [MulAction G W] [ContMDiffSMul I (𝓡∂ (m + 1)) ∞ G W]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] [T2Space S] [CompactSpace S] [Nonempty S]
  [MulAction G S] [ContMDiffSMul I (𝓡 m) ∞ G S] {j : S → W}

include I in
/-- **The interior of a compact manifold with boundary.** Let `W` be a compact smooth `G`-manifold
with boundary and `j : S → W` an equivariant smooth embedding with image `∂W`. There are a smooth
`G`-manifold `X` modelled on `ℝᵐ⁺¹`, an equivariant open embedding `e : X → W` onto the interior,
which is a local diffeomorphism, and a collar of `W` which starts at `j` and which gives smooth
equivariant open collars of `X`. -/
theorem exists_interiorManifold
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) (hjG : ∀ (g : G) y, j (g • y) = g • j y) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X)
      (_ : MulAction G X) (_ : Nonempty X) (e : X → W) (c : ClosedCollar W S)
      (he : IsOpenEmbedding e) (hr : range e = {x | 0 < c.dist x}),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ X ∧
      ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ G X ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ e ∧
      (∀ (g : G) x, e (g • x) = g • e x) ∧ (∀ y, c.incl y = j y) ∧
      c.boundary = (𝓡∂ (m + 1)).boundary W ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (h : ε ≤ c.size),
        ((c.shrink hε h).interior he hr).IsSmooth
          (E := EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) ∧
        ((c.shrink hε h).interior he hr).IsEquivariant G := by
  obtain ⟨f, r, ε, κ, hf, hf0, hfb, hfG, hε, hr, hrj, hrG, hκ, hκq, hκx, hκG⟩ :=
    exists_equivariant_smoothCollar I hj hjb hjG
  let O : TopologicalSpace.Opens W := ⟨(𝓡∂ (m + 1)).interior W,
    (𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)⟩
  have hO : ∀ x : W, x ∈ O ↔ 0 < f x := fun x ↦ by
    refine Iff.trans ?_ (hf0 x).lt_iff_ne'.symm
    rw [Ne, hfb]
    exact (𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x
  have : BoundarylessManifold (𝓡∂ (m + 1)) O := ⟨fun x ↦
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  have : IsManifold (𝓡∂ (m + 1)) 1 O := .of_le (n := ∞) (by simp)
  let a : MulAction G O :=
    { smul := fun g x ↦ ⟨g • x.1, (hO _).2 ((hfG g x.1).symm ▸ (hO _).1 x.2)⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h x.1) }
  let X := BoundarylessModel (𝓡∂ (m + 1)) O
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X :=
    BoundarylessModel.interiorChartedSpace (𝓡∂ (m + 1))
  let _ : MulAction G X := a
  let D := (BoundarylessModel.interiorDiffeomorph (𝓡∂ (m + 1)) (M := O) ∞).symm
  let e : X → W := Subtype.val ∘ D
  have hD : ⇑D = (BoundarylessModel.homeomorph (𝓡∂ (m + 1)) O).symm :=
    BoundarylessModel.coe_interiorDiffeomorph_symm _ _
  have he : IsOpenEmbedding e := O.isOpen.isOpenEmbedding_subtypeVal.comp
    (hD ▸ (BoundarylessModel.homeomorph (𝓡∂ (m + 1)) O).symm.isOpenEmbedding)
  have hr' : range e = {x | 0 < f x} := by
    rw [range_comp, show range D = univ from D.surjective.range_eq, image_univ, Subtype.range_coe]
    exact Set.ext hO
  have hed : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ e :=
    fun x ↦ (D.isLocalDiffeomorph x).comp (hg := isLocalDiffeomorph_subtype_val _)
  have heG : ∀ (g : G) x, e (g • x) = g • e x := fun g x ↦ by
    change (D (g • x) : O).1 = g • (D x : O).1
    rw [hD, BoundarylessModel.coe_homeomorph_symm]
    rfl
  let c : ClosedCollar W S :=
    { dist := f
      proj := r
      size := ε
      param := κ
      continuous_dist := hf.continuous
      dist_nonneg := hf0
      size_pos := hε
      continuousOn_proj := hr.continuousOn
      continuousOn_param := hκ.continuousOn
      dist_param := fun t y h₀ h₁ ↦ (hκq (t, y) h₀ h₁).1
      proj_param := fun t y h₀ h₁ ↦ (hκq (t, y) h₀ h₁).2
      param_dist := hκx }
  have hX : Nonempty X := by
    obtain ⟨x, -⟩ := c.exists_param_eq hr' (Classical.arbitrary S) (half_pos hε) (half_lt_self hε)
    exact ⟨x⟩
  have hXm : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ X :=
    BoundarylessModel.instIsManifoldInteriorChartedSpace (𝓡∂ (m + 1))
  refine ⟨X, inferInstance, inferInstance, inferInstance, hX, e, c, he, hr', hXm, ⟨fun p ↦ ?_⟩,
    hed, heG, fun y ↦ ?_, Set.ext hfb, fun δ hδ h ↦ ⟨⟨?_, ?_, ?_⟩, ⟨fun g x ↦ ?_, fun g x hx ↦ ?_⟩⟩⟩
  · have h1 : (e ∘ fun p : G × X ↦ p.1 • p.2) = fun p ↦ p.1 • e p.2 :=
      funext fun p ↦ heG p.1 p.2
    have h2 : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (𝓡∂ (m + 1)) ∞
        (e ∘ fun p : G × X ↦ p.1 • p.2) :=
      h1 ▸ contMDiff_fst.smul (hed.contMDiff.comp contMDiff_snd)
    exact contMDiffWithinAt_of_comp_isLocalDiffeomorphAt (hed _)
      (he.isEmbedding.continuous_iff.2 h2.continuous).continuousWithinAt (h2 p)
  · change κ (0, y) = j y
    have h1 : f (j y) = 0 := (hfb _).2 (hjb ▸ mem_range_self y : j y ∈ (𝓡∂ (m + 1)).boundary W)
    have h2 := hκx (j y) (h1.trans_lt hε)
    rwa [h1, hrj] at h2
  · exact (hf.comp hed.contMDiff).contMDiffOn
  · exact hr.comp hed.contMDiff.contMDiffOn fun x hx ↦ (show f (e x) < δ from hx).trans_le h
  · intro q hq
    have h1 : EqOn (e ∘ ((c.shrink hδ h).interior he hr').param) κ {q | 0 < q.1 ∧ q.1 < δ} :=
      fun p hp ↦ (c.shrink hδ h).apply_param_interior he hr' p.2 hp.1 hp.2
    refine contMDiffWithinAt_of_comp_isLocalDiffeomorphAt (hed _)
      (((c.shrink hδ h).interior he hr').continuousOn_param q hq) ?_
    refine ((hκ q ⟨hq.1.le, hq.2.trans_le h⟩).mono fun p hp ↦ ?_).congr h1 (h1 hq)
    exact ⟨hp.1.le, hp.2.trans_le h⟩
  · exact (congrArg f (heG g x)).trans (hfG g _)
  · exact (congrArg r (heG g x)).trans (hrG g _ ((show f (e x) < δ from hx).trans_le h))

end TopComb
