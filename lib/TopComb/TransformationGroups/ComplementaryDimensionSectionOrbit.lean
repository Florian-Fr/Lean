module

public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
public import TopComb.TransformationGroups.ComplementaryDimensionSectionBundle
public import TopComb.TransformationGroups.ComplementaryDimensionSectionDuality
public import TopComb.TransformationGroups.OrthogonalSpaceOver

/-!
# One orbit carries the homology of the nonfixed points

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, the nonfixed points `θ(u, v)`, `u ≠ 0`, of a round ball of a split
chart deform onto the orbit `{θ(u, 0) : ‖u‖ = 1/2}`. Together with
`TopComb.SplitChart.isIso_singularHomology_ball` this shows that the inclusion of this orbit into
`M - M^G` is an isomorphism in integral singular homology.

## Main results

* `TopComb.puncturedRoundBallEquiv`: the points `(u, v)`, `u ≠ 0`, `‖u‖² + ‖v‖² < 1`, of a product
  of normed spaces deform onto the sphere `‖u‖ = 1/2`, `v = 0`.
* `TopComb.SplitChart.isIso_singularHomology_fiber`: the inclusion of the orbit, as a fibre of the
  orbit map of `M - M^G`, is an isomorphism in integral singular homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology MulAction Module TauCeti

namespace TopComb

section Deformation

variable (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The round ball without the points `(0, v)`.** -/
def PuncturedRoundBall : Type :=
  {p : V × W // p.1 ≠ 0 ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}

instance : TopologicalSpace (PuncturedRoundBall V W) :=
  inferInstanceAs (TopologicalSpace {p : V × W // p.1 ≠ 0 ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1})

/-- **The sphere of radius `1/2`.** -/
def HalfRadiusSphere : Type := {u : V // ‖u‖ = 1 / 2}

instance : TopologicalSpace (HalfRadiusSphere V) :=
  inferInstanceAs (TopologicalSpace {u : V // ‖u‖ = 1 / 2})

variable {V W}

/-- The factor `(1 - t) + t / (2 ‖u‖)` of the radial deformation. -/
def radialFactor (t : ℝ) (u : V) : ℝ := (1 - t) + t * (2 * ‖u‖)⁻¹

omit [NormedSpace ℝ V] in
theorem radialFactor_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {u : V} (hu : u ≠ 0) :
    0 < radialFactor t u := by
  have hu' : 0 < (2 * ‖u‖)⁻¹ := by have := norm_pos_iff.2 hu; positivity
  rcases h1.eq_or_lt with rfl | h
  · simpa [radialFactor] using hu
  · have := mul_nonneg h0 hu'.le
    rw [radialFactor]; linarith

theorem norm_radialFactor_smul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {u : V} (hu : u ≠ 0) :
    ‖radialFactor t u • u‖ = (1 - t) * ‖u‖ + t * (1 / 2) := by
  have hn := norm_ne_zero_iff.2 hu
  rw [norm_smul, Real.norm_of_nonneg (radialFactor_pos h0 h1 hu).le, radialFactor]
  field_simp

theorem radial_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {p : V × W} (hu : p.1 ≠ 0)
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1) :
    radialFactor t p.1 • p.1 ≠ 0 ∧
      ‖radialFactor t p.1 • p.1‖ ^ 2 + ‖(1 - t) • p.2‖ ^ 2 < 1 := by
  refine ⟨smul_ne_zero (radialFactor_pos h0 h1 hu).ne' hu, ?_⟩
  rw [norm_radialFactor_smul h0 h1 hu, norm_smul, Real.norm_of_nonneg (by linarith)]
  set a := ‖p.1‖
  set b := ‖p.2‖
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (a - 1 / 2), sq_nonneg b,
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - 1 / 2)),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg b)]

/-- The inclusion `u ↦ (u, 0)` of the sphere of radius `1/2`. -/
def halfRadiusSphereInclusion : C(HalfRadiusSphere V, PuncturedRoundBall V W) where
  toFun u := ⟨(u.1, 0), fun h => by
    have h₁ := u.2; rw [show u.1 = 0 from h, norm_zero] at h₁; norm_num at h₁, by
    change ‖u.1‖ ^ 2 + ‖(0 : W)‖ ^ 2 < 1
    rw [u.2, norm_zero]; norm_num⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem continuous_radialFactor :
    Continuous fun p : unitInterval × PuncturedRoundBall V W =>
      radialFactor (p.1 : ℝ) p.2.1.1 := by
  have h : Continuous fun p : unitInterval × PuncturedRoundBall V W => p.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (Continuous.inv₀ (continuous_const.mul h.norm) fun p => ?_))
  exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 p.2.2.1)

/-- The radial retraction `(u, v) ↦ u / (2 ‖u‖)`. -/
def halfRadiusSphereRetraction : C(PuncturedRoundBall V W, HalfRadiusSphere V) where
  toFun p := ⟨radialFactor 1 p.1.1 • p.1.1, by
    rw [norm_radialFactor_smul zero_le_one le_rfl p.2.1]; norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul ?_
      (continuous_fst.comp continuous_subtype_val)) _
    exact (continuous_radialFactor (V := V) (W := W)).comp
      (f := fun p => ((1 : unitInterval), p)) (by fun_prop)

/-- **The punctured round ball deforms onto the sphere of radius `1/2`.** -/
def puncturedRoundBallEquiv :
    ContinuousMap.HomotopyEquiv (HalfRadiusSphere V) (PuncturedRoundBall V W) where
  toFun := halfRadiusSphereInclusion
  invFun := halfRadiusSphereRetraction
  left_inv := by
    have h : halfRadiusSphereRetraction.comp (halfRadiusSphereInclusion (V := V) (W := W)) =
        ContinuousMap.id _ := by
      refine ContinuousMap.ext fun u => Subtype.ext ?_
      change radialFactor 1 u.1 • u.1 = u.1
      rw [radialFactor, u.2]
      norm_num
    rw [h]
  right_inv := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨(radialFactor (p.1 : ℝ) p.2.1.1 • p.2.1.1, (1 - (p.1 : ℝ)) • p.2.1.2),
        radial_mem p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2⟩
      continuous_toFun := ?_
      map_zero_left := fun p => Subtype.ext (Prod.ext ?_ ?_)
      map_one_left := fun p => Subtype.ext (Prod.ext ?_ ?_) }⟩
    · refine Continuous.subtype_mk (Continuous.prodMk (continuous_radialFactor.smul ?_) ?_) _
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · change radialFactor (0 : ℝ) p.1.1 • p.1.1 = p.1.1
      simp [radialFactor]
    · change (1 - (0 : ℝ)) • p.1.2 = p.1.2
      simp
    · rfl
    · change (1 - (1 : ℝ)) • p.1.2 = 0
      simp

end Deformation

/-- **The orbit map** `M - M^G → (M - M^G)/G`. -/
def nonFixedProj (G M : Type*) [Group G] [TopologicalSpace M] [MulAction G M] :
    C(nonFixed G M, orbitRel.Quotient G (nonFixed G M)) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

namespace SplitChart

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type} [TopologicalSpace M]
  [MulAction G M] {d m : ℕ} {x : M} (c : SplitChart G M d m x)

theorem mem_nonFixed_iff (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin m)) :
    c.θ (u, v) ∈ nonFixed G M ↔ u ≠ 0 := by
  rw [← SetLike.mem_coe, coe_nonFixed, mem_compl_iff, c.mem_fixedPoints_iff]

/-- **The orbit in a split chart**: `u ↦ θ(u, 0)` on the sphere `‖u‖ = 1/2`. -/
def orbitMap : C(HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1))), nonFixed G M) where
  toFun u := ⟨c.θ (u.1, 0), (c.mem_nonFixed_iff _ _).2 fun h => by
    have h₁ := u.2; rw [h, norm_zero] at h₁; norm_num at h₁⟩
  continuous_toFun := (c.isOpenEmbedding.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

/-- **The punctured ball in a split chart**, `D - M^G ≅ {(u, v) : u ≠ 0, ‖u‖² + ‖v‖² < 1}`. -/
def puncturedBallHomeomorph (hU : IsClosed (fixedPoints G M ∪ c.ballᶜ)) :
    PuncturedRoundBall (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin m)) ≃ₜ
      AlexanderDuality.complOpens hU := by
  have hmem : ∀ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m),
      c.θ p ∈ AlexanderDuality.complOpens hU ↔ p.1 ≠ 0 ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 := by
    rintro ⟨u, v⟩
    change c.θ (u, v) ∈ (fixedPoints G M ∪ c.ballᶜ)ᶜ ↔ _
    rw [compl_union, compl_compl, mem_inter_iff, mem_compl_iff, c.mem_fixedPoints_iff,
      c.mem_ball_iff]
  let f : PuncturedRoundBall (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin m)) →
      AlexanderDuality.complOpens hU := fun p => ⟨c.θ p.1, (hmem p.1).2 p.2⟩
  have h₁ : IsEmbedding fun p => (f p : M) :=
    c.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hf : IsEmbedding f := .of_comp
    ((c.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val h₁
  refine hf.toHomeomorphOfSurjective ?_
  rintro ⟨y, hy⟩
  have hy' : y ∈ c.ball := by
    have : y ∈ (fixedPoints G M ∪ c.ballᶜ)ᶜ := hy
    rw [compl_union, compl_compl] at this
    exact this.2
  obtain ⟨p, -, rfl⟩ := hy'
  exact ⟨⟨p, (hmem p).1 hy⟩, rfl⟩

theorem puncturedBallHomeomorph_apply (hU : IsClosed (fixedPoints G M ∪ c.ballᶜ))
    (p : PuncturedRoundBall (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin m))) :
    (c.puncturedBallHomeomorph hU p : M) = c.θ p.1 := rfl

/-- The complement of `M^G` as an open set and as an invariant subspace. -/
def complHomeomorph (hB : IsClosed (fixedPoints G M)) :
    AlexanderDuality.complOpens hB ≃ₜ nonFixed G M :=
  Homeomorph.setCongr coe_nonFixed.symm

omit [TopologicalSpace G] in
theorem complHomeomorph_apply (hB : IsClosed (fixedPoints G M))
    (y : AlexanderDuality.complOpens hB) : (complHomeomorph hB y : M) = y := rfl

/-- **The orbit in a split chart is a fibre of the orbit map**: the map `u ↦ θ(u, 0)` is a
homeomorphism of the sphere `‖u‖ = 1/2` with the fibre through `θ(u₀, 0)`, `‖u₀‖ = 1/2`. -/
theorem exists_fiber_homeomorph (u₀ : HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ e : HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1))) ≃ₜ
      nonFixedProj G M ⁻¹' {nonFixedProj G M (c.orbitMap u₀)},
      ∀ u, ((e u : nonFixed G M)) = c.orbitMap u := by
  have hmem : ∀ u, c.orbitMap u ∈ nonFixedProj G M ⁻¹'
      {nonFixedProj G M (c.orbitMap u₀)} := fun u => by
    obtain ⟨g, hg⟩ := (c.mem_orbit_iff u₀.1 u.1 0 0).2 ⟨u.2.trans u₀.2.symm, rfl⟩
    exact Quotient.sound (orbitRel_apply.2 ⟨g, Subtype.ext hg⟩)
  let f : HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1))) →
      nonFixedProj G M ⁻¹' {nonFixedProj G M (c.orbitMap u₀)} :=
    fun u => ⟨c.orbitMap u, hmem u⟩
  have h₁ : IsEmbedding fun u => ((f u : nonFixed G M) : M) :=
    c.isOpenEmbedding.isEmbedding.comp
      ((isEmbedding_prodMkLeft 0).comp IsEmbedding.subtypeVal)
  have hf : IsEmbedding f := .of_comp (c.orbitMap.continuous.subtype_mk _)
    (continuous_subtype_val.comp continuous_subtype_val) h₁
  refine ⟨hf.toHomeomorphOfSurjective ?_, fun _ => rfl⟩
  rintro ⟨y, hy⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact (mem_singleton_iff.1 hy))
  have hg' : (y : M) ∈ orbit G (c.θ (u₀.1, 0)) := ⟨g, congrArg Subtype.val hg⟩
  rw [c.orbit_eq] at hg'
  obtain ⟨u', hu', h⟩ := hg'
  exact ⟨⟨u', hu'.trans u₀.2⟩, Subtype.ext (Subtype.ext h)⟩

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M]

/-- **One orbit carries the homology of the nonfixed points.** For a compact `(m + d + 1)`-manifold
`M` which is an integral Čech cohomology sphere and whose fixed set is an integral Čech cohomology
`m`-sphere, locally Euclidean of dimension `m ≥ 1`, the inclusion of the orbit of `θ(u₀, 0)`,
`‖u₀‖ = 1/2`, into `M - M^G` induces isomorphisms in integral singular homology. -/
theorem isIso_singularHomology_fiber [ChartedSpace (EuclideanSpace ℝ (Fin (m + d + 1))) M]
    (hS : Cech.IsIntCohomologySphere M (m + d + 1)) (hm : m ≠ 0)
    (hBc : IsClosed (fixedPoints G M)) (hB : Cech.IsLocallyEuclidean m (fixedPoints G M))
    (hBS : Cech.IsIntCohomologySphere (fixedPoints G M) m)
    (u₀ : HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1)))) (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (fiberInclusion (nonFixedProj G M) (nonFixedProj G M (c.orbitMap u₀))))) := by
  have hUc : IsClosed (fixedPoints G M ∪ c.ballᶜ) := hBc.union c.isOpen_ball.isClosed_compl
  obtain ⟨e, he⟩ := c.exists_fiber_homeomorph u₀
  let j : C(HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1))),
      PuncturedRoundBall (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin m))) :=
    halfRadiusSphereInclusion
  let i := AlexanderDuality.complInclusion hBc hUc subset_union_left
  let h₁ : C(_, _) := (c.puncturedBallHomeomorph hUc).toHomotopyEquiv.toFun
  let h₂ : C(_, _) := (complHomeomorph hBc).toHomotopyEquiv.toFun
  let e' : C(_, _) := e.toHomotopyEquiv.toFun
  have hcomp : (fiberInclusion (nonFixedProj G M) (nonFixedProj G M (c.orbitMap u₀))).comp e' =
      (h₂.comp i).comp (h₁.comp j) :=
    ContinuousMap.ext fun u => (he u).trans (Subtype.ext rfl)
  have bi : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q i) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (c.isIso_singularHomology_ball hS hm hBc hB hBS q)
  have bj : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q j) :=
    puncturedRoundBallEquiv.bijective_singularHomologyMap ℤ q
  have b₁ : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q h₁) :=
    (c.puncturedBallHomeomorph hUc).toHomotopyEquiv.bijective_singularHomologyMap ℤ q
  have b₂ : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q h₂) :=
    (complHomeomorph hBc).toHomotopyEquiv.bijective_singularHomologyMap ℤ q
  have be : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q e') :=
    e.toHomotopyEquiv.bijective_singularHomologyMap ℤ q
  have hb : Function.Bijective (ContinuousMap.singularHomologyMap ℤ q
      ((fiberInclusion (nonFixedProj G M) (nonFixedProj G M (c.orbitMap u₀))).comp e')) := by
    rw [hcomp, ContinuousMap.singularHomologyMap_comp', ContinuousMap.singularHomologyMap_comp',
      ContinuousMap.singularHomologyMap_comp', LinearMap.coe_comp, LinearMap.coe_comp,
      LinearMap.coe_comp]
    exact (b₂.comp bi).comp (b₁.comp bj)
  rw [ContinuousMap.singularHomologyMap_comp', LinearMap.coe_comp] at hb
  exact (ConcreteCategory.isIso_iff_bijective _).2 ((Function.Bijective.of_comp_iff _ be).1 hb)

end SplitChart

end TopComb
