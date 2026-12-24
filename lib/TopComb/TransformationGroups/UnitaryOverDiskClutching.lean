module

public import TopComb.TransformationGroups.UnitaryOverDiskCircle

/-!
# Example V.5.2: classification by the clutching degree

Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (pp. 251–252). Let
`(G, K, H) = (U(n), U(n - 1), U(n - 2))`. A `U(n)`-space `W` over `D³` with orbit type `G/K` over
`S²` and `G/H` over the interior is determined by its singular bundle `σ` over `S²`
(`TopComb.unitaryOverDisk_equivalent_iff`), and `σ` is determined by the principal `S¹`-bundle
`σ_K → S²` of its points with isotropy group `K`, `S¹ = N(K)/K` acting through
`d(z) = diag(z, 1, …, 1)`. The book identifies the class of `σ` in `[S², B_{S¹}] = ℤ` with the
Chern class `c₁(σ) ∈ H²(S²; ℤ) = ℤ`.

Here the integer is the clutching degree. Over the two closed hemispheres of `S²` (closed disks)
the bundle `σ_K` has sections `a₊`, `a₋`; on the equator `S¹`, `a₋(z) = d(φ(z)) a₊(z)` for a map
`φ : S¹ → S¹`, the clutching function, and the clutching degree is the degree of `φ`. It does not
depend on the sections.

* `TopComb.HemisphereSections`: sections of `σ_K` over the two hemispheres.
* `TopComb.HemisphereSections.clutching`: the clutching function `φ`.
* `TopComb.clutchingDegree`: the degree of `φ`, independent of the sections
  (`TopComb.clutchingDegree_eq`).
* `TopComb.equivalent_iff_clutchingDegree_eq`: two `U(n)`-spaces over `S²` with orbit type
  `U(n)/U(n - 1)` are equivalent if and only if their clutching degrees are equal.
* `TopComb.unitaryOverDisk_equivalent_iff_clutchingDegree_eq`: Example V.5.2, two `U(n)`-spaces
  over `D³` with the orbit types of the example are equivalent if and only if the clutching degrees
  of their singular bundles are equal.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology

namespace TopComb

/-! ### Degrees of circle maps -/

/-- **The degree of a pointwise product of circle maps is the sum of the degrees.** -/
theorem circleDegree_mul_eq_add (f g : C(Circle, Circle)) :
    (f * g).circleDegree = f.circleDegree + g.circleDegree := by
  rw [ContinuousMap.circleDegree_eq_degree (f * g) (f.toBasedLoop.mul g.toBasedLoop)
    (fun t => by rw [Path.mul_apply, ContinuousMap.toBasedLoop_apply,
      ContinuousMap.toBasedLoop_apply, ContinuousMap.mul_apply]), Circle.degree_mul,
    Circle.degree_toBasedLoop, Circle.degree_toBasedLoop]

theorem circleDegree_inv_eq_neg (f : C(Circle, Circle)) : f⁻¹.circleDegree = -f.circleDegree :=
  ContinuousMap.circleDegree_inv f

theorem circleDegree_eq_zero_of_nullhomotopic {f : C(Circle, Circle)} (hf : f.Nullhomotopic) :
    f.circleDegree = 0 := by
  obtain ⟨y, hy⟩ := hf
  rw [hy.circleDegree_eq, ContinuousMap.circleDegree_const]

/-- A circle map that extends over the disk has degree `0`. -/
theorem circleDegree_comp_circleToDisk (α : C(DiskTwo, Circle)) :
    (α.comp circleToDisk).circleDegree = 0 := by
  have h := ((id_nullhomotopic DiskTwo).comp_right α).comp_left circleToDisk
  rw [ContinuousMap.comp_id] at h
  exact circleDegree_eq_zero_of_nullhomotopic h

/-- A circle map of degree `0` extends over the disk. -/
theorem exists_extension_of_circleDegree_eq_zero {f : C(Circle, Circle)}
    (hf : f.circleDegree = 0) : ∃ α : C(DiskTwo, Circle), ∀ z, α (circleToDisk z) = f z := by
  have hn : f.Nullhomotopic := ⟨1, ContinuousMap.homotopic_iff_circleDegree_eq.2 (by
    rw [hf, ContinuousMap.circleDegree_const])⟩
  let e : C(sphere (0 : ℂ) 1, Circle) := ⟨fun x => ⟨x.1, x.2⟩, continuous_induced_rng.2
    continuous_subtype_val⟩
  obtain ⟨α, hα⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall
    (f.comp e)).1 (hn.comp_left e)
  exact ⟨α, fun z => hα ⟨z, z.2⟩⟩

/-! ### Hemisphere sections and the clutching function -/

theorem SpaceOver.mem_orbit_of_proj_eq {G : Type*} [Group G] {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] [MulAction G W] {τ : X → OrbitType G} (s : SpaceOver τ W) {w w' : W}
    (h : s.proj w = s.proj w') : w' ∈ orbit G w := by
  have : Quotient.mk (orbitRel G W) w' = Quotient.mk _ w := s.homeo.injective h.symm
  exact orbitRel_apply.1 (Quotient.exact this)

theorem smul_eq_smul_of_stabilizer_le {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    {x : X} {y : Y} (h : stabilizer G x ≤ stabilizer G y) {g g' : G} (hx : g • x = g' • x) :
    g • y = g' • y := by
  have hmem : g'⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
  have := mem_stabilizer_iff.1 (h hmem)
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this

variable {m : ℕ} {F F' : Type*} [TopologicalSpace F] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F] [T2Space F] [TopologicalSpace F']
  [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F']
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F'] [T2Space F']
  {τ : SphereTwo → OrbitType (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)}

/-- **Sections over the hemispheres**: maps `a₊, a₋ : D² → σ_K` over the upper and lower closed
hemispheres of `S²`, with isotropy group `U(n - 1)`. -/
structure HemisphereSections (s : SpaceOver τ F) where
  /-- The section over the upper hemisphere. -/
  up : C(DiskTwo, F)
  /-- The section over the lower hemisphere. -/
  down : C(DiskTwo, F)
  proj_up : ∀ z, s.proj (up z) = diskHemisphere hemisphereSign_one z
  proj_down : ∀ z, s.proj (down z) = diskHemisphere hemisphereSign_neg_one z
  stabilizer_up : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (up z) = unitaryStabOne m
  stabilizer_down : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (down z) = unitaryStabOne m

/-- **Sections over a hemisphere exist**, the hemisphere being contractible (Theorem II.7.4). -/
theorem exists_section_hemisphere (s : SpaceOver τ F)
    (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ a : C(DiskTwo, F), ∀ z, s.proj (a z) = diskHemisphere hε z ∧
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m := by
  have hk := (isClosedEmbedding_hemisphere hε).isEmbedding
  obtain ⟨σ, hσ⟩ := SpaceOver.exists_section_of_contractibleSpace
    (isFiniteDimRealLieGroup_unitaryGroup _) hereditarilyParacompact_diskTwo
    (s.restrictAlong hk) (fun z => hτ _)
  refine ⟨⟨fun z => (σ z : F), continuous_subtype_val.comp σ.continuous⟩, fun z => ⟨?_, ?_⟩⟩
  · change s.proj (σ z : F) = _
    rw [← s.apply_restrictAlong_proj hk, (hσ z).1]
  · change stabilizer _ (σ z : F) = _
    rw [← SubMulAction.stabilizer_of_subMul, (hσ z).2]

theorem nonempty_hemisphereSections (s : SpaceOver τ F)
    (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m)) : Nonempty (HemisphereSections s) := by
  obtain ⟨a, ha⟩ := exists_section_hemisphere s hτ hemisphereSign_one
  obtain ⟨b, hb⟩ := exists_section_hemisphere s hτ hemisphereSign_neg_one
  exact ⟨⟨a, b, fun z => (ha z).1, fun z => (hb z).1, fun z => (ha z).2, fun z => (hb z).2⟩⟩

namespace HemisphereSections

variable {s : SpaceOver τ F} (c : HemisphereSections s)

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F] [T2Space F] in
theorem isCircleRelated :
    IsCircleRelated (m := m) (c.up.comp circleToDisk) (c.down.comp circleToDisk) := fun z =>
  ⟨c.stabilizer_up _, c.stabilizer_down _, s.mem_orbit_of_proj_eq (by
    change s.proj (c.up (circleToDisk z)) = s.proj (c.down (circleToDisk z))
    rw [c.proj_up, c.proj_down, diskHemisphere_circleToDisk])⟩

/-- **The clutching function** `φ : S¹ → S¹`, `a₋(z) = diag(φ(z), 1, …, 1) a₊(z)` on the
equator. -/
def clutching : C(Circle, Circle) :=
  circleCoord _ _ c.isCircleRelated

theorem clutching_smul (z : Circle) :
    circleU (m := m) (c.clutching z) • c.up (circleToDisk z) = c.down (circleToDisk z) :=
  circleCoord_smul _ _ c.isCircleRelated z

theorem clutching_eq_iff (z u : Circle) :
    c.clutching z = u ↔ circleU (m := m) u • c.up (circleToDisk z) = c.down (circleToDisk z) :=
  circleCoord_eq_iff _ _ c.isCircleRelated z u

/-- **The degree of the clutching function does not depend on the sections**: other sections
differ by maps `D² → S¹`, whose restrictions to the equator have degree `0`. -/
theorem circleDegree_clutching_eq (c' : HemisphereSections s) :
    c'.clutching.circleDegree = c.clutching.circleDegree := by
  have hup : IsCircleRelated (m := m) c.up c'.up := fun z =>
    ⟨c.stabilizer_up z, c'.stabilizer_up z,
      s.mem_orbit_of_proj_eq (by rw [c.proj_up, c'.proj_up])⟩
  have hdown : IsCircleRelated (m := m) c.down c'.down := fun z =>
    ⟨c.stabilizer_down z, c'.stabilizer_down z,
      s.mem_orbit_of_proj_eq (by rw [c.proj_down, c'.proj_down])⟩
  set α := circleCoord c.up c'.up hup
  set β := circleCoord c.down c'.down hdown
  have key : c'.clutching = β.comp circleToDisk * c.clutching * α⁻¹.comp circleToDisk := by
    ext1 z
    rw [clutching_eq_iff]
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.inv_apply,
      map_mul, map_inv, mul_smul]
    rw [← circleCoord_smul c.up c'.up hup, inv_smul_smul, clutching_smul, circleCoord_smul]
  rw [key, circleDegree_mul_eq_add, circleDegree_mul_eq_add, circleDegree_comp_circleToDisk,
    circleDegree_comp_circleToDisk, zero_add, add_zero]

/-- Sections transported along an equivalence. -/
def map {s' : SpaceOver τ F'} (θ : EquivariantHomeomorph (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F F')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) : HemisphereSections s' where
  up := ⟨fun z => θ (c.up z), θ.continuous.comp c.up.continuous⟩
  down := ⟨fun z => θ (c.down z), θ.continuous.comp c.down.continuous⟩
  proj_up z := (hθ _).trans (c.proj_up z)
  proj_down z := (hθ _).trans (c.proj_down z)
  stabilizer_up z := (stabilizer_equivariantHomeomorph θ _).trans (c.stabilizer_up z)
  stabilizer_down z := (stabilizer_equivariantHomeomorph θ _).trans (c.stabilizer_down z)

theorem clutching_map {s' : SpaceOver τ F'}
    (θ : EquivariantHomeomorph (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F F')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) : (c.map θ hθ).clutching = c.clutching := by
  ext1 z
  rw [clutching_eq_iff]
  change circleU _ • θ (c.up _) = θ (c.down _)
  rw [← θ.map_smul, c.clutching_smul]

end HemisphereSections

/-- **The clutching degree** of a `U(n)`-space `σ` over `S²` with orbit type `U(n)/U(n - 1)`: the
degree of the clutching function of the principal `S¹`-bundle `σ_K → S²`, for any sections over
the hemispheres. The book's invariant is the Chern class `c₁(σ) ∈ H²(S²; ℤ) = ℤ`. -/
def clutchingDegree (s : SpaceOver τ F) (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m)) : ℤ :=
  (Classical.choice (nonempty_hemisphereSections s hτ)).clutching.circleDegree

theorem clutchingDegree_eq {s : SpaceOver τ F} (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m))
    (c : HemisphereSections s) : clutchingDegree s hτ = c.clutching.circleDegree :=
  HemisphereSections.circleDegree_clutching_eq c _

/-- **Equivalent spaces have the same clutching degree.** -/
theorem clutchingDegree_eq_of_equivalent {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m)) (h : s.Equivalent s') :
    clutchingDegree s hτ = clutchingDegree s' hτ := by
  obtain ⟨θ, hθ⟩ := h
  let c := Classical.choice (nonempty_hemisphereSections s hτ)
  rw [clutchingDegree_eq hτ c, clutchingDegree_eq hτ (c.map θ hθ), c.clutching_map]

omit [T2Space F'] in
/-- The equivariant map `g a(z) ↦ g a'(z)` over a hemisphere, for sections with isotropy group
`U(n - 1)`. -/
theorem exists_equivariantMap_hemisphere (s : SpaceOver τ F) (s' : SpaceOver τ F') {ε : ℝ}
    (hε : ε ^ 2 = 1) (a : C(DiskTwo, F)) (a' : C(DiskTwo, F'))
    (ha : ∀ z, s.proj (a z) = diskHemisphere hε z ∧
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m)
    (ha' : ∀ z, s'.proj (a' z) = diskHemisphere hε z ∧
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a' z) = unitaryStabOne m) :
    ∃ f : EquivariantMap (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (s.part (range (diskHemisphere hε))) F',
      (∀ w, s'.proj (f w) = s.proj w) ∧
      ∀ (w : s.part (range (diskHemisphere hε))) (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (z : DiskTwo),
        (w : F) = g • a z → f w = g • a' z := by
  have hS : ∀ w ∈ s.part (range (diskHemisphere hε)),
      ∃ (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (z : DiskTwo), w = g • a z := fun w hw => by
    obtain ⟨z, hz⟩ := hw
    obtain ⟨g, hg⟩ := s.mem_orbit_of_proj_eq (w := a z) (w' := w) (by rw [(ha z).1, hz])
    exact ⟨g, z, hg.symm⟩
  obtain ⟨f, hf⟩ := exists_equivariantMap_of_sections (s.part (range (diskHemisphere hε))) a a'
    (fun z => ⟨z, (ha z).1.symm⟩) hS fun g g' z z' h => by
      have hzz : z = z' := diskHemisphere_injective hε (by
        have := congrArg s.proj h
        rwa [s.proj_smul, s.proj_smul, (ha z).1, (ha z').1] at this)
      subst hzz
      exact smul_eq_smul_of_stabilizer_le ((ha z).2.trans (ha' z).2.symm).le h
  refine ⟨f, fun w => ?_, hf⟩
  obtain ⟨g, z, hw⟩ := hS w w.2
  rw [hf w g z hw, s'.proj_smul, hw, s.proj_smul, (ha z).1, (ha' z).1]

/-- **Spaces with equal clutching degrees are equivalent.** -/
theorem equivalent_of_clutchingDegree_eq {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m))
    (h : clutchingDegree s hτ = clutchingDegree s' hτ) : s.Equivalent s' := by
  let c := Classical.choice (nonempty_hemisphereSections s hτ)
  let c' := Classical.choice (nonempty_hemisphereSections s' hτ)
  have hψ : (c'.clutching * c.clutching⁻¹).circleDegree = 0 := by
    rw [circleDegree_mul_eq_add, circleDegree_inv_eq_neg, ← clutchingDegree_eq hτ c,
      ← clutchingDegree_eq hτ c', h, add_neg_cancel]
  obtain ⟨α, hα⟩ := exists_extension_of_circleDegree_eq_zero hψ
  let d : C(DiskTwo, F') := ⟨fun z => circleU (m := m) (α z)⁻¹ • c'.down z,
    ((continuous_circleU.comp (α.continuous.inv)).smul c'.down.continuous)⟩
  have hd : ∀ z, s'.proj (d z) = diskHemisphere hemisphereSign_neg_one z ∧
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (d z) = unitaryStabOne m := fun z =>
    ⟨(s'.proj_smul _ _).trans (c'.proj_down z),
      stabilizer_circleU_smul (c'.stabilizer_down z) _⟩
  have hdz : ∀ u : Circle, d (circleToDisk u) =
      circleU (m := m) (c.clutching u) • c'.up (circleToDisk u) := fun u => by
    change circleU (m := m) (α _)⁻¹ • c'.down _ = _
    rw [← c'.clutching_smul, hα, smul_smul, ← map_mul circleU]
    congr 2
    rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply]
    group
  obtain ⟨f₁, hf₁, hf₁'⟩ := exists_equivariantMap_hemisphere s s' hemisphereSign_one c.up c'.up
    (fun z => ⟨c.proj_up z, c.stabilizer_up z⟩) (fun z => ⟨c'.proj_up z, c'.stabilizer_up z⟩)
  obtain ⟨f₂, hf₂, hf₂'⟩ := exists_equivariantMap_hemisphere s s' hemisphereSign_neg_one c.down d
    (fun z => ⟨c.proj_down z, c.stabilizer_down z⟩) hd
  refine SpaceOver.equivalent_of_closed_cover s s'
    (isClosedEmbedding_hemisphere hemisphereSign_one).isClosed_range
    (isClosedEmbedding_hemisphere hemisphereSign_neg_one).isClosed_range range_hemisphere_union
    f₁ f₂ hf₁ hf₂ fun w hw₁ hw₂ => ?_
  obtain ⟨z, hz⟩ := hw₁
  obtain ⟨z', hz'⟩ := hw₂
  obtain ⟨u, rfl, rfl⟩ := exists_circle_of_hemisphere_eq (hz.trans hz'.symm)
  obtain ⟨g, hg⟩ := s.mem_orbit_of_proj_eq (w := c.up (circleToDisk u)) (w' := w)
    (by rw [c.proj_up, hz])
  obtain ⟨g', hg'⟩ := s.mem_orbit_of_proj_eq (w := c.down (circleToDisk u)) (w' := w)
    (by rw [c.proj_down, hz'])
  rw [hf₁' _ g _ hg.symm, hf₂' _ g' _ hg'.symm, hdz, smul_smul]
  refine smul_eq_smul_of_stabilizer_le (x := c.up (circleToDisk u))
    ((c.stabilizer_up (circleToDisk u)).trans (c'.stabilizer_up (circleToDisk u)).symm).le ?_
  rw [← smul_smul, c.clutching_smul]
  exact hg.trans hg'.symm

/-- **`U(n)`-spaces over `S²` with orbit type `U(n)/U(n - 1)` are classified by the clutching
degree** (Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (p. 251), where
the invariant is the Chern class `c₁ ∈ H²(S²; ℤ) = ℤ` of the associated principal `S¹`-bundle). -/
theorem equivalent_iff_clutchingDegree_eq {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (unitaryStabOne m)) :
    s.Equivalent s' ↔ clutchingDegree s hτ = clutchingDegree s' hτ :=
  ⟨clutchingDegree_eq_of_equivalent hτ, equivalent_of_clutchingDegree_eq hτ⟩

/-! ### Example V.5.2 -/

variable {W W' : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W] [TopologicalSpace W']
  [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W']
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W'] [T2Space W']

/-- **Example V.5.2, classification** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 251–252). Let `n = m + 2`. Two Hausdorff `U(n)`-spaces over `D³` with orbit type
`U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior are equivalent if and only if the
singular bundles over `S²` have equal clutching degree, the integer that the book reads as the
Chern class `c₁(σ)` of the principal `S¹`-bundle associated with the singular bundle `σ`. -/
theorem unitaryOverDisk_equivalent_iff_clutchingDegree_eq (s : SpaceOver (diskOrbitType m) W)
    (s' : SpaceOver (diskOrbitType m) W') :
    s.Equivalent s' ↔
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) =
        clutchingDegree (s'.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) := by
  rw [unitaryOverDisk_equivalent_iff, equivalent_iff_clutchingDegree_eq]

end TopComb
