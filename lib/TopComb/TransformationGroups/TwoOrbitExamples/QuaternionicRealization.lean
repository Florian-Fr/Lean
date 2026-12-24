module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicSphere
public import TopComb.TransformationGroups.TwoOrbitExamples.PullbackSpaces

/-!
# Every class in `π₃(S³)` occurs over `D⁵`, and the reflection of `D⁵`

The quaternionic case of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (p. 252), `n = m + 2`.

* `TopComb.quatClass_pullbackRadial`: the pull-back of `W` along `(r ζ, t) ↦ (r f(ζ), t)`, for a map
  `f : S³ → S³`, has the class `deg(f)` times the class of `W`.
* `TopComb.exists_quatClass_eq`: every integer is the class of an `Sp(n)`-space over `D⁵`.
* `TopComb.SpaceOver.quatReflect`: the space `f^* W` for the reflection `f` of `D⁵`.
* `TopComb.quatClass_quatReflect`: its class is the negative of the class of `W`.
* `TopComb.natAbs_quatClass_eq_one_iff`: the class is `±1` if and only if `W` is equivalent over
  `D⁵` to the linear action on `S^{8n-1}` or to its reflection.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Quaternion Module

namespace TopComb

variable {m : ℕ}

/-! ### Sections as maps into the space -/

section Coe

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] {s : SpaceOver (quatDiskOrbitType m) W}

namespace QuatSections

variable (c : QuatSections (s.singularPart diskFiveCollar))

/-- The section over the upper hemisphere as a map into the space. -/
def coeUp : C(QuatBall, W) := ⟨fun z => (c.up z : W), continuous_subtype_val.comp c.up.continuous⟩

/-- The section over the lower hemisphere as a map into the space. -/
def coeDown : C(QuatBall, W) :=
  ⟨fun z => (c.down z : W), continuous_subtype_val.comp c.down.continuous⟩

theorem proj_coeUp (z : QuatBall) :
    (s.proj (c.coeUp z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint 1 z := by
  have h := s.onI_singularPart_proj diskFiveCollar (c.up z)
  rw [c.proj_up] at h
  exact diskFiveCollar_onI_zero_eq_iff.1 h

theorem proj_coeDown (z : QuatBall) :
    (s.proj (c.coeDown z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint (-1) z := by
  have h := s.onI_singularPart_proj diskFiveCollar (c.down z)
  rw [c.proj_down] at h
  exact diskFiveCollar_onI_zero_eq_iff.1 h

theorem stabilizer_coeUp (z : QuatBall) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (c.coeUp z) = quatStabOne m :=
  (SubMulAction.stabilizer_of_subMul _).symm.trans (c.stabilizer_up z)

theorem stabilizer_coeDown (z : QuatBall) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (c.coeDown z) = quatStabOne m :=
  (SubMulAction.stabilizer_of_subMul _).symm.trans (c.stabilizer_down z)

theorem clutching_smul_coeUp [T2Space W] (q : QuatSphere) :
    quatU (m := m) (c.clutching q) • c.coeUp (quatToBall q) = c.coeDown (quatToBall q) :=
  congrArg Subtype.val (c.clutching_smul q)

end QuatSections

end Coe

/-! ### Radial extensions -/

/-- The direction `z/|z|` of `z ≠ 0`. -/
def quatDirection (z : {z : ℍ[ℝ] // z ≠ 0}) : QuatSphere :=
  ⟨‖(z : ℍ[ℝ])‖⁻¹ • (z : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩

theorem continuous_quatDirection : Continuous quatDirection :=
  ((continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
    continuous_subtype_val).subtype_mk _

open Classical in
/-- **The radial extension** `r ζ ↦ r f(ζ)`, `r ≥ 0`, `|ζ| = 1`, of a map `f : S³ → S³`. -/
def quatRadial (f : C(QuatSphere, QuatSphere)) (z : ℍ[ℝ]) : ℍ[ℝ] :=
  if h : z = 0 then 0 else ‖z‖ • (f (quatDirection ⟨z, h⟩) : ℍ[ℝ])

theorem quatRadial_of_ne (f : C(QuatSphere, QuatSphere)) {z : ℍ[ℝ]} (h : z ≠ 0) :
    quatRadial f z = ‖z‖ • (f (quatDirection ⟨z, h⟩) : ℍ[ℝ]) :=
  dite_eq_right h

theorem quatRadial_zero (f : C(QuatSphere, QuatSphere)) : quatRadial f 0 = 0 :=
  dite_eq_left rfl

theorem norm_quatRadial (f : C(QuatSphere, QuatSphere)) (z : ℍ[ℝ]) : ‖quatRadial f z‖ = ‖z‖ := by
  by_cases h : z = 0
  · rw [h, quatRadial_zero]
  · rw [quatRadial_of_ne f h, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (f _).2, mul_one]

theorem continuous_quatRadial (f : C(QuatSphere, QuatSphere)) : Continuous (quatRadial f) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : z = 0
  · subst h
    rw [ContinuousAt, quatRadial_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_quatRadial]
    exact continuous_norm.tendsto' 0 0 norm_zero
  · refine ContinuousOn.continuousAt (s := {z | z ≠ 0}) ?_ (isOpen_ne.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.norm.smul (continuous_subtype_val.comp
      (f.continuous.comp continuous_quatDirection))).congr fun z => ?_
    exact (quatRadial_of_ne f z.2).symm

theorem quatRadial_coe (f : C(QuatSphere, QuatSphere)) (q : QuatSphere) :
    quatRadial f q = f q := by
  have h := ne_zero_of_mem_unit_sphere q
  have hq := mem_sphere_zero_iff_norm.1 q.2
  rw [quatRadial_of_ne f h, hq, one_smul]
  congr 2
  refine Subtype.ext ?_
  change ‖(q : ℍ[ℝ])‖⁻¹ • (q : ℍ[ℝ]) = q
  rw [hq, inv_one, one_smul]

/-- The map `r ζ ↦ r f(ζ)` of `D⁴`. -/
def quatBallRadial (f : C(QuatSphere, QuatSphere)) : C(QuatBall, QuatBall) :=
  ⟨fun z => ⟨quatRadial f z.1, by
    rw [mem_closedBall_zero_iff, norm_quatRadial]
    exact mem_closedBall_zero_iff.1 z.2⟩,
    ((continuous_quatRadial f).comp continuous_subtype_val).subtype_mk _⟩

theorem quatBallRadial_quatToBall (f : C(QuatSphere, QuatSphere)) (q : QuatSphere) :
    quatBallRadial f (quatToBall q) = quatToBall (f q) :=
  Subtype.ext (quatRadial_coe f q)

theorem norm_toLp_quat_congr {z z' : ℍ[ℝ]} {t t' : ℝ} (hz : ‖z‖ = ‖z'‖) (ht : |t| = |t'|) :
    ‖(WithLp.toLp 2 (z, t) : WithLp 2 (ℍ[ℝ] × ℝ))‖ = ‖WithLp.toLp 2 (z', t')‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change √(‖z‖ ^ 2 + ‖t‖ ^ 2) = √(‖z'‖ ^ 2 + ‖t'‖ ^ 2)
  rw [hz, Real.norm_eq_abs, ht, Real.norm_eq_abs]

/-- **The map `(r ζ, t) ↦ (r f(ζ), t)` of `D⁵`.** -/
def diskFiveRadial (f : C(QuatSphere, QuatSphere)) : C(DiskFive, DiskFive) :=
  ⟨fun x => ⟨WithLp.toLp 2 (quatRadial f x.1.fst, x.1.snd), by
    rw [mem_closedBall_zero_iff, norm_toLp_quat_congr (norm_quatRadial f _) rfl]
    exact mem_closedBall_zero_iff.1 x.2⟩, by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 _ _).comp
      (Continuous.prodMk ?_ ?_)) _
    · exact (continuous_quatRadial f).comp
        ((WithLp.continuous_fst 2 _ _).comp continuous_subtype_val)
    · exact (WithLp.continuous_snd 2 _ _).comp continuous_subtype_val⟩

theorem quatDiskOrbitType_diskFiveRadial (f : C(QuatSphere, QuatSphere)) (x : DiskFive) :
    quatDiskOrbitType m x = quatDiskOrbitType m (diskFiveRadial f x) := by
  have h : ‖(diskFiveRadial f x).1‖ = ‖x.1‖ := norm_toLp_quat_congr (norm_quatRadial f _) rfl
  simp only [quatDiskOrbitType, h]

theorem diskFiveRadial_hemiPoint (f : C(QuatSphere, QuatSphere)) (ε : ℝ) (z : ℍ[ℝ]) :
    WithLp.toLp 2 (quatRadial f (quatHemiPoint ε z).fst, (quatHemiPoint ε z).snd) =
      quatHemiPoint ε (quatRadial f z) := by
  change WithLp.toLp 2 (quatRadial f z, ε * quatHeight z) =
    WithLp.toLp 2 (quatRadial f z, ε * quatHeight (quatRadial f z))
  rw [quatHeight, quatHeight, norm_quatRadial]

section Realize

variable {W : Type} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W]

/-- **The pull-back of `W` along `(r ζ, t) ↦ (r f(ζ), t)`.** -/
abbrev SpaceOver.pullbackRadial (s : SpaceOver (quatDiskOrbitType m) W)
    (f : C(QuatSphere, QuatSphere)) :
    SpaceOver (quatDiskOrbitType m) (s.PullbackSpace (diskFiveRadial f)) :=
  s.pullback (diskFiveRadial f) (quatDiskOrbitType_diskFiveRadial f)

/-- The points of the pull-back over a hemisphere that are given by a section of `W`. -/
def radialSection (s : SpaceOver (quatDiskOrbitType m) W) (f : C(QuatSphere, QuatSphere)) {ε : ℝ}
    (hε : ε ^ 2 = 1) (a : C(QuatBall, W))
    (ha : ∀ z, (s.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint ε z) :
    C(QuatBall, s.PullbackSpace (diskFiveRadial f)) :=
  ⟨fun z => s.pullbackPoint (diskFiveRadial f)
      ⟨quatHemiPoint ε z, mem_closedBall_zero_iff.2
        (norm_quatHemiPoint hε (mem_closedBall_zero_iff.1 z.2)).le⟩ (a (quatBallRadial f z))
      (Subtype.ext ((ha _).trans (diskFiveRadial_hemiPoint f ε z).symm)), by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact (continuous_subtype_val.comp (quatHemisphere hε).continuous).subtype_mk _⟩

/-- **The class of the pull-back along `(r ζ, t) ↦ (r f(ζ), t)`** is the class of `W` times the
degree of `f`. -/
theorem quatClass_pullbackRadial (s : SpaceOver (quatDiskOrbitType m) W)
    (f : C(QuatSphere, QuatSphere)) :
    quatClass (s.pullbackRadial f) = quatClass s * f.sphereDegree := by
  obtain ⟨c⟩ := nonempty_quatSections (s.singularPart diskFiveCollar)
    (quatDiskOrbitType_onI_zero m)
  let c' := quatSectionsOf (s := s.pullbackRadial f)
    (radialSection s f hemisphereSign_one c.coeUp c.proj_coeUp)
    (radialSection s f hemisphereSign_neg_one c.coeDown c.proj_coeDown)
    (fun _ => rfl) (fun _ => rfl)
    (fun z => (Pullback.stabilizer_eq _).trans (c.stabilizer_coeUp _))
    (fun z => (Pullback.stabilizer_eq _).trans (c.stabilizer_coeDown _))
  have h : c'.clutching = c.clutching.comp f := by
    ext1 z
    refine (c'.clutching_eq_iff z _).2 (Subtype.ext (Pullback.ext ?_ ?_))
    · have h := congrArg Subtype.val (quatHemisphere_quatToBall z)
      exact Subtype.ext h
    · change quatU (m := m) (c.clutching (f z)) • c.coeUp (quatBallRadial f (quatToBall z)) =
        c.coeDown (quatBallRadial f (quatToBall z))
      rw [quatBallRadial_quatToBall]
      exact c.clutching_smul_coeUp (f z)
  rw [quatClass, quatClass, quatClutchingDegree_eq _ c, quatClutchingDegree_eq _ c', h]
  exact ContinuousMap.sphereDegree_comp _ _

end Realize

/-- **Every integer is the class of an `Sp(n)`-space over `D⁵`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)): for `k ∈ ℤ = π₃(S³)` there is a Hausdorff
`Sp(n)`-space over `D⁵`, `n = m + 2`, with orbit type `Sp(n)/Sp(n - 1)` over `S⁴` and
`Sp(n)/Sp(n - 2)` over the interior, whose class is `k`. -/
theorem exists_quatClass_eq (m : ℕ) (k : ℤ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W)
      (_ : ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W) (_ : T2Space W)
      (s : SpaceOver (quatDiskOrbitType m) W), quatClass s = k := by
  obtain ⟨f, hf⟩ := ContinuousMap.surjective_sphereDegree two_le_finrank_quaternion k
  exact ⟨(quatSphereSpaceOver m).PullbackSpace (diskFiveRadial f), inferInstance, inferInstance,
    inferInstance, inferInstance, (quatSphereSpaceOver m).pullbackRadial f, by
      rw [quatClass_pullbackRadial, quatClass_quatSphere, one_mul, hf]⟩

/-! ### The reflection of `D⁵` -/

/-- **The inversion `q ↦ q⁻¹ = q̄` of `S³` has degree `-1`**: it is the reflection in the hyperplane
orthogonal to `1`, followed by the antipodal map. -/
theorem sphereDegree_inv_quatSphere :
    (⟨fun q => q⁻¹, continuous_inv⟩ : C(QuatSphere, QuatSphere)).sphereDegree = -1 := by
  have h1 : (1 : ℍ[ℝ]) ≠ 0 := one_ne_zero
  have h : (⟨fun q => q⁻¹, continuous_inv⟩ : C(QuatSphere, QuatSphere)) =
      (ContinuousMap.sphereAntipodal ℍ[ℝ]).comp
        ⟨(ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.toLinearIsometry.unitSphereMap,
          (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ := by
    ext1 q
    refine Subtype.ext ?_
    rw [ContinuousMap.comp_apply, ContinuousMap.sphereAntipodal_apply]
    refine (Metric.unitSphere.coe_inv q).trans (Eq.trans ?_ ((coe_neg_sphere _).trans
      (congrArg Neg.neg (LinearIsometry.coe_unitSphereMap_apply _ q))).symm)
    change (q : ℍ[ℝ])⁻¹ = -((ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection (q : ℍ[ℝ]))
    have hq : Quaternion.normSq (q : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 q.2, one_mul]
    rw [Submodule.reflection_orthogonal_apply, neg_neg, Submodule.reflection_singleton_apply,
      Quaternion.inner_def, Quaternion.inv_def, hq, inv_one, one_smul, norm_one,
      two_smul]
    ext <;> simp
  rw [h, ContinuousMap.sphereDegree_comp, ContinuousMap.sphereDegree_sphereAntipodal,
    ContinuousMap.sphereDegree_reflection h1, Quaternion.finrank_eq_four]
  norm_num

/-- **The reflection `(z, t) ↦ (z, -t)` of `D⁵`.** -/
def reflectDiskFive : DiskFive ≃ₜ DiskFive :=
  have hmem (x : DiskFive) :
      WithLp.toLp 2 (x.1.fst, -x.1.snd) ∈ closedBall (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1 := by
    rw [mem_closedBall_zero_iff, norm_toLp_quat_congr rfl (abs_neg _)]
    exact mem_closedBall_zero_iff.1 x.2
  have hc : Continuous fun x : DiskFive => (⟨_, hmem x⟩ : DiskFive) :=
    ((WithLp.prod_continuous_toLp 2 _ _).comp
      (((WithLp.continuous_fst 2 _ _).comp continuous_subtype_val).prodMk
        ((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val).neg)).subtype_mk _
  have hinv (x : DiskFive) :
      WithLp.toLp 2 ((WithLp.toLp 2 (x.1.fst, -x.1.snd) : WithLp 2 (ℍ[ℝ] × ℝ)).fst,
        -(WithLp.toLp 2 (x.1.fst, -x.1.snd) : WithLp 2 (ℍ[ℝ] × ℝ)).snd) = x.1 := by
    change WithLp.toLp 2 (x.1.fst, - -x.1.snd) = x.1
    rw [neg_neg]
    rfl
  { toFun := fun x => ⟨_, hmem x⟩
    invFun := fun x => ⟨_, hmem x⟩
    left_inv := fun x => Subtype.ext (hinv x)
    right_inv := fun x => Subtype.ext (hinv x)
    continuous_toFun := hc
    continuous_invFun := hc }

theorem coe_reflectDiskFive (x : DiskFive) :
    (reflectDiskFive x).1 = WithLp.toLp 2 (x.1.fst, -x.1.snd) :=
  rfl

theorem quatDiskOrbitType_reflectDiskFive (x : DiskFive) :
    quatDiskOrbitType m (reflectDiskFive x) = quatDiskOrbitType m x := by
  have h : ‖(reflectDiskFive x).1‖ = ‖x.1‖ := norm_toLp_quat_congr rfl (abs_neg _)
  simp only [quatDiskOrbitType, h]

section Reflect

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]

/-- **The space `f^* W`** for the reflection `f` of `D⁵`: the `Sp(n)`-space `W` with its orbit map
followed by `f = f⁻¹`. -/
def SpaceOver.quatReflect (s : SpaceOver (quatDiskOrbitType m) W) :
    SpaceOver (quatDiskOrbitType m) W where
  homeo := s.homeo.trans reflectDiskFive
  orbitStructure_homeo q :=
    (quatDiskOrbitType_reflectDiskFive (s.homeo q)).trans (s.orbitStructure_homeo q)

theorem SpaceOver.quatReflect_proj (s : SpaceOver (quatDiskOrbitType m) W) (w : W) :
    s.quatReflect.proj w = reflectDiskFive (s.proj w) :=
  rfl

variable [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W]

/-- **The reflection of `D⁵` changes the sign of the class** (Bredon, *Introduction to Compact
Transformation Groups*, p. 252). -/
theorem quatClass_quatReflect (s : SpaceOver (quatDiskOrbitType m) W) :
    quatClass s.quatReflect = -quatClass s := by
  obtain ⟨c⟩ := nonempty_quatSections (s.singularPart diskFiveCollar)
    (quatDiskOrbitType_onI_zero m)
  have hp {ε : ℝ} {a : C(QuatBall, W)}
      (ha : ∀ z, (s.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint ε z) (z : QuatBall) :
      (s.quatReflect.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint (-ε) z := by
    rw [s.quatReflect_proj, coe_reflectDiskFive, ha]
    change WithLp.toLp 2 ((z : ℍ[ℝ]), -(ε * quatHeight z)) = _
    rw [← neg_mul]
    rfl
  let c' := quatSectionsOf (s := s.quatReflect) c.coeDown c.coeUp
    (fun z => (hp c.proj_coeDown z).trans (by rw [neg_neg])) (hp c.proj_coeUp)
    c.stabilizer_coeDown c.stabilizer_coeUp
  have h : c'.clutching = (⟨fun q => q⁻¹, continuous_inv⟩ : C(QuatSphere, QuatSphere)).comp
      c.clutching := by
    ext1 z
    refine (c'.clutching_eq_iff z _).2 (Subtype.ext ?_)
    change quatU (m := m) (c.clutching z)⁻¹ • c.coeDown (quatToBall z) = c.coeUp (quatToBall z)
    rw [← c.clutching_smul_coeUp, map_inv]
    exact inv_smul_smul _ _
  rw [quatClass, quatClass, quatClutchingDegree_eq _ c, quatClutchingDegree_eq _ c', h]
  refine (ContinuousMap.sphereDegree_comp _ _).trans ?_
  rw [sphereDegree_inv_quatSphere, neg_one_mul]

/-- **The class is `±1` exactly for the linear action, up to reflection**: this holds if and only
if `W` is equivalent over `D⁵` to `S^{8n-1}` with the linear action or to its reflection. -/
theorem natAbs_quatClass_eq_one_iff (s : SpaceOver (quatDiskOrbitType m) W) :
    (quatClass s).natAbs = 1 ↔ s.Equivalent (quatSphereSpaceOver m) ∨
      s.Equivalent (quatSphereSpaceOver m).quatReflect := by
  rw [quatOverDisk_equivalent_iff, quatOverDisk_equivalent_iff, quatClass_quatReflect,
    quatClass_quatSphere, Int.natAbs_eq_iff]
  rfl

end Reflect

end TopComb
