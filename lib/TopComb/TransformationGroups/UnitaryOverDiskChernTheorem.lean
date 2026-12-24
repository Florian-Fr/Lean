module

public import TopComb.TransformationGroups.UnitaryOverDiskChernTorus

/-!
# Which `U(n)`-spaces over `D³` are homology spheres

Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 251–252, for `n = m + 2`. Let `W` be a Hausdorff `U(n)`-space over `D³` with orbit type
`U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior.

* `TopComb.SpaceOver.reflect`: the space `f^* W` for the reflection `f` of `D³`: the same
  `U(n)`-space with the orbit map followed by `f`.
* `TopComb.clutchingDegree_reflect`: `c₁(f^* σ) = -c₁(σ)`.
* `TopComb.unitaryOverDisk_isIntCohomologySphere_iff`: `W` is an integral Čech cohomology sphere if
  and only if `c₁(σ) = ±1`.
* `TopComb.unitaryOverDisk_equivalent_or_reflect`: an integral Čech cohomology sphere `W` is
  equivalent over `D³` to `S^{4n-1}` with the linear action or to its reflection; in particular it
  is equivalent to `S^{4n-1}` as a `U(n)`-space.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology TopComb.Cech

namespace TopComb

variable {m : ℕ}

/-! ### The reflection of `D³` -/

/-- The point `(x₀, x₁, -x₂)`. -/
def reflectVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, -x 2]

theorem norm_reflectVec (x : EuclideanSpace ℝ (Fin 3)) : ‖reflectVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflectVec]

theorem reflectVec_reflectVec (x : EuclideanSpace ℝ (Fin 3)) : reflectVec (reflectVec x) = x := by
  ext i
  fin_cases i <;> simp [reflectVec]

theorem continuous_reflectVec : Continuous reflectVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem reflectVec_hemispherePoint (ε : ℝ) (z : ℂ) :
    reflectVec (hemispherePoint ε z) = hemispherePoint (-ε) z := by
  ext i
  fin_cases i <;> simp [reflectVec, hemispherePoint]

theorem reflectVec_mem (x : DiskThree) :
    reflectVec x.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_closedBall_zero_iff, norm_reflectVec]
  exact mem_closedBall_zero_iff.1 x.2

/-- **The reflection `f(x₀, x₁, x₂) = (x₀, x₁, -x₂)` of `D³`.** -/
def reflectDiskThree : DiskThree ≃ₜ DiskThree where
  toFun x := ⟨reflectVec x.1, reflectVec_mem x⟩
  invFun x := ⟨reflectVec x.1, reflectVec_mem x⟩
  left_inv x := Subtype.ext (reflectVec_reflectVec x.1)
  right_inv x := Subtype.ext (reflectVec_reflectVec x.1)
  continuous_toFun := (continuous_reflectVec.comp continuous_subtype_val).subtype_mk reflectVec_mem
  continuous_invFun := (continuous_reflectVec.comp continuous_subtype_val).subtype_mk reflectVec_mem

theorem coe_reflectDiskThree (x : DiskThree) :
    (reflectDiskThree x : EuclideanSpace ℝ (Fin 3)) = reflectVec x :=
  rfl

theorem reflectDiskThree_apply (x : DiskThree) : (reflectDiskThree x).1 =
    WithLp.toLp 2 ![x.1 0, x.1 1, -x.1 2] :=
  rfl

theorem diskOrbitType_reflectDiskThree (x : DiskThree) :
    diskOrbitType m (reflectDiskThree x) = diskOrbitType m x := by
  rw [diskOrbitType, diskOrbitType, coe_reflectDiskThree, norm_reflectVec]

section Reflect

variable {W : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]

/-- **The space `f^* W`** for the reflection `f` of `D³` (Bredon, *Introduction to Compact
Transformation Groups*, p. 252): the `U(n)`-space `W` with its orbit map followed by `f = f⁻¹`. -/
def SpaceOver.reflect (s : SpaceOver (diskOrbitType m) W) : SpaceOver (diskOrbitType m) W where
  homeo := s.homeo.trans reflectDiskThree
  orbitStructure_homeo q :=
    (diskOrbitType_reflectDiskThree (s.homeo q)).trans (s.orbitStructure_homeo q)

theorem SpaceOver.reflect_proj (s : SpaceOver (diskOrbitType m) W) (w : W) :
    s.reflect.proj w = reflectDiskThree (s.proj w) :=
  rfl

variable [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]

/-- The sections of `f^* σ`: those of `σ` with the hemispheres exchanged. -/
def HemisphereSections.reflect {s : SpaceOver (diskOrbitType m) W}
    (c : HemisphereSections (s.singularPart diskThreeCollar)) :
    HemisphereSections (s.reflect.singularPart diskThreeCollar) :=
  hemisphereSectionsOf (s := s.reflect)
    ⟨fun z => (c.down z : W), continuous_subtype_val.comp c.down.continuous⟩
    ⟨fun z => (c.up z : W), continuous_subtype_val.comp c.up.continuous⟩
    (fun z => (congrArg reflectVec (c.coe_proj_down z)).trans (by
      rw [reflectVec_hemispherePoint, neg_neg]))
    (fun z => (congrArg reflectVec (c.coe_proj_up z)).trans (reflectVec_hemispherePoint 1 z))
    c.stabilizer_coe_down c.stabilizer_coe_up

variable [T2Space W]

theorem HemisphereSections.clutching_reflect {s : SpaceOver (diskOrbitType m) W}
    (c : HemisphereSections (s.singularPart diskThreeCollar)) :
    c.reflect.clutching = c.clutching⁻¹ := by
  ext1 z
  rw [HemisphereSections.clutching_eq_iff]
  refine Subtype.ext ?_
  change circleU (m := m) (c.clutching z)⁻¹ • (c.down (circleToDisk z) : W) =
    c.up (circleToDisk z)
  rw [← c.clutching_smul, map_inv]
  exact inv_smul_smul _ _

/-- **`c₁(f^* σ) = -c₁(σ)`** for the reflection `f` of `D³` (Bredon, *Introduction to Compact
Transformation Groups*, p. 252). -/
theorem clutchingDegree_reflect (s : SpaceOver (diskOrbitType m) W) :
    clutchingDegree (s.reflect.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) =
      -clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) := by
  obtain ⟨c⟩ := nonempty_hemisphereSections (s.singularPart diskThreeCollar)
    (diskOrbitType_onI_zero m)
  rw [clutchingDegree_eq _ c, clutchingDegree_eq _ c.reflect, c.clutching_reflect,
    circleDegree_inv_eq_neg]

/-- **`c₁(σ) = ±1` characterizes the linear action up to reflection**: this holds exactly when `W`
is equivalent over `D³` to `S^{4n-1}` with the linear action or to its reflection. -/
theorem natAbs_clutchingDegree_eq_one_iff (s : SpaceOver (diskOrbitType m) W) :
    (clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m)).natAbs = 1 ↔
      s.Equivalent (unitarySphereSpaceOver m) ∨
        s.Equivalent (unitarySphereSpaceOver m).reflect := by
  rw [unitaryOverDisk_equivalent_iff_clutchingDegree_eq,
    unitaryOverDisk_equivalent_iff_clutchingDegree_eq, clutchingDegree_reflect,
    clutchingDegree_unitarySphere, Int.natAbs_eq_iff]
  rfl

end Reflect

/-! ### Homology spheres -/

variable {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

/-- **A homology sphere is the linear action up to reflection** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)): if `W` is an integral Čech cohomology sphere, of
any dimension `r`, then `W` is equivalent over `D³` to `S^{4n-1}` with the linear action of `U(n)`
or to its reflection. -/
theorem unitaryOverDisk_equivalent_or_reflect (s : SpaceOver (diskOrbitType m) W) {r : ℕ}
    (hW : IsIntCohomologySphere W r) :
    s.Equivalent (unitarySphereSpaceOver m) ∨ s.Equivalent (unitarySphereSpaceOver m).reflect :=
  (natAbs_clutchingDegree_eq_one_iff s).1 (natAbs_clutchingDegree_eq_one s hW).2

/-- **The homology spheres among the `U(n)`-spaces over `D³`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)): `W` is an integral Čech cohomology
`(4n - 1)`-sphere if and only if `c₁(σ) = ±1`. -/
theorem unitaryOverDisk_isIntCohomologySphere_iff (s : SpaceOver (diskOrbitType m) W) :
    IsIntCohomologySphere W (4 * (m + 2) - 1) ↔
      (clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m)).natAbs =
        1 := by
  refine ⟨fun h => (natAbs_clutchingDegree_eq_one s h).2, fun h => ?_⟩
  rcases (natAbs_clutchingDegree_eq_one_iff s).1 h with ⟨θ, -⟩ | ⟨θ, -⟩
  · exact (UnitarySphere.isIntCohomologySphere m).of_homeomorph θ.symm.toHomeomorph
  · exact (UnitarySphere.isIntCohomologySphere m).of_homeomorph θ.symm.toHomeomorph

/-- **A homology sphere `W` is `S^{4n-1}` with the linear action** as a `U(n)`-space. -/
theorem nonempty_equivariantHomeomorph_unitarySphere (s : SpaceOver (diskOrbitType m) W) {r : ℕ}
    (hW : IsIntCohomologySphere W r) :
    Nonempty (EquivariantHomeomorph (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W (UnitarySphere m)) := by
  rcases unitaryOverDisk_equivalent_or_reflect s hW with ⟨θ, -⟩ | ⟨θ, -⟩ <;> exact ⟨θ⟩

end TopComb
