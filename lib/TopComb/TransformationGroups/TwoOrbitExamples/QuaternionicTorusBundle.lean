module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicTorus
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.BundleExercises.TwistedFamilies
public import TopComb.TransformationGroups.ComplementaryDimensionTorus
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.Cech.FloydTorus
public import TopComb.Cech.QuaternionGysinUnit

/-!
# Which `Sp(n)`-spaces over `D⁵` are homology spheres

The quaternionic case of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (p. 252), `n = m + 2`. Let `W` be a Hausdorff `Sp(n)`-space over `D⁵`
with orbit types `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior, and let `T` be
the torus of the matrices `diag(1, z₂, …, z_n)`, `z_i ∈ S¹`.

* `TopComb.hasEquivariantCharts_quatTorusProj`: `W^T → S⁴` is a principal `S³`-bundle.
* `TopComb.isLocallyEuclidean_fixedPoints_quatTorus`: `W^T` is a closed `7`-manifold.
* `TopComb.fixedPoints_quatTorus_sphere_tfae`: `W^T` is a cohomology sphere if and only if it is
  homeomorphic to `S⁷`, if and only if the class of `W` in `π₃(S³) = ℤ` is `±1`.
* `TopComb.quatOverDisk_isIntCohomologySphere_iff`: `W` is an integral cohomology
  `(8n - 1)`-sphere if and only if its class is `±1`.
* `TopComb.nonempty_equivariantHomeomorph_quatPairSphere`: a cohomology sphere `W` is equivalent
  to `S^{8n-1}` with the linear action.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Quaternion Module TopComb.Cech

open scoped Manifold ContDiff

namespace TopComb

/-- **The group `S³` of the unit quaternions is a Lie group.** -/
theorem isFiniteDimRealLieGroup_quatSphere :
    TopologicalGroup.IsFiniteDimRealLieGroup QuatSphere :=
  Cech.EvenThom.isFiniteDimRealLieGroup_unitQuaternion.of_continuousMulEquiv
    { toMulEquiv := MulEquiv.mk Quaternion.unitaryHomeomorphSphere.symm.toEquiv
        fun a b => Quaternion.unitaryHomeomorphSphere.injective (Subtype.ext (by simp))
      continuous_toFun := Quaternion.unitaryHomeomorphSphere.symm.continuous
      continuous_invFun := Quaternion.unitaryHomeomorphSphere.continuous }

variable {m : ℕ} {W : Type} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]

/-! ### The principal bundle `W^T → S⁴` -/

/-- `diag(q, 1, …, 1)` commutes with the torus `T`. -/
theorem commute_quatU_torus {A : QuatUnitary (Fin 2 ⊕ Fin m)} (hA : A ∈ quatTorus m)
    (q : QuatSphere) : A * quatU q = quatU q * A := by
  obtain ⟨t, rfl⟩ := hA
  refine Subtype.ext ?_
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = Sum.inl 0
  · subst hi
    have h : circleToQuat (torusEntry t (Sum.inl 0 : Fin 2 ⊕ Fin m)) = 1 := map_one _
    beta_reduce
    rw [h]
    exact (one_mul _).trans (mul_one _).symm
  · simp [hi]

/-- **The action of `S³` on `W^T`** through `diag(q, 1, …, 1)`. -/
instance quatActionFixedPoints : MulAction QuatSphere (fixedPoints (quatTorus m) W) where
  smul q w := ⟨quatU (m := m) q • (w : W), fun t => by
    change (t : QuatUnitary (Fin 2 ⊕ Fin m)) • quatU (m := m) q • (w : W) = _
    rw [smul_smul, commute_quatU_torus t.2, mul_smul]
    exact congrArg _ (w.2 t)⟩
  one_smul w := Subtype.ext (by
    change quatU (m := m) 1 • (w : W) = w
    rw [map_one, one_smul])
  mul_smul p q w := Subtype.ext (by
    change quatU (m := m) (p * q) • (w : W) = quatU (m := m) p • quatU (m := m) q • (w : W)
    rw [map_mul, mul_smul])

omit [TopologicalSpace W] in
theorem coe_quat_smul (q : QuatSphere) (w : fixedPoints (quatTorus m) W) :
    ((q • w : fixedPoints (quatTorus m) W) : W) = quatU (m := m) q • (w : W) :=
  rfl

instance [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] :
    ContinuousSMul QuatSphere (fixedPoints (quatTorus m) W) :=
  ⟨((continuous_quatU.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem fixedPoints_quat_isotropy (s : SpaceOver (quatDiskOrbitType m) W)
    (w : fixedPoints (quatTorus m) W) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (w : W) = quatStabOne m :=
  ((mem_fixedPoints_quatTorus_iff s w).1 w.2).1

/-- **`S³` acts freely on `W^T`.** -/
theorem quat_smul_eq_self (s : SpaceOver (quatDiskOrbitType m) W) (q : QuatSphere)
    (w : fixedPoints (quatTorus m) W) (h : q • w = w) : q = 1 := by
  refine quatU_smul_injective (fixedPoints_quat_isotropy s w) ?_
  rw [map_one, one_smul]
  exact congrArg Subtype.val h

variable [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W]

/-- **The projection `W^T → S⁴`.** -/
def quatTorusProj (s : SpaceOver (quatDiskOrbitType m) W) :
    C(fixedPoints (quatTorus m) W, SphereFour) :=
  ⟨fun w => ⟨s.proj (w : W),
    mem_sphere_zero_iff_norm.2 ((mem_fixedPoints_quatTorus_iff s w).1 w.2).2⟩,
    (continuous_subtype_val.comp (s.continuous_proj.comp continuous_subtype_val)).subtype_mk _⟩

omit [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] in
theorem coe_quatTorusProj (s : SpaceOver (quatDiskOrbitType m) W)
    (w : fixedPoints (quatTorus m) W) :
    (quatTorusProj s w : WithLp 2 (ℍ[ℝ] × ℝ)) = s.proj (w : W) :=
  rfl

omit [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] in
theorem quatTorusProj_eq_iff (s : SpaceOver (quatDiskOrbitType m) W)
    (w w' : fixedPoints (quatTorus m) W) :
    quatTorusProj s w = quatTorusProj s w' ↔ w ∈ orbit QuatSphere w' := by
  constructor
  · intro h
    have h1 : s.proj (w' : W) = s.proj (w : W) := Subtype.ext (congrArg Subtype.val h).symm
    obtain ⟨z, hz, -⟩ := existsUnique_quatU_smul (fixedPoints_quat_isotropy s w')
      (fixedPoints_quat_isotropy s w) (s.mem_orbit_of_proj_eq h1)
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    have h : s.proj (quatU (m := m) z • (w' : W)) = s.proj w' := s.proj_smul _ _
    exact Subtype.ext (congrArg (Subtype.val : DiskFive → _) h)

omit [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] in
theorem quatTorusProj_surjective (s : SpaceOver (quatDiskOrbitType m) W) :
    Function.Surjective (quatTorusProj s) := fun b => by
  obtain ⟨r, hr⟩ := s.homeo.surjective ⟨b, sphere_subset_closedBall b.2⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective r
  have h1 : (s.proj x : WithLp 2 (ℍ[ℝ] × ℝ)) = b := congrArg Subtype.val hr
  have ht := s.orbitTypeOf_eq x
  have hx : ‖(s.proj x : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1 := by
    rw [h1]
    exact mem_sphere_zero_iff_norm.1 b.2
  rw [quatDiskOrbitType, ite_eq_left hx] at ht
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ht
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
  refine ⟨⟨g • x, mem_fixedPoints_iff_le.2 ?_⟩, Subtype.ext ?_⟩
  · rw [hg]
    exact quatTorus_le_stabOne
  · rw [coe_quatTorusProj, ← h1, s.proj_smul]

variable [T2Space W]

omit [T2Space W] in
/-- **An `Sp(n)`-space over `D⁵` is compact.** -/
theorem compactSpace_of_spaceOver_diskFive (s : SpaceOver (quatDiskOrbitType m) W) :
    CompactSpace W :=
  compactSpace_iff_orbitRel_quotient.2 s.homeo.symm.compactSpace

theorem isClosed_fixedPoints_quatTorus : IsClosed (fixedPoints (quatTorus m) W) := by
  have h : fixedPoints (quatTorus m) W =
      ⋂ g : quatTorus m, {w | (g : QuatUnitary (Fin 2 ⊕ Fin m)) • w = w} := by
    ext w
    rw [mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul _) continuous_id

theorem compactSpace_fixedPoints_quatTorus (s : SpaceOver (quatDiskOrbitType m) W) :
    CompactSpace (fixedPoints (quatTorus m) W) :=
  have := compactSpace_of_spaceOver_diskFive s
  isCompact_iff_compactSpace.1 isClosed_fixedPoints_quatTorus.isCompact

/-- The homeomorphism `W^T/S³ ≅ S⁴`. -/
def quatTorusOrbitHomeomorph (s : SpaceOver (quatDiskOrbitType m) W) :
    orbitRel.Quotient QuatSphere (fixedPoints (quatTorus m) W) ≃ₜ SphereFour :=
  have := compactSpace_fixedPoints_quatTorus s
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (quatTorusProj s) fun a b h =>
        (quatTorusProj_eq_iff s a b).2 (orbitRel_apply.1 h))
      ⟨fun a b => Quotient.inductionOn₂ a b fun a b h =>
          Quotient.sound (orbitRel_apply.2 ((quatTorusProj_eq_iff s a b).1 h)),
        fun b => by
          obtain ⟨w, hw⟩ := quatTorusProj_surjective s b
          exact ⟨Quotient.mk _ w, hw⟩⟩)
    ((quatTorusProj s).continuous.quotient_lift _)

/-- **`W^T → S⁴` is a principal `S³`-bundle** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)): it has equivariant charts `S³ × U ≅ p⁻¹(U)` for the action of
`S³` through `diag(q, 1, …, 1)`. -/
theorem hasEquivariantCharts_quatTorusProj (s : SpaceOver (quatDiskOrbitType m) W) :
    HasEquivariantCharts QuatSphere (quatTorusProj s) := by
  have := compactSpace_fixedPoints_quatTorus s
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_quatSphere
  have : LieGroup (𝓡 d) ∞ QuatSphere := hL
  exact (hasEquivariantCharts_of_lieGroup (𝓡 d) (quat_smul_eq_self s)).congrBase
    (quatTorusOrbitHomeomorph s) fun _ => rfl

theorem isLocallyEuclideanAt_quatSphere (q : QuatSphere) : IsLocallyEuclideanAt q 3 := by
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) q

theorem isLocallyEuclideanAt_sphereFour (b : SphereFour) : IsLocallyEuclideanAt b 4 := by
  have : Fact (finrank ℝ (WithLp 2 (ℍ[ℝ] × ℝ)) = 4 + 1) := ⟨finrank_quat_prod_real⟩
  simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 4)) b

/-- **`W^T` is a `7`-manifold.** -/
theorem isLocallyEuclideanAt_fixedPoints_quatTorus (s : SpaceOver (quatDiskOrbitType m) W)
    (w : fixedPoints (quatTorus m) W) : IsLocallyEuclideanAt w 7 := by
  have hc := hasEquivariantCharts_quatTorusProj s
  obtain ⟨φ, -, hw⟩ := hc.exists_chart (quatTorusProj s w)
  have hO : IsOpen (quatTorusProj s ⁻¹' φ.base) := φ.isOpen_base.preimage hc.continuous_proj
  have he : IsOpenEmbedding fun z => (φ.toHomeomorph z : fixedPoints (quatTorus m) W) :=
    hO.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding
  have h := ((isLocallyEuclideanAt_quatSphere (φ.toHomeomorph.symm ⟨w, hw⟩).1).prod
    (IsLocallyEuclideanAt.of_map φ.isOpen_base.isOpenEmbedding_subtypeVal
      (isLocallyEuclideanAt_sphereFour (φ.toHomeomorph.symm ⟨w, hw⟩).2))).map he
  simpa using h

/-- **`W^T` is a `7`-manifold**, compact by `TopComb.compactSpace_fixedPoints_quatTorus`. -/
theorem isLocallyEuclidean_fixedPoints_quatTorus (s : SpaceOver (quatDiskOrbitType m) W) :
    Cech.IsLocallyEuclidean 7 (fixedPoints (quatTorus m) W) :=
  Cech.isLocallyEuclidean_iff.2 (isLocallyEuclideanAt_fixedPoints_quatTorus s)

/-! ### When `W^T` is a sphere -/

/-- **If `W^T` is an integral Čech cohomology sphere, then it is a cohomology `7`-sphere and
the class of `W` is `±1`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252). -/
theorem natAbs_quatClass_eq_one_of_fixedPoints (s : SpaceOver (quatDiskOrbitType m) W) {r : ℕ}
    (hr : IsIntCohomologySphere (fixedPoints (quatTorus m) W) r) :
    r = 7 ∧ (quatClass s).natAbs = 1 := by
  have := compactSpace_fixedPoints_quatTorus s
  have := (isLocallyEuclidean_fixedPoints_quatTorus s).secondCountableTopology_of_compactSpace
  obtain ⟨c⟩ := nonempty_quatSections (s.singularPart diskFiveCollar)
    (quatDiskOrbitType_onI_zero m)
  have h7 : r = 7 := hr.eq_of_isLocallyEuclideanAt (by norm_num) isOpen_univ isClosed_univ
    ⟨(fixedSolidQuatTori c).up (⟨0, by simp⟩, 1), mem_univ _⟩
    fun w _ => isLocallyEuclideanAt_fixedPoints_quatTorus s w
  refine ⟨h7, ?_⟩
  rw [quatClass, quatClutchingDegree_eq _ c]
  exact (fixedSolidQuatTori c).natAbs_eq_one hr (by omega)

/-- **The points `(e₀ a, e₀ b)` are the points of `S^{8n-1}` fixed by `T`**: a homeomorphism
`(S^{8n-1})^T ≅ S⁷`. -/
theorem nonempty_fixedPoints_quatPairSphere_homeomorph :
    Nonempty (fixedPoints (quatTorus m) (QuatPairSphere m) ≃ₜ SphereSeven) := by
  have hrow (x : SphereSeven) : ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℍ[ℝ]) x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  let f : SphereSeven → fixedPoints (quatTorus m) (QuatPairSphere m) := fun x =>
    ⟨QuatPairSphere.row (x.1 0) (x.1 1) (hrow x), mem_fixedPoints_iff_le.2 (by
      rw [QuatPairSphere.stabilizer_row]
      exact quatTorus_le_stabOne)⟩
  have hx (j : Fin 2) : Continuous fun x : SphereSeven => x.1 j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hf : Continuous f := (QuatPairSphere.continuous_row (hx 0) (hx 1) hrow).subtype_mk _
  have hinj : Function.Injective f := fun x y h => by
    have h1 (j : Fin 2) := congrArg
      (fun z : fixedPoints (quatTorus m) (QuatPairSphere m) => z.1.col j (Sum.inl 0)) h
    have h2 (a b : ℍ[ℝ]) (h : (Pi.single (Sum.inl 0) a : Fin 2 ⊕ Fin m → ℍ[ℝ]) (Sum.inl 0) =
        (Pi.single (Sum.inl 0) b : Fin 2 ⊕ Fin m → ℍ[ℝ]) (Sum.inl 0)) : a = b := by
      simpa using h
    exact Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨h2 _ _ (h1 0), h2 _ _ (h1 1)⟩))
  have hsurj : Function.Surjective f := fun A => by
    have hA := mem_fixedPoints_iff_le.1 A.2
    rw [QuatPairSphere.stabilizer_eq] at hA
    have h0 := eq_single_of_quatTorus_le (hA.trans inf_le_left)
    have h1 := eq_single_of_quatTorus_le (hA.trans inf_le_right)
    have hs := A.1.sum_norm_sq
    rw [h0, h1, QuatPairSphere.sum_norm_sq_single, QuatPairSphere.sum_norm_sq_single] at hs
    refine ⟨⟨WithLp.toLp 2 fun j => A.1.col j (Sum.inl 0), ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      exact hs
    · exact Subtype.ext (QuatPairSphere.ext_col h0.symm h1.symm)
  have : CompactSpace SphereSeven := by
    have : FiniteDimensional ℝ (PiLp 2 fun _ : Fin 2 => ℍ[ℝ]) :=
      Module.finite_of_finrank_eq_succ finrank_quat_pair
    exact isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf).symm⟩

theorem isIntCohomologySphere_sphereSeven : IsIntCohomologySphere SphereSeven 7 :=
  have : FiniteDimensional ℝ (PiLp 2 fun _ : Fin 2 => ℍ[ℝ]) :=
    Module.finite_of_finrank_eq_succ finrank_quat_pair
  isIntCohomologySphere_sphere (by norm_num) finrank_quat_pair

/-- A space of class `±1` is equivalent to `S^{8n-1}` with the linear action as an
`Sp(n)`-space. -/
theorem nonempty_equivariantHomeomorph_of_natAbs_quatClass
    (s : SpaceOver (quatDiskOrbitType m) W) (h : (quatClass s).natAbs = 1) :
    Nonempty (EquivariantHomeomorph (QuatUnitary (Fin 2 ⊕ Fin m)) W (QuatPairSphere m)) := by
  rcases (natAbs_quatClass_eq_one_iff s).1 h with ⟨θ, -⟩ | ⟨θ, -⟩ <;> exact ⟨θ⟩

/-- **`W^T` is a `7`-sphere exactly when the class of `W` is `±1`** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.5.2 (p. 252)). For a Hausdorff `Sp(n)`-space `W` over
`D⁵` the following are equivalent: `W^T` is an integral Čech cohomology sphere (of any dimension);
`W^T` is homeomorphic to `S⁷`; the class of `W` in `π₃(S³) = ℤ` is `±1`. -/
theorem fixedPoints_quatTorus_sphere_tfae (s : SpaceOver (quatDiskOrbitType m) W) :
    [∃ r, IsIntCohomologySphere (fixedPoints (quatTorus m) W) r,
      Nonempty (fixedPoints (quatTorus m) W ≃ₜ SphereSeven),
      (quatClass s).natAbs = 1].TFAE := by
  tfae_have 1 → 3 := fun ⟨r, hr⟩ => (natAbs_quatClass_eq_one_of_fixedPoints s hr).2
  tfae_have 3 → 2 := by
    intro h
    obtain ⟨e⟩ := nonempty_fixedPoints_quatPairSphere_homeomorph (m := m)
    obtain ⟨θ⟩ := nonempty_equivariantHomeomorph_of_natAbs_quatClass s h
    refine ⟨(θ.toHomeomorph.subtype fun w => ?_).trans e⟩
    rw [mem_fixedPoints_iff_le, mem_fixedPoints_iff_le]
    exact iff_of_eq (congrArg _ (stabilizer_equivariantHomeomorph θ w).symm)
  tfae_have 2 → 1 := fun ⟨e⟩ => ⟨7, isIntCohomologySphere_sphereSeven.of_homeomorph e.symm⟩
  tfae_finish

/-! ### Homology spheres -/

/-- **If `W` is an integral Čech cohomology sphere, then so is `W^T`** (Theorem III.10.2), of
dimension `7`, and the class of `W` is `±1` (Bredon, *Introduction to Compact Transformation
Groups*, p. 252). -/
theorem natAbs_quatClass_eq_one (s : SpaceOver (quatDiskOrbitType m) W) {r : ℕ}
    (hW : IsIntCohomologySphere W r) :
    IsIntCohomologySphere (fixedPoints (quatTorus m) W) 7 ∧ (quatClass s).natAbs = 1 := by
  have := compactSpace_of_spaceOver_diskFive s
  obtain ⟨c⟩ := nonempty_quatSections (s.singularPart diskFiveCollar)
    (quatDiskOrbitType_onI_zero m)
  let _ : MulAction (Fin (m + 1) → Circle) W := MulAction.compHom W (quatTorusHom m)
  have : ContinuousSMul (Fin (m + 1) → Circle) W :=
    ⟨(continuous_quatTorusHom.comp continuous_fst).smul continuous_snd⟩
  have hfix : fixedPoints (Fin (m + 1) → Circle) W = fixedPoints (quatTorus m) W := by
    ext w
    constructor
    · rintro h ⟨_, t, rfl⟩
      exact h t
    · exact fun h t => h ⟨quatTorusHom m t, t, rfl⟩
  have hfin : TorusFinitistic (m + 1) W := fun S _ _ => finitistic_of_compactSpace
  obtain ⟨q, hq⟩ : ∃ q, IsIntCohomologySphere (fixedPoints (quatTorus m) W) q := by
    rcases torus_fixed_isIntCohomologySphere_of_torusFinitistic hfin
        (finite_range_comap_stabilizer_quat s) hW with ⟨h, -⟩ | ⟨q, -, h, -⟩
    · have hne : Nonempty (fixedPoints (quatTorus m) W) :=
        ⟨(fixedSolidQuatTori c).up (⟨0, by simp⟩, 1)⟩
      rw [hfix] at h
      exact absurd hne (not_nonempty_iff.2 h)
    · rw [hfix] at h
      exact ⟨q, h⟩
  obtain ⟨rfl, h⟩ := natAbs_quatClass_eq_one_of_fixedPoints s hq
  exact ⟨hq, h⟩

/-- `S^{8n-1}`, `n = m + 2`, is an integral Čech cohomology `(8n - 1)`-sphere. -/
theorem isIntCohomologySphere_quatPairSphere :
    IsIntCohomologySphere (QuatPairSphere m) (8 * (m + 2) - 1) :=
  have : FiniteDimensional ℝ (QuatPairs m) := Module.finite_of_finrank_eq_succ finrank_quatPairs
  isIntCohomologySphere_sphere (E := QuatPairs m) (by omega) (finrank_quatPairs.trans (by omega))

/-- **The homology spheres among the `Sp(n)`-spaces over `D⁵`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)): `W` is an integral Čech cohomology
`(8n - 1)`-sphere if and only if its class in `π₃(S³) = ℤ` is `±1`. -/
theorem quatOverDisk_isIntCohomologySphere_iff (s : SpaceOver (quatDiskOrbitType m) W) :
    IsIntCohomologySphere W (8 * (m + 2) - 1) ↔ (quatClass s).natAbs = 1 := by
  refine ⟨fun h => (natAbs_quatClass_eq_one s h).2, fun h => ?_⟩
  obtain ⟨θ⟩ := nonempty_equivariantHomeomorph_of_natAbs_quatClass s h
  exact isIntCohomologySphere_quatPairSphere.of_homeomorph θ.symm.toHomeomorph

/-- **A homology sphere is the linear action up to reflection**: if `W` is an integral Čech
cohomology sphere, of any dimension, then `W` is equivalent over `D⁵` to `S^{8n-1}` with the linear
action of `Sp(n)` or to its reflection. -/
theorem quatOverDisk_equivalent_or_reflect (s : SpaceOver (quatDiskOrbitType m) W) {r : ℕ}
    (hW : IsIntCohomologySphere W r) :
    s.Equivalent (quatSphereSpaceOver m) ∨ s.Equivalent (quatSphereSpaceOver m).quatReflect :=
  (natAbs_quatClass_eq_one_iff s).1 (natAbs_quatClass_eq_one s hW).2

/-- **A homology sphere `W` is `S^{8n-1}` with the linear action** as an `Sp(n)`-space (Bredon,
*Introduction to Compact Transformation Groups*, Example V.5.2 (p. 252)). -/
theorem nonempty_equivariantHomeomorph_quatPairSphere (s : SpaceOver (quatDiskOrbitType m) W)
    {r : ℕ} (hW : IsIntCohomologySphere W r) :
    Nonempty (EquivariantHomeomorph (QuatUnitary (Fin 2 ⊕ Fin m)) W (QuatPairSphere m)) :=
  nonempty_equivariantHomeomorph_of_natAbs_quatClass s (natAbs_quatClass_eq_one s hW).2

end TopComb
