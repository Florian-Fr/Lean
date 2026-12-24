module

public import TopComb.TransformationGroups.UnitaryOverDiskChernTheorem
public import TopComb.TransformationGroups.BundleExercises.TwistedFamilies

/-!
# The principal circle bundle `W^T → S²` of a `U(n)`-space over `D³`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.5.2
(pp. 251–252). Let `W` be a `U(n)`-space over `D³` with orbit type `U(n)/U(n - 1)` over `S²` and
`U(n)/U(n - 2)` over the interior, `n = m + 2`, and let `T` be the torus of the matrices
`diag(1, z₂, …, z_n)`. The circle `N(U(n - 1))/U(n - 1)`, acting through `diag(z, 1, …, 1)`, acts
freely on `W^T`, and `W^T → S²` is the principal `S¹`-bundle associated with the singular part `σ`
of `W`.

* `TopComb.hasEquivariantCharts_unitaryTorusProj`: `W^T → S²` is a principal `S¹`-bundle.
* `TopComb.isQuotientMap_torusExtension`, `TopComb.torusExtension_eq_iff`: `σ` is
  `U(n)/U(n - 1) ×_{S¹} W^T`.
* `TopComb.fixedPoints_unitaryTorus_sphere_tfae`: `W^T` is an integral cohomology sphere if and
  only if it is homeomorphic to `S³`, if and only if `c₁(σ) = ±1`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TauCeti Topology

open scoped Manifold ContDiff

namespace TopComb

variable {m : ℕ} {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]

theorem fixedPoints_isotropy (s : SpaceOver (diskOrbitType m) W)
    (w : fixedPoints (unitaryTorus m) W) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (w : W) = unitaryStabOne m :=
  ((mem_fixedPoints_unitaryTorus_iff s w).1 w.2).1

/-- `diag(z, 1, …, 1)` commutes with the torus `T`. -/
theorem commute_circleU_torus {A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ} (hA : A ∈ unitaryTorus m)
    (z : Circle) : A * circleU z = circleU z * A :=
  commute_circleU (unitaryTorus_le_stabOne hA) z

/-- **The action of the circle on `W^T`** through `diag(z, 1, …, 1)`. -/
instance circleActionFixedPoints : MulAction Circle (fixedPoints (unitaryTorus m) W) where
  smul z w := ⟨circleU (m := m) z • (w : W), fun t => by
    change (t : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) • circleU (m := m) z • (w : W) = _
    rw [smul_smul, commute_circleU_torus t.2, mul_smul]
    exact congrArg _ (w.2 t)⟩
  one_smul w := Subtype.ext (by
    change circleU (m := m) 1 • (w : W) = w
    rw [map_one, one_smul])
  mul_smul z z' w := Subtype.ext (by
    change circleU (m := m) (z * z') • (w : W) = circleU (m := m) z • circleU (m := m) z' • (w : W)
    rw [map_mul, mul_smul])

omit [TopologicalSpace W] in
theorem coe_circle_smul (z : Circle) (w : fixedPoints (unitaryTorus m) W) :
    ((z • w : fixedPoints (unitaryTorus m) W) : W) = circleU (m := m) z • (w : W) :=
  rfl

instance [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] :
    ContinuousSMul Circle (fixedPoints (unitaryTorus m) W) :=
  ⟨((continuous_circleU.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- **The circle acts freely on `W^T`.** -/
theorem circle_smul_eq_self (s : SpaceOver (diskOrbitType m) W) (z : Circle)
    (w : fixedPoints (unitaryTorus m) W) (h : z • w = w) : z = 1 := by
  refine circleU_smul_injective (fixedPoints_isotropy s w) ?_
  rw [map_one, one_smul]
  exact congrArg Subtype.val h

variable [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]

/-- **The projection `W^T → S²`.** -/
def unitaryTorusProj (s : SpaceOver (diskOrbitType m) W) :
    C(fixedPoints (unitaryTorus m) W, SphereTwo) :=
  ⟨fun w => ⟨s.proj (w : W),
    mem_sphere_zero_iff_norm.2 ((mem_fixedPoints_unitaryTorus_iff s w).1 w.2).2⟩,
    (continuous_subtype_val.comp (s.continuous_proj.comp continuous_subtype_val)).subtype_mk _⟩

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] in
theorem coe_unitaryTorusProj (s : SpaceOver (diskOrbitType m) W)
    (w : fixedPoints (unitaryTorus m) W) :
    (unitaryTorusProj s w : EuclideanSpace ℝ (Fin 3)) = s.proj (w : W) :=
  rfl

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] in
theorem unitaryTorusProj_eq_iff (s : SpaceOver (diskOrbitType m) W)
    (w w' : fixedPoints (unitaryTorus m) W) :
    unitaryTorusProj s w = unitaryTorusProj s w' ↔ w ∈ orbit Circle w' := by
  constructor
  · intro h
    have h1 : s.proj (w' : W) = s.proj (w : W) := Subtype.ext (congrArg Subtype.val h).symm
    obtain ⟨z, hz, -⟩ := existsUnique_circleU_smul (fixedPoints_isotropy s w')
      (fixedPoints_isotropy s w) (s.mem_orbit_of_proj_eq h1)
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    have h : s.proj (circleU (m := m) z • (w' : W)) = s.proj w' := s.proj_smul _ _
    exact Subtype.ext (congrArg (Subtype.val : DiskThree → _) h)

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] in
/-- Every point of `σ` is in the orbit of a point of `W^T`. -/
theorem exists_smul_fixedPoints_eq (s : SpaceOver (diskOrbitType m) W) {x : W}
    (hx : ‖(s.proj x : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    ∃ (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (w : fixedPoints (unitaryTorus m) W),
      g • (w : W) = x := by
  have ht := s.orbitTypeOf_eq x
  rw [diskOrbitType, ite_eq_left hx] at ht
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ht
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
  refine ⟨g⁻¹, ⟨g • x, mem_fixedPoints_iff_le.2 ?_⟩, inv_smul_smul g x⟩
  rw [hg]
  exact unitaryTorus_le_stabOne

variable [T2Space W]

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W] in
theorem unitaryTorusProj_surjective (s : SpaceOver (diskOrbitType m) W) :
    Function.Surjective (unitaryTorusProj s) := fun b => by
  obtain ⟨q, hq⟩ := s.homeo.surjective ⟨b, sphere_subset_closedBall b.2⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hx : s.proj x = ⟨b, sphere_subset_closedBall b.2⟩ := hq
  have h1 : (s.proj x : EuclideanSpace ℝ (Fin 3)) = b := congrArg Subtype.val hx
  obtain ⟨g, w, hw⟩ := exists_smul_fixedPoints_eq s (x := x) (by
    rw [h1]
    exact mem_sphere_zero_iff_norm.1 b.2)
  refine ⟨w, Subtype.ext ?_⟩
  rw [coe_unitaryTorusProj, ← h1, ← hw, s.proj_smul]

theorem compactSpace_fixedPoints_unitaryTorus (s : SpaceOver (diskOrbitType m) W) :
    CompactSpace (fixedPoints (unitaryTorus m) W) :=
  have := compactSpace_of_spaceOver_diskThree s
  isCompact_iff_compactSpace.1 isClosed_fixedPoints_unitaryTorus.isCompact

/-- The homeomorphism `W^T/S¹ ≅ S²`. -/
def unitaryTorusOrbitHomeomorph (s : SpaceOver (diskOrbitType m) W) :
    orbitRel.Quotient Circle (fixedPoints (unitaryTorus m) W) ≃ₜ SphereTwo :=
  have := compactSpace_fixedPoints_unitaryTorus s
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (unitaryTorusProj s) fun a b h =>
        (unitaryTorusProj_eq_iff s a b).2 (orbitRel_apply.1 h))
      ⟨fun a b => Quotient.inductionOn₂ a b fun a b h =>
          Quotient.sound (orbitRel_apply.2 ((unitaryTorusProj_eq_iff s a b).1 h)),
        fun b => by
          obtain ⟨w, hw⟩ := unitaryTorusProj_surjective s b
          exact ⟨Quotient.mk _ w, hw⟩⟩)
    ((unitaryTorusProj s).continuous.quotient_lift _)

/-- **`W^T → S²` is a principal `S¹`-bundle** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)): it has equivariant charts `S¹ × U ≅ p⁻¹(U)` for the action of
`S¹` through `diag(z, 1, …, 1)`. -/
theorem hasEquivariantCharts_unitaryTorusProj (s : SpaceOver (diskOrbitType m) W) :
    HasEquivariantCharts Circle (unitaryTorusProj s) := by
  have := compactSpace_fixedPoints_unitaryTorus s
  exact (hasEquivariantCharts_of_lieGroup (𝓡 1) (circle_smul_eq_self s)).congrBase
    (unitaryTorusOrbitHomeomorph s) fun _ => rfl

/-! ### When `W^T` is a sphere -/

/-- **The points `(a e₀, b e₀)` are the points of `S^{4n-1}` fixed by `T`**: a homeomorphism
`S³ ≅ (S^{4n-1})^T`. -/
theorem nonempty_fixedPoints_unitarySphere_homeomorph :
    Nonempty (fixedPoints (unitaryTorus m) (UnitarySphere m) ≃ₜ
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  have hrow (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
      ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  let f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      fixedPoints (unitaryTorus m) (UnitarySphere m) := fun x =>
    ⟨UnitarySphere.row (x.1 0) (x.1 1) (hrow x), mem_fixedPoints_iff_le.2 (by
      rw [UnitarySphere.stabilizer_row]
      exact unitaryTorus_le_stabOne)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) _
    simp only [UnitarySphere.rowMat_apply]
    split_ifs
    · fin_cases j
      · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
      · exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
    · exact continuous_const
  have hinj : Function.Injective f := fun x y h => by
    have h1 (j : Fin 2) := congrFun (congrFun (congrArg
      (fun z : fixedPoints (unitaryTorus m) (UnitarySphere m) => z.1.val) h)
      (Sum.inl 0)) j
    refine Subtype.ext (PiLp.ext fun j => ?_)
    have h2 := h1 j
    change UnitarySphere.rowMat _ _ _ _ = UnitarySphere.rowMat _ _ _ _ at h2
    rw [UnitarySphere.rowMat_apply, UnitarySphere.rowMat_apply, ite_eq_left rfl,
      ite_eq_left rfl] at h2
    fin_cases j <;> exact h2
  have hsurj : Function.Surjective f := fun A => by
    have hA := fixedPoints_isotropy (unitarySphereSpaceOver m) A
    have h0 (i : Fin 2 ⊕ Fin m) (hi : i ≠ Sum.inl 0) (j : Fin 2) : A.1.val i j = 0 := by
      refine apply_eq_zero_of_le_stabOne (v := fun k => A.1.val k j) (fun g hg => ?_) hi
      rw [← hA, mem_stabilizer_iff] at hg
      rw [mem_unitaryVecStab]
      funext k
      exact congrFun (congrFun (congrArg UnitarySphere.val hg) k) j
    have hs : ∑ i, ‖A.1.val i 0‖ ^ 2 + ∑ i, ‖A.1.val i 1‖ ^ 2 = 1 := Subtype.prop A.1
    rw [Finset.sum_eq_single (Sum.inl 0) (fun i _ hi => by rw [h0 i hi]; simp) (by simp),
      Finset.sum_eq_single (Sum.inl 0) (fun i _ hi => by rw [h0 i hi]; simp) (by simp)] at hs
    refine ⟨⟨WithLp.toLp 2 fun j => A.1.val (Sum.inl 0) j, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
      exact hs
    · refine Subtype.ext (UnitarySphere.val_injective ?_)
      ext i j
      change UnitarySphere.rowMat _ _ i j = _
      rw [UnitarySphere.rowMat_apply]
      by_cases hi : i = Sum.inl 0
      · subst hi
        fin_cases j <;> rfl
      · rw [ite_eq_right hi, h0 i hi]
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf).symm⟩

theorem isIntCohomologySphere_sphereThree :
    Cech.IsIntCohomologySphere (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 3 :=
  Cech.isIntCohomologySphere_sphere (by omega) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
      Fintype.card_fin])

/-- **`W^T` is a `3`-sphere exactly when `c₁(σ) = ±1`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). For a Hausdorff `U(n)`-space `W` over `D³` the
following are equivalent: `W^T` is an integral Čech cohomology sphere (of any dimension); `W^T` is
homeomorphic to `S³`; `c₁(σ) = ±1`. -/
theorem fixedPoints_unitaryTorus_sphere_tfae (s : SpaceOver (diskOrbitType m) W) :
    [∃ r, Cech.IsIntCohomologySphere (fixedPoints (unitaryTorus m) W) r,
      Nonempty (fixedPoints (unitaryTorus m) W ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m)).natAbs =
        1].TFAE := by
  have := compactSpace_fixedPoints_unitaryTorus s
  tfae_have 1 → 3 := by
    rintro ⟨r, hr⟩
    obtain ⟨c⟩ := nonempty_hemisphereSections (s.singularPart diskThreeCollar)
      (diskOrbitType_onI_zero m)
    rw [clutchingDegree_eq _ c]
    exact ((fixedSolidTori c).natAbs_eq_one hr).2
  tfae_have 3 → 2 := by
    intro h
    obtain ⟨e⟩ := nonempty_fixedPoints_unitarySphere_homeomorph (m := m)
    have hθ : Nonempty (EquivariantHomeomorph (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W
        (UnitarySphere m)) := by
      rcases (natAbs_clutchingDegree_eq_one_iff s).1 h with ⟨θ, -⟩ | ⟨θ, -⟩ <;> exact ⟨θ⟩
    obtain ⟨θ⟩ := hθ
    refine ⟨(θ.toHomeomorph.subtype fun w => ?_).trans e⟩
    rw [mem_fixedPoints_iff_le, mem_fixedPoints_iff_le]
    exact iff_of_eq (congrArg _ (stabilizer_equivariantHomeomorph θ w).symm)
  tfae_have 2 → 1 := by
    rintro ⟨e⟩
    exact ⟨3, isIntCohomologySphere_sphereThree.of_homeomorph e.symm⟩
  tfae_finish

/-! ### The associated bundle -/

/-- **The map `U(n) × W^T → σ`, `(g, w) ↦ g w`**, onto the part `σ` of `W` over `S²`. -/
def torusExtension (s : SpaceOver (diskOrbitType m) W)
    (p : unitaryGroup (Fin 2 ⊕ Fin m) ℂ × fixedPoints (unitaryTorus m) W) :
    {x : W // ‖(s.proj x : EuclideanSpace ℝ (Fin 3))‖ = 1} :=
  ⟨p.1 • (p.2 : W), by
    rw [s.proj_smul]
    exact ((mem_fixedPoints_unitaryTorus_iff s p.2).1 p.2.2).2⟩

/-- **`U(n) × W^T → σ` is a quotient map.** -/
theorem isQuotientMap_torusExtension (s : SpaceOver (diskOrbitType m) W) :
    IsQuotientMap (torusExtension s) := by
  have := compactSpace_fixedPoints_unitaryTorus s
  have hc : Continuous (torusExtension s) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  refine IsQuotientMap.of_surjective_continuous (fun x => ?_) hc
  obtain ⟨g, w, h⟩ := exists_smul_fixedPoints_eq s x.2
  exact ⟨(g, w), Subtype.ext h⟩

omit [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W] in
/-- **`σ = U(n)/U(n - 1) ×_{S¹} W^T`** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 252)): `g w = g' w'` exactly when `w' = z w` and `g' diag(z, 1, …, 1)` lies in
`g U(n - 1)`, for some `z ∈ S¹`. -/
theorem torusExtension_eq_iff (s : SpaceOver (diskOrbitType m) W)
    (g g' : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (w w' : fixedPoints (unitaryTorus m) W) :
    torusExtension s (g, w) = torusExtension s (g', w') ↔
      ∃ z : Circle, w' = z • w ∧ g⁻¹ * (g' * circleU z) ∈ unitaryStabOne m := by
  rw [Subtype.ext_iff]
  change g • (w : W) = g' • (w' : W) ↔ _
  constructor
  · intro h
    have h1 : (w' : W) ∈ orbit (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (w : W) :=
      ⟨g'⁻¹ * g, by
        change (g'⁻¹ * g) • (w : W) = w'
        rw [mul_smul, h, inv_smul_smul]⟩
    obtain ⟨z, hz, -⟩ := existsUnique_circleU_smul (fixedPoints_isotropy s w)
      (fixedPoints_isotropy s w') h1
    refine ⟨z, Subtype.ext hz.symm, ?_⟩
    rw [← fixedPoints_isotropy s w, mem_stabilizer_iff, mul_smul, mul_smul, hz, ← h,
      inv_smul_smul]
  · rintro ⟨z, rfl, h⟩
    rw [← fixedPoints_isotropy s w, mem_stabilizer_iff, mul_smul, mul_smul,
      inv_smul_eq_iff] at h
    exact h.symm

end TopComb
