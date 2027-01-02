import TopComb.MetricThickening.CriticalSphere.RotationQuotientFiniteCW
import TauCeti.Geometry.Lie.Subgroup.Quotient
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import SphericalRips.RipsAttachGroup

/-!
# Orbit spaces of free actions of finite subgroups of `SO(m)`

Let `H` be a finite subgroup of the rotation group `SO(m)`, `m = n + 1`. This file shows that the
following compact orbit spaces have the homotopy type of finite CW complexes:

* `H \ SO(m)`, for the action of `H` by left multiplication
  (`SphericalRips.YdCW.finiteCWType_rotTot_quotient`);
* `H \ (SO(m) × S^r)`, for the action `h • (g, z) = (h g, L_h z / ‖L_h z‖)` induced by a linear
  representation `L` of `H` on `ℝ^{r+1}` (`SphericalRips.YdCW.finiteCWType_sphTot_quotient`).

The rotation group is a compact Lie group (`SphericalRips.YdCW.exists_lieGroup_SOg`, from its
closed embedding as a matrix group), the sphere is a smooth manifold, and `H` acts on both spaces
freely by diffeomorphisms. The orbit space of a free smooth action of a finite group on a compact
manifold is a compact manifold (`SphericalRips.YdCW.isManifold_orbitRel`: the charts of the orbit
space are charts of the manifold composed with local sections of the projection, and the
transition maps are smooth because locally they are translations by group elements), and compact
manifolds have finite CW type (`TauCeti.FiniteCWType.of_isManifold`, by Morse theory).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 21.13.
* J. Milnor, *Morse Theory*, Theorem 3.5.
-/

noncomputable section

open Matrix Set TauCeti TauCeti.Lie Topology MulAction
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace SphericalRips.YdCW

open SphericalRips.Attach

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local notation "SOMatrix(" m ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm m 0 : QuadraticForm ℝ (Fin m → ℝ)))

local notation "SOModel(" m ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ)) (SOMatrix(m)))

/-! ### The rotation group as a Lie group -/

set_option maxHeartbeats 600000 in
/-- **The rotation group `SO(n + 1)` is a Lie group** modelled on a finite-dimensional real
normed space. -/
theorem exists_lieGroup_SOg (n : ℕ) : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E (SOg (n + 1))),
    LieGroup 𝓘(ℝ, E) ∞ (SOg (n + 1)) := by
  let _ : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Matrix.linftyOpTopologicalSpace _ _ _
  let m := n + 1
  let data : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ)
      (SOMatrix(m)) (SOModel(m)) := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (by
    rw [MonoidHom.coe_range]
    exact QuadraticMap.isClosed_range_specialOrthogonalToGeneralLinear_realCliffordForm m)
  let : ChartedSpace (SOModel(m)) (SOMatrix(m)) := data.chartedSpace
  let : LieGroup 𝓘(ℝ, SOModel(m)) ∞ (SOMatrix(m)) := data.lieGroup
  let Q : QuadraticForm ℝ (Fin m → ℝ) := realCliffordForm m 0
  have hEmb : IsEmbedding (QuadraticMap.specialOrthogonalToGeneralLinear Q) := by
    convert QuadraticMap.isEmbedding_specialOrthogonalToGeneralLinear Q
    exact Matrix.linftyOpTopologicalSpace_eq (Fin m) (Fin m) ℝ
  let f : QuadraticMap.specialOrthogonalGroup Q →ₜ* Matrix.GeneralLinearGroup (Fin m) ℝ :=
    ⟨QuadraticMap.specialOrthogonalToGeneralLinear Q, hEmb.continuous⟩
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm m).trans
    (f.equivRangeOfIsEmbedding hEmb)
  let cs : ChartedSpace (SOModel(m)) (SOg m) := e.toHomeomorph.pullbackChartedSpace
  exact ⟨SOModel(m), inferInstance, inferInstance, inferInstance, cs,
    e.lieGroup_pullbackChartedSpace⟩

/-- The rotation group is compact. -/
instance compactSpace_SOg (n : ℕ) : CompactSpace (SOg (n + 1)) :=
  TopComb.CriticalSphere.RegularFrame.compactSpace_rotation n

/-! ### Orbit spaces of free smooth actions of finite groups -/

section FreeQuotient

variable {E H N G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [Group G] [MulAction G N]
  [ProperlyDiscontinuousSMul G N] [ContinuousConstSMul G N] [IsCancelSMul G N] [T2Space N]
  [LocallyCompactSpace N]

/-- The projection to the orbit space. -/
def orbMk (G : Type) {N : Type} [Group G] [MulAction G N] (x : N) : orbitRel.Quotient G N :=
  Quotient.mk _ x

omit [TopologicalSpace N] [ProperlyDiscontinuousSMul G N] [ContinuousConstSMul G N]
  [IsCancelSMul G N] [T2Space N] [LocallyCompactSpace N] in
theorem orbMk_eq_iff {x y : N} : orbMk G x = orbMk G y ↔ ∃ g : G, g • y = x :=
  Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff)

omit [TopologicalSpace N] [ProperlyDiscontinuousSMul G N] [ContinuousConstSMul G N]
  [IsCancelSMul G N] [T2Space N] [LocallyCompactSpace N] in
theorem orbMk_smul (g : G) (x : N) : orbMk G (g • x) = orbMk G x := orbMk_eq_iff.2 ⟨g, rfl⟩

omit [TopologicalSpace N] [ProperlyDiscontinuousSMul G N] [ContinuousConstSMul G N]
  [IsCancelSMul G N] [T2Space N] [LocallyCompactSpace N] in
theorem surjective_orbMk : Function.Surjective (orbMk G (N := N)) := Quotient.mk_surjective

theorem isLocalHomeomorph_orbMk : IsLocalHomeomorph (orbMk G (N := N)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul).isCoveringMap.isLocalHomeomorph

omit [ProperlyDiscontinuousSMul G N] [IsCancelSMul G N] [T2Space N] [LocallyCompactSpace N] in
/-- Two local sections of the projection differ near a point by an element of the group. -/
theorem eventually_eq_smul_of_section {e : OpenPartialHomeomorph N (orbitRel.Quotient G N)}
    (he : ∀ x, e x = orbMk G x) {x : N} (hx : orbMk G x ∈ e.target) :
    ∃ g : G, ∀ᶠ y in 𝓝 x, e.symm (orbMk G y) = g • y := by
  have h3 : orbMk G (e.symm (orbMk G x)) = orbMk G x := by rw [← he, e.right_inv hx]
  obtain ⟨g, hg⟩ := orbMk_eq_iff.1 h3
  refine ⟨g, ?_⟩
  have h4 : ∀ᶠ y in 𝓝 x, g • y ∈ e.source :=
    (continuous_const_smul g).continuousAt.eventually
      (e.open_source.mem_nhds (by
        change g • x ∈ e.source
        rw [hg]
        exact e.map_target hx))
  filter_upwards [h4] with y h5
  rw [← orbMk_smul g y, ← he, e.left_inv h5]

/-- The charts of the orbit space are charts of the manifold composed with local sections of
the projection. -/
theorem exists_chartAt_orbitRel_eq (q : orbitRel.Quotient G N) :
    ∃ (e : OpenPartialHomeomorph N (orbitRel.Quotient G N)) (z : N), (∀ x, e x = orbMk G x) ∧
      z ∈ e.source ∧ orbMk G z = q ∧ chartAt H q = e.symm ≫ₕ chartAt H z := by
  let hf := isLocalHomeomorph_orbMk (G := G) (N := N)
  let g := (surjective_orbMk (G := G) (N := N)).hasRightInverse
  refine ⟨(hf.localInverseAt (g.choose q)).symm, g.choose q,
    fun x => congrFun (hf.localInverseAt_symm (g.choose q)) x,
    hf.self_mem_localInverseAt_target, g.choose_spec q, ?_⟩
  rw [OpenPartialHomeomorph.symm_symm]
  rfl

theorem exists_eq_chartAt_orbitRel {e : OpenPartialHomeomorph (orbitRel.Quotient G N) H}
    (he : e ∈ atlas H (orbitRel.Quotient G N)) :
    ∃ q, e = chartAt H q := by
  obtain ⟨q, rfl⟩ := he
  exact ⟨q, rfl⟩

/-- **The orbit space of a free smooth action of a discrete group is a manifold.** Its charts are
those of `MulAction.instChartedSpaceQuotient`. -/
theorem isManifold_orbitRel [IsManifold I ∞ N]
    (hG : ∀ g : G, ContMDiff I I ∞ fun x : N => g • x) :
    IsManifold I ∞ (orbitRel.Quotient G N) := by
  refine isManifold_of_contDiffOn I ∞ _ fun c c' hc hc' => ?_
  obtain ⟨q, rfl⟩ := exists_eq_chartAt_orbitRel hc
  obtain ⟨q', rfl⟩ := exists_eq_chartAt_orbitRel hc'
  obtain ⟨e, z, he, -, -, h⟩ := exists_chartAt_orbitRel_eq (H := H) q
  obtain ⟨e', z', he', -, -, h'⟩ := exists_chartAt_orbitRel_eq (H := H) q'
  rw [h, h']
  intro u hu
  obtain ⟨⟨hu1, hu2⟩, w, rfl⟩ := hu
  simp only [mfld_simps] at hu1 hu2 ⊢
  set y := (chartAt H z).symm w with hy
  rw [he] at hu2
  obtain ⟨g, hg⟩ := eventually_eq_smul_of_section he' hu2.1
  have hy1 : y ∈ (chartAt H z).source := (chartAt H z).map_target hu1.1
  have hgy : g • y ∈ (chartAt H z').source := by
    rw [← hg.self_of_nhds]
    exact hu2.2
  have h1 := ((contMDiffAt_iff_of_mem_source hy1 hgy).1 (hG g y)).2
  have h2 : extChartAt I z y = I w := by simp [hy, (chartAt H z).right_inv hu1.1]
  rw [h2] at h1
  have h3 : Filter.Tendsto (fun v => (chartAt H z).symm (I.symm v)) (𝓝 (I w)) (𝓝 y) := by
    have h4 := (chartAt H z).continuousAt_symm hu1.1
    have h5 := I.continuous_symm.tendsto (I w)
    rw [I.left_inv] at h5
    exact h4.tendsto.comp h5
  refine (h1.congr_of_eventuallyEq ?_ ?_).mono inter_subset_right
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (h3.eventually hg)] with v hv
    simp [he, hv]
  · simp [he, ← hy, hg.self_of_nhds]

end FreeQuotient

/-- **Orbit spaces of free smooth actions of finite groups on compact manifolds have finite CW
type.** -/
theorem finiteCWType_orbitRel_quotient {E H N G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [CompactSpace N] [Group G] [Finite G] [MulAction G N] [ContinuousConstSMul G N]
    [IsCancelSMul G N] (hG : ∀ g : G, ContMDiff I I ∞ fun x : N => g • x) :
    FiniteCWType (orbitRel.Quotient G N) := by
  have := isManifold_orbitRel (I := I) hG
  exact FiniteCWType.of_isManifold (orbitRel.Quotient G N) I

/-! ### The two actions of a finite subgroup of `SO(n + 1)` -/

variable {n : ℕ} (H : Subgroup (SOg (n + 1)))

/-- The rotation group, with the action of `H` by left multiplication. -/
@[nolint unusedArguments]
def RotTot (_H : Subgroup (SOg (n + 1))) : Type := SOg (n + 1)

instance : TopologicalSpace (RotTot H) := inferInstanceAs (TopologicalSpace (SOg (n + 1)))
instance : T2Space (RotTot H) := inferInstanceAs (T2Space (SOg (n + 1)))
instance : CompactSpace (RotTot H) := inferInstanceAs (CompactSpace (SOg (n + 1)))

instance : MulAction H (RotTot H) where
  smul h g := ((h : SOg (n + 1)) * (show SOg (n + 1) from g) : SOg (n + 1))
  one_smul g := one_mul (show SOg (n + 1) from g)
  mul_smul a b g := mul_assoc (a : SOg (n + 1)) b (show SOg (n + 1) from g)

theorem rotTot_smul_def (h : H) (g : RotTot H) :
    h • g = ((h : SOg (n + 1)) * (show SOg (n + 1) from g) : SOg (n + 1)) := rfl

instance : ContinuousConstSMul H (RotTot H) where
  continuous_const_smul h :=
    (continuous_const.mul (continuous_id (X := SOg (n + 1))) : Continuous fun g : SOg (n + 1) ↦
      (h : SOg (n + 1)) * g)

instance : IsCancelSMul H (RotTot H) where
  right_cancel' a _ g h := Subtype.ext (mul_right_cancel (G := SOg (n + 1))
    (a := (a : SOg (n + 1))) (b := show SOg (n + 1) from g) h)

/-- **`H \ SO(n + 1)` has finite CW type.** -/
theorem finiteCWType_rotTot_quotient [Finite H] :
    FiniteCWType (orbitRel.Quotient H (RotTot H)) := by
  obtain ⟨E, _, _, _, cs, hL⟩ := exists_lieGroup_SOg n
  let : ChartedSpace E (RotTot H) := cs
  have : IsManifold 𝓘(ℝ, E) ∞ (RotTot H) := hL.toIsManifold
  refine finiteCWType_orbitRel_quotient 𝓘(ℝ, E) fun h ↦ ?_
  exact contMDiff_mul_left (I := 𝓘(ℝ, E)) (G := SOg (n + 1)) (a := (h : SOg (n + 1)))

/-! ### Spheres -/

variable (r : ℕ)

/-- The unit sphere of `ℝ^{r+1}`. -/
abbrev Sph : Set (EuclideanSpace ℝ (Fin (r + 1))) := Metric.sphere 0 1

instance factFinrankSph : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r + 1))) = r + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {r}

theorem ne_zero_of_mem_sph {z : EuclideanSpace ℝ (Fin (r + 1))} (hz : z ∈ Sph r) : z ≠ 0 := by
  rintro rfl
  simp at hz

/-- The radial projection `v ↦ v / ‖v‖` of a linear automorphism applied to a point of the
sphere. -/
def sphMap (L : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))
    (z : Sph r) : Sph r :=
  ⟨‖L z‖⁻¹ • L z, by
    have : L z ≠ 0 := by
      rw [ne_eq, L.map_eq_zero_iff]
      exact ne_zero_of_mem_sph z.2
    simp [norm_smul, this]⟩

theorem coe_sphMap (L : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))
    (z : Sph r) : (sphMap L z : EuclideanSpace ℝ (Fin (r + 1))) = ‖L z‖⁻¹ • L z := rfl

/-- The radial projection of a positive multiple. -/
theorem inv_norm_smul_pos {v : EuclideanSpace ℝ (Fin (r + 1))} {c : ℝ} (hc : 0 < c) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

theorem sphMap_one (z : Sph r) : sphMap (1 : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] _) z = z := by
  apply Subtype.ext
  have : ‖(z : EuclideanSpace ℝ (Fin (r + 1)))‖ = 1 := by simp
  show ‖(z : EuclideanSpace ℝ (Fin (r + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (r + 1))) = z
  rw [this, inv_one, one_smul]

theorem sphMap_mul (L L' : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))
    (z : Sph r) : sphMap (L * L') z = sphMap L (sphMap L' z) := by
  apply Subtype.ext
  have h0 : L' z ≠ 0 := by
    rw [ne_eq, L'.map_eq_zero_iff]
    exact ne_zero_of_mem_sph z.2
  have hc : 0 < ‖L' z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0)
  rw [coe_sphMap, coe_sphMap, coe_sphMap, map_smul, inv_norm_smul_pos hc]
  rfl

theorem continuous_sphMap
    (L : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1))) :
    Continuous (sphMap L) := by
  refine Continuous.subtype_mk ?_ _
  have hL : Continuous fun z : Sph r ↦ L z := L.continuous.comp continuous_subtype_val
  refine (hL.norm.inv₀ fun z ↦ ?_).smul hL
  rw [norm_ne_zero_iff, ne_eq, L.map_eq_zero_iff]
  exact ne_zero_of_mem_sph z.2

theorem contMDiff_sphMap
    (L : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1))) :
    ContMDiff (𝓡 r) (𝓡 r) ∞ (sphMap L) := by
  have hf : ContMDiff (𝓡 r) 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 1))) ∞
      fun z : Sph r ↦ ‖L z‖⁻¹ • L z := by
    intro z
    have h0 : L z ≠ 0 := by
      rw [ne_eq, L.map_eq_zero_iff]
      exact ne_zero_of_mem_sph z.2
    have hg : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ ‖L v‖⁻¹ • L v)
        (z : EuclideanSpace ℝ (Fin (r + 1))) := by
      have hLd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ L v) z :=
        L.contDiff.contDiffAt
      exact ((contDiffAt_norm ℝ h0).comp _ hLd).inv (norm_ne_zero_iff.2 h0) |>.smul hLd
    exact hg.comp_contMDiffAt (contMDiff_coe_sphere z)
  exact hf.codRestrict_sphere _

variable (r)

/-- The product `SO(n + 1) × S^r`, with the action of `H` given by
`h • (g, z) = (h g, L_h z / ‖L_h z‖)`. -/
@[nolint unusedArguments]
def SphTot (_H : Subgroup (SOg (n + 1)))
    (_L : _H →* (EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))) :
    Type :=
  SOg (n + 1) × Sph r

variable {r} (L : H →* (EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1))))

instance : TopologicalSpace (SphTot r H L) :=
  inferInstanceAs (TopologicalSpace (SOg (n + 1) × Sph r))
instance : T2Space (SphTot r H L) := inferInstanceAs (T2Space (SOg (n + 1) × Sph r))
instance : CompactSpace (SphTot r H L) := inferInstanceAs (CompactSpace (SOg (n + 1) × Sph r))

instance : MulAction H (SphTot r H L) where
  smul h p := (((h : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1,
    sphMap (L h) (p : SOg (n + 1) × Sph r).2) : SOg (n + 1) × Sph r)
  one_smul p := by
    change (((1 : H) : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1,
      sphMap (L 1) (p : SOg (n + 1) × Sph r).2) = p
    rw [map_one, sphMap_one]
    exact Prod.ext (one_mul _) rfl
  mul_smul a b p := by
    change (((a * b : H) : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1,
      sphMap (L (a * b)) (p : SOg (n + 1) × Sph r).2) =
      ((a : SOg (n + 1)) * ((b : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1),
        sphMap (L a) (sphMap (L b) (p : SOg (n + 1) × Sph r).2))
    rw [map_mul, sphMap_mul]
    exact Prod.ext (mul_assoc _ _ _) rfl

theorem sphTot_smul_def (h : H) (p : SphTot r H L) :
    h • p = (((h : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1,
      sphMap (L h) (p : SOg (n + 1) × Sph r).2) : SOg (n + 1) × Sph r) := rfl

instance : ContinuousConstSMul H (SphTot r H L) where
  continuous_const_smul h := by
    change Continuous fun p : SOg (n + 1) × Sph r ↦
      ((h : SOg (n + 1)) * p.1, sphMap (L h) p.2)
    exact (continuous_const.mul continuous_fst).prodMk ((continuous_sphMap _).comp continuous_snd)

instance : IsCancelSMul H (SphTot r H L) where
  right_cancel' a b p h := by
    have := congrArg (fun q : SOg (n + 1) × Sph r ↦ q.1) h
    exact Subtype.ext (mul_right_cancel (G := SOg (n + 1)) this)

/-- **`H \ (SO(n + 1) × S^r)` has finite CW type.** -/
theorem finiteCWType_sphTot_quotient [Finite H] :
    FiniteCWType (orbitRel.Quotient H (SphTot r H L)) := by
  obtain ⟨E, _, _, _, cs, hL⟩ := exists_lieGroup_SOg n
  let : ChartedSpace (ModelProd E (EuclideanSpace ℝ (Fin r))) (SphTot r H L) :=
    inferInstanceAs (ChartedSpace _ (SOg (n + 1) × Sph r))
  have : IsManifold (𝓘(ℝ, E).prod (𝓡 r)) ∞ (SphTot r H L) :=
    inferInstanceAs (IsManifold _ ∞ (SOg (n + 1) × Sph r))
  refine finiteCWType_orbitRel_quotient (𝓘(ℝ, E).prod (𝓡 r)) fun h ↦ ?_
  change ContMDiff (𝓘(ℝ, E).prod (𝓡 r)) (𝓘(ℝ, E).prod (𝓡 r)) ∞
    fun p : SOg (n + 1) × Sph r ↦ ((h : SOg (n + 1)) * p.1, sphMap (L h) p.2)
  exact ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (G := SOg (n + 1))
    (a := (h : SOg (n + 1)))).comp contMDiff_fst).prodMk
    ((contMDiff_sphMap (L h)).comp contMDiff_snd)

end SphericalRips.YdCW
