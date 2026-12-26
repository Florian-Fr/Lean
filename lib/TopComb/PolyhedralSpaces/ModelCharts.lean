module

public import TopComb.ModelSpaces.Homogeneity
public import TopComb.PolyhedralSpaces.ShortestPaths

/-!
# Polar coordinates in model spaces

A *model space* of curvature `κ` is a metric space that is isometric to the cone of curvature `κ`
over the unit sphere of a finite-dimensional Euclidean space `E`: Euclidean spaces for `κ = 0`,
spheres of radius `1 / √κ` for `κ > 0`, and hyperbolic spaces, scaled by `1 / √(-κ)`, for `κ < 0`.
Model spaces have polar coordinates at every point, with unit spheres as spaces of directions, and
the unit spheres have such coordinates themselves.

* `IsModelSpace κ X`, with instances for Euclidean spaces, spheres, hyperbolic spaces and the cones.
* `ConeCharts.euclidean E`, `ConeCharts.sphere E`, `ConeCharts.hyperbolic E`,
  `ConeCharts.modelSpace κ E`: polar coordinates.
* `isSphereLike_angSphere`: the unit sphere of an `n`-dimensional space.
* `ConeCharts.IsAntipodal`: in the spaces of directions a point at distance `π` from another point
  is its antipode.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.2.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones TopComb.Discontinuity TopComb.HyperbolicPlane
open scoped Topology RealInnerProductSpace

namespace TopComb.PolyhedralSpaces

universe u

/-- A **model space** of curvature `κ`: a space isometric to the cone of curvature `κ` over the unit
sphere of a finite-dimensional real inner product space. -/
class IsModelSpace (κ : ℝ) (X : Type u) [MetricSpace X] : Prop where
  exists_isometryEquiv : ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E), Nonempty (KCone κ (AngSphere E) ≃ᵢ X)

section Instances

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

instance (κ : ℝ) : IsModelSpace κ (KCone κ (AngSphere E)) := ⟨E, _, _, ‹_›, ⟨.refl _⟩⟩

/-- Euclidean spaces are model spaces of curvature `0`. -/
instance : IsModelSpace 0 E := ⟨E, _, _, ‹_›, ⟨KCone.euclideanEquiv E⟩⟩

/-- Hyperbolic spaces are model spaces of curvature `-1`. -/
instance : IsModelSpace (-1) (HyperbolicSpace E) := ⟨E, _, _, ‹_›, ⟨KCone.hyperbolicEquiv E⟩⟩

end Instances

theorem IsModelSpace.of_isometryEquiv {κ : ℝ} {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [h : IsModelSpace κ X] (e : X ≃ᵢ Y) : IsModelSpace κ Y := by
  obtain ⟨E, _, _, _, ⟨f⟩⟩ := h
  exact ⟨E, _, _, ‹_›, ⟨f.trans e⟩⟩

namespace ConeCharts

/-! ### Spheres -/

section Sphere

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_orthogonal_eq_zero (p : AngSphere E) (v : (ℝ ∙ (p : E))ᗮ) : ⟪(p : E), v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2

/-- The decomposition of `E` into the line of `p` and its orthogonal complement. -/
noncomputable def splitLinear (p : AngSphere E) :
    WithLp 2 (ℝ × (ℝ ∙ (p : E))ᗮ) →ₗ[ℝ] E where
  toFun z := z.fst • (p : E) + (z.snd : E)
  map_add' z w := by
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add]
    module
  map_smul' c z := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
    module

/-- The decomposition of `E` into the line of `p` and its orthogonal complement, as a linear
isometry. -/
noncomputable def splitIsometry (p : AngSphere E) :
    WithLp 2 (ℝ × (ℝ ∙ (p : E))ᗮ) ≃ₗᵢ[ℝ] E := by
  refine LinearIsometryEquiv.ofSurjective ((splitLinear p).isometryOfInner fun z w => ?_) ?_
  · change ⟪z.fst • (p : E) + (z.snd : E), w.fst • (p : E) + (w.snd : E)⟫ = _
    have h1 : ⟪(z.snd : E), (p : E)⟫ = 0 := by
      rw [real_inner_comm]
      exact inner_orthogonal_eq_zero p z.snd
    have h2 : ⟪(p : E), (p : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, p.coe_norm, one_pow]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, inner_orthogonal_eq_zero,
      h1, h2, WithLp.prod_inner_apply]
    simp [mul_comm]
  · intro y
    let v : (ℝ ∙ (p : E))ᗮ := ⟨y - ⟪(p : E), y⟫ • (p : E), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, p.coe_norm]
      ring⟩
    refine ⟨WithLp.toLp 2 (⟪(p : E), y⟫, v), ?_⟩
    change ⟪(p : E), y⟫ • (p : E) + (y - ⟪(p : E), y⟫ • (p : E)) = y
    abel

/-- Polar coordinates in the unit sphere of `E`: the directions at `p` are the unit vectors that are
orthogonal to `p`. -/
noncomputable def sphere (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConeCharts.{u, u} 1 (AngSphere E) where
  Base p := AngSphere (ℝ ∙ (p : E))ᗮ
  metric _ := inferInstance
  dist_le_pi := AngSphere.dist_le_pi
  chart p := (KCone.sphereEquiv (ℝ ∙ (p : E))ᗮ).trans (AngSphere.mapEquiv (splitIsometry p))
  chart_apex p := by
    rw [IsometryEquiv.trans_apply, KCone.sphereEquiv_apex]
    refine AngSphere.ext ?_
    change (splitLinear p) ((KCone.spherePole (ℝ ∙ (p : E))ᗮ :
      AngSphere (WithLp 2 (ℝ × (ℝ ∙ (p : E))ᗮ))) : WithLp 2 (ℝ × (ℝ ∙ (p : E))ᗮ)) = p
    rw [KCone.coe_spherePole]
    change (1 : ℝ) • (p : E) + ((0 : (ℝ ∙ (p : E))ᗮ) : E) = p
    simp

/-- **Unit spheres** of spaces of dimension at most `n` are sphere-like up to the dimension `n`. -/
theorem _root_.TopComb.PolyhedralSpaces.isSphereLike_angSphere [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) : IsSphereLike n (AngSphere E) := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.1 (Nat.le_zero.1 hn)
    exact ⟨fun p => p.coe_ne_zero (Subsingleton.elim _ _)⟩
  | succ n ih =>
    refine ⟨inferInstance, sphere E, fun p => ih ?_⟩
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p : E))
    rw [finrank_span_singleton p.coe_ne_zero] at h1
    lia

end Sphere

/-! ### Model spaces -/

section Model

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polar coordinates in a Euclidean space, with the unit sphere at each point. -/
noncomputable def euclidean : ConeCharts.{u, u} 0 E where
  Base _ := AngSphere E
  metric _ := inferInstance
  dist_le_pi := AngSphere.dist_le_pi
  chart p := (KCone.euclideanEquiv E).trans (IsometryEquiv.addRight p)
  chart_apex p := by simp

variable {E} in
theorem exp_euclidean (p : E) {r : ℝ} (hr : 0 ≤ r) (w : AngSphere E) :
    (euclidean E).exp p r w = p + r • (w : E) := by
  change KCone.euclideanEquiv E (KCone.mk 0 r w) + p = _
  rw [KCone.euclideanEquiv_mk hr, add_comm]

/-- Polar coordinates in a hyperbolic space. -/
noncomputable def hyperbolic : ConeCharts.{u, u} (-1) (HyperbolicSpace E) where
  Base _ := AngSphere E
  metric _ := inferInstance
  dist_le_pi := AngSphere.dist_le_pi
  chart p := (KCone.hyperbolicEquiv E).trans
    (ModelSpaces.exists_isometryEquiv_eq_origin p).choose.symm
  chart_apex p := by
    rw [IsometryEquiv.trans_apply, KCone.hyperbolicEquiv_apex, IsometryEquiv.symm_apply_eq]
    exact (ModelSpaces.exists_isometryEquiv_eq_origin p).choose_spec.symm

theorem _root_.TopComb.PolyhedralSpaces.exists_isometryEquiv_apex_eq [FiniteDimensional ℝ E]
    {κ : ℝ} (p : KCone κ (AngSphere E)) :
    ∃ F : KCone κ (AngSphere E) ≃ᵢ KCone κ (AngSphere E), F KCone.apex = p := by
  obtain ⟨F, hF⟩ := ModelSpaces.isFullyHomogeneous_kCone (E := E) κ {KCone.apex} (fun _ => p)
    (isometry_subsingleton)
  exact ⟨F, hF ⟨_, rfl⟩⟩

/-- Polar coordinates in the model space `KCone κ (AngSphere E)`. -/
noncomputable def modelSpace (κ : ℝ) [FiniteDimensional ℝ E] :
    ConeCharts.{u, u} κ (KCone κ (AngSphere E)) where
  Base _ := AngSphere E
  metric _ := inferInstance
  dist_le_pi := AngSphere.dist_le_pi
  chart p := (exists_isometryEquiv_apex_eq E p).choose
  chart_apex p := (exists_isometryEquiv_apex_eq E p).choose_spec

/-- Polar coordinates in an isometric space. -/
noncomputable def ofIsometryEquiv {κ : ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (K : ConeCharts κ X) (e : X ≃ᵢ Y) : ConeCharts κ Y where
  Base q := K.Base (e.symm q)
  metric _ := inferInstance
  dist_le_pi := K.dist_le_pi
  chart q := (K.chart (e.symm q)).trans e
  chart_apex q := by rw [IsometryEquiv.trans_apply, K.chart_apex, e.apply_symm_apply]

end Model

/-! ### Antipodal directions -/

/-- In the spaces of directions the points at distance `π` are **antipodal**: if `v` and `w` have
distance `π`, then the distances of any point to `v` and to `w` have the sum `π`. -/
def IsAntipodal {κ : ℝ} {X : Type*} [MetricSpace X] (K : ConeCharts κ X) : Prop :=
  ∀ (p : X) (u v w : K.Base p), dist v w = π → dist v u + dist u w = π

/-- In every space of directions there is an **antipode** of every direction. -/
def HasAntipodes {κ : ℝ} {X : Type*} [MetricSpace X] (K : ConeCharts κ X) : Prop :=
  ∀ (p : X) (w : K.Base p), ∃ v : K.Base p, dist v w = π

theorem _root_.TopComb.Discontinuity.AngSphere.exists_dist_eq_pi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : AngSphere E) :
    ∃ v : AngSphere E, dist v w = π :=
  ⟨-w, by rw [AngSphere.dist_neg_left, dist_self, sub_zero]⟩

theorem _root_.TopComb.Discontinuity.AngSphere.dist_add_dist_eq_pi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : AngSphere E} (u : AngSphere E)
    (h : dist v w = π) : dist v u + dist u w = π := by
  have h1 : dist (-v) w = 0 := by rw [AngSphere.dist_neg_left, h, sub_self]
  rw [← dist_eq_zero.1 h1, AngSphere.dist_neg_right, dist_comm u v]
  ring

end ConeCharts

/-- **Polar coordinates in a model space**: there are polar coordinates at every point, the spaces
of directions are sphere-like of some dimension, every direction has an antipode, and directions at
distance `π` are antipodal. -/
theorem IsModelSpace.exists_coneCharts (κ : ℝ) (X : Type u) [MetricSpace X] [h : IsModelSpace κ X] :
    ∃ (K : ConeCharts.{u, u} κ X) (n : ℕ), K.IsAntipodal ∧ K.HasAntipodes ∧
      ∀ p, IsSphereLike n (K.Base p) := by
  obtain ⟨E, _, _, _, ⟨e⟩⟩ := h
  exact ⟨(ConeCharts.modelSpace E κ).ofIsometryEquiv e, Module.finrank ℝ E,
    fun _ u _ _ h => AngSphere.dist_add_dist_eq_pi (E := E) u h,
    fun _ w => AngSphere.exists_dist_eq_pi (E := E) w,
    fun _ => isSphereLike_angSphere (E := E) le_rfl⟩

/-- The unit sphere of a nontrivial finite-dimensional space is a model space of curvature `1`. -/
instance (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] : IsModelSpace 1 (AngSphere E) := by
  let p : AngSphere E := Classical.arbitrary _
  exact ⟨(ℝ ∙ (p : E))ᗮ, _, _, inferInstance, ⟨(ConeCharts.sphere E).chart p⟩⟩

end TopComb.PolyhedralSpaces
