module

public import TopComb.CircleBoundaryIndex.OpenCollars
public import TopComb.CircleBoundaryIndex.InteriorManifold
public import TopComb.CircleBoundaryIndex.FramedGluing
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The collar of a punctured manifold

* `TopComb.OpenCollar.twist`: the composite of a collar with a homeomorphism of `S`;
* `TopComb.puncturedCollar`: for an open embedding `e : E → Y` the space `Y ∖ e(0)` has the collar
  `(t, y) ↦ e(t y)`, `0 < t < 1`, `‖y‖ = 1`;
* `TopComb.OpenCollar.exists_gluing_of_neck`: the smooth structure of a glued manifold when the
  identification of the collars is a diffeomorphism.
-/

noncomputable section

open Set Function Topology Manifold TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

/-- The composite of a collar with a homeomorphism of the base. -/
def OpenCollar.twist {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (c : OpenCollar X S)
    (φ : S ≃ₜ S) : OpenCollar X S where
  dist := c.dist
  proj x := φ.symm (c.proj x)
  size := c.size
  param p := c.param (p.1, φ p.2)
  continuous_dist := c.continuous_dist
  dist_pos := c.dist_pos
  size_pos := c.size_pos
  continuousOn_proj := φ.symm.continuous.comp_continuousOn c.continuousOn_proj
  continuousOn_param := c.continuousOn_param.comp (by fun_prop) fun _ h ↦ h
  dist_param t y h h' := c.dist_param t _ h h'
  proj_param t y h h' := by rw [c.proj_param t _ h h', φ.symm_apply_apply]
  param_dist x h := by
    rw [φ.apply_symm_apply]
    exact c.param_dist x h
  isCompact := c.isCompact

/-- **Gluing two manifolds with collared ends** whose necks are diffeomorphic. -/
theorem OpenCollar.exists_gluing_of_neck {E S X₁ X₂ : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace S] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [ChartedSpace E X₁] [ChartedSpace E X₂] [IsManifold 𝓘(ℝ, E) ∞ X₁]
    [IsManifold 𝓘(ℝ, E) ∞ X₂] [T2Space X₁] [T2Space X₂] (c₁ : OpenCollar X₁ S)
    (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size)
    (h₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c₁.neck c₂ h) c₁.collarSet)
    (h₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c₁.neck c₂ h).symm c₂.collarSet) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧ CompactSpace Y ∧ IsManifold 𝓘(ℝ, E) ∞ Y ∧
      IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂ ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧
      ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y := by
  have : LocallyCompactSpace X₁ := ChartedSpace.locallyCompactSpace E X₁
  have : LocallyCompactSpace X₂ := ChartedSpace.locallyCompactSpace E X₂
  obtain ⟨Y, _, s₁, s₂, hT, hC, o₁, o₂, hc, hs⟩ := c₁.exists_gluing_top c₂ h
  obtain ⟨_, hM, d₁, d₂⟩ := exists_chartedSpace_of_openCover (c₁.neck c₂ h) h₁ h₂ o₁ o₂ hc hs
  exact ⟨Y, inferInstance, inferInstance, s₁, s₂, hT, hC, hM, o₁, o₂, d₁, d₂, hc, hs⟩

section Punctured

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
  [TopologicalSpace Z] {e : E → Y}

omit [NormedSpace ℝ E] in
/-- **Extension by a constant**: for an open embedding `e : E → Y` into a Hausdorff space and a map
`g : E → Z` which has the value `c` outside of a compact set, the map which is `g ∘ e⁻¹` on `e(E)`
and `c` elsewhere is continuous. -/
theorem continuous_extend_const [T2Space Y] (he : IsOpenEmbedding e) {g : E → Z}
    (hg : Continuous g) {c : Z} {K : Set E} (hK : IsCompact K) (hgK : ∀ v ∉ K, g v = c) :
    Continuous (extend e g fun _ ↦ c) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ range e
  · obtain ⟨v, rfl⟩ := hx
    rw [← he.continuousAt_iff, extend_comp he.injective]
    exact hg.continuousAt
  · refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun h ↦ hx (image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ range e
    · obtain ⟨v, rfl⟩ := hy'
      rw [he.injective.extend_apply, hgK]
      exact fun h ↦ hy ⟨v, h, rfl⟩
    · rw [extend_apply' _ _ _ hy']

/-- The complement of the centre of a ball. -/
def punctured [T1Space Y] (e : E → Y) : Opens Y := ⟨{e 0}ᶜ, isOpen_compl_singleton⟩

/-- The distance from the centre of a ball, cut off at `1`. -/
def punctureDist (e : E → Y) : Y → ℝ := extend e (fun v ↦ min ‖v‖ 1) fun _ ↦ 1

theorem continuous_punctureDist [FiniteDimensional ℝ E] [T2Space Y] (he : IsOpenEmbedding e) :
    Continuous (punctureDist e) :=
  continuous_extend_const he (by fun_prop) (isCompact_closedBall (0 : E) 1) fun v hv ↦
    min_eq_right (by simpa using le_of_not_ge fun h ↦ hv (by simpa using h))

omit [NormedSpace ℝ E] in
theorem punctureDist_apply (he : IsOpenEmbedding e) (v : E) : punctureDist e (e v) = min ‖v‖ 1 :=
  he.injective.extend_apply _ _ _

omit [NormedSpace ℝ E] in
theorem exists_of_punctureDist_lt (he : IsOpenEmbedding e) {y : Y} (h : punctureDist e y < 1) :
    ∃ v, e v = y ∧ ‖v‖ < 1 ∧ punctureDist e y = ‖v‖ := by
  by_cases hy : y ∈ range e
  · obtain ⟨v, rfl⟩ := hy
    rw [punctureDist_apply he, min_lt_iff, or_iff_left (lt_irrefl _)] at h
    exact ⟨v, rfl, h, (punctureDist_apply he v).trans (min_eq_left h.le)⟩
  · rw [punctureDist, extend_apply' _ _ _ hy] at h
    exact absurd h (lt_irrefl _)

omit [NormedSpace ℝ E] in
theorem punctureDist_pos (he : IsOpenEmbedding e) {y : Y} (h : y ≠ e 0) :
    0 < punctureDist e y := by
  by_cases hy : y ∈ range e
  · obtain ⟨v, rfl⟩ := hy
    rw [punctureDist_apply he]
    exact lt_min (norm_pos_iff.2 fun h' ↦ h (by rw [h'])) one_pos
  · rw [punctureDist, extend_apply' _ _ _ hy]
    exact one_pos

/-- The map `v ↦ e(v)` to the punctured space, for `v ≠ 0`. -/
def punctureMap [T1Space Y] (he : IsOpenEmbedding e) (v : {v : E // v ≠ 0}) : punctured e :=
  ⟨e v, fun h ↦ v.2 (he.injective h)⟩

/-- The unit vector `v / ‖v‖`, and `y₀` for `v = 0`. -/
def radialDirection (y₀ : Metric.sphere (0 : E) 1) (v : E) : Metric.sphere (0 : E) 1 :=
  open Classical in if h : v = 0 then y₀ else ⟨‖v‖⁻¹ • v, by simp [norm_smul, h]⟩

theorem coe_radialDirection (y₀ : Metric.sphere (0 : E) 1) {v : E} (h : v ≠ 0) :
    (radialDirection y₀ v : E) = ‖v‖⁻¹ • v := by
  classical exact congrArg Subtype.val (dite_eq_right h)

theorem unitVector_smul (y₀ y : Metric.sphere (0 : E) 1) {t : ℝ} (h : 0 < t) :
    radialDirection y₀ (t • (y : E)) = y := by
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  refine Subtype.ext ((coe_radialDirection y₀
    (smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere y))).trans ?_)
  rw [norm_smul, hy, mul_one, Real.norm_of_nonneg h.le, inv_smul_smul₀ h.ne']

theorem norm_smul_unitVector (y₀ : Metric.sphere (0 : E) 1) {v : E} (h : v ≠ 0) :
    ‖v‖ • (radialDirection y₀ v : E) = v := by
  rw [coe_radialDirection y₀ h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

theorem continuousOn_unitVector (y₀ : Metric.sphere (0 : E) 1) :
    ContinuousOn (radialDirection y₀) {v | v ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun v : E ↦ ‖v‖⁻¹ • v) ?_ fun v hv ↦ coe_radialDirection y₀ hv
  exact (continuous_norm.continuousOn.inv₀ fun v hv ↦ norm_ne_zero_iff.2 hv).smul continuousOn_id

/-- **The collar of a punctured manifold**: `(t, y) ↦ e(t y)` for `0 < t < 1` and `‖y‖ = 1`. -/
def puncturedCollar [FiniteDimensional ℝ E] [T2Space Y] [CompactSpace Y] (he : IsOpenEmbedding e)
    (y₀ : Metric.sphere (0 : E) 1) : OpenCollar (punctured e) (Metric.sphere (0 : E) 1) where
  dist x := punctureDist e x
  proj x := radialDirection y₀ (invFun e x)
  size := 1
  param p := punctureMap he ⟨(open Classical in if 0 < p.1 then p.1 else 1) • (p.2 : E), by
    refine smul_ne_zero ?_ (ne_zero_of_mem_unit_sphere p.2)
    split_ifs with h
    exacts [h.ne', one_ne_zero]⟩
  continuous_dist := (continuous_punctureDist he).comp continuous_subtype_val
  dist_pos x := punctureDist_pos he x.2
  size_pos := one_pos
  continuousOn_proj := by
    refine (continuousOn_unitVector y₀).comp ?_ fun x hx ↦ ?_
    · have h1 : ContinuousOn (invFun e) (range e) := by
        rw [he.isOpen_range.continuousOn_iff]
        rintro _ ⟨v, rfl⟩
        rw [← he.continuousAt_iff, invFun_comp he.injective]
        exact continuousAt_id
      refine h1.comp continuous_subtype_val.continuousOn fun x hx ↦ ?_
      obtain ⟨v, hv, -⟩ := exists_of_punctureDist_lt he hx
      exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := exists_of_punctureDist_lt he hx
      change invFun e (x : Y) ≠ 0
      rw [← hv, leftInverse_invFun he.injective v]
      rintro rfl
      exact x.2 hv.symm
  continuousOn_param := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun p : ℝ × Metric.sphere (0 : E) 1 ↦ e (p.1 • (p.2 : E)))
      (he.continuous.comp (by fun_prop)).continuousOn fun p hp ↦ ?_
    change e ((if 0 < p.1 then p.1 else 1) • (p.2 : E)) = _
    rw [ite_eq_left hp.1]
  dist_param t y h h' := by
    change punctureDist e (e ((if 0 < t then t else 1) • (y : E))) = t
    rw [ite_eq_left h, punctureDist_apply he, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one,
      Real.norm_of_nonneg h.le, min_eq_left h'.le]
  proj_param t y h h' := by
    change radialDirection y₀ (invFun e (e ((if 0 < t then t else 1) • (y : E)))) = y
    rw [ite_eq_left h, leftInverse_invFun he.injective, unitVector_smul y₀ y h]
  param_dist x h := by
    obtain ⟨v, hv, h1, h2⟩ := exists_of_punctureDist_lt he h
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact x.2 hv.symm
    refine Subtype.ext ?_
    change e ((if 0 < punctureDist e x then punctureDist e x else 1) •
      (radialDirection y₀ (invFun e x) : E)) = x
    rw [ite_eq_left (punctureDist_pos he x.2), h2, ← hv, leftInverse_invFun he.injective,
      norm_smul_unitVector y₀ hv₀]
  isCompact δ hδ := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    have h1 : Subtype.val '' {x : punctured e | δ ≤ punctureDist e x} =
        {x | δ ≤ punctureDist e x} := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨⟨x, fun h ↦ ?_⟩, hx, rfl⟩⟩
      have h2 : δ ≤ punctureDist e (e 0) := (show x = e 0 from h) ▸ hx
      rw [punctureDist_apply he, norm_zero, min_eq_left zero_le_one] at h2
      exact hδ.not_ge h2
    exact (congrArg IsCompact h1).mpr
      (isClosed_le continuous_const (continuous_punctureDist he)).isCompact

theorem puncturedCollar_param [FiniteDimensional ℝ E] [T2Space Y] [CompactSpace Y]
    (he : IsOpenEmbedding e) (y₀ y : Metric.sphere (0 : E) 1) {t : ℝ} (h : 0 < t) :
    (puncturedCollar he y₀).param (t, y) = punctureMap he ⟨t • (y : E),
      smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere y)⟩ := by
  refine Subtype.ext ?_
  change e ((if 0 < t then t else 1) • (y : E)) = e (t • (y : E))
  rw [ite_eq_left h]

end Punctured

section Neck

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {e : E → Y}

/-- The homeomorphism of the unit sphere given by a linear isometry. -/
def sphereHomeomorph (L : E ≃ₗᵢ[ℝ] E) : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 :=
  L.toHomeomorph.subtype fun x ↦ by simp

/-- The map `v ↦ ((1 - ‖v‖) / ‖v‖) L(v)` of the punctured open unit ball to itself. -/
def punctureNeckMap (L : E ≃ₗᵢ[ℝ] E) (v : E) : E := ((1 - ‖v‖) * ‖v‖⁻¹) • L v

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_punctureNeckMap (L : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (punctureNeckMap L) v := by
  have h1 : ContDiffAt ℝ ∞ (fun v : E ↦ ‖v‖) v := contDiffAt_norm ℝ hv
  exact ((contDiffAt_const.sub h1).mul (h1.inv (norm_ne_zero_iff.2 hv))).smul
    L.toContinuousLinearEquiv.contDiff.contDiffAt

omit [FiniteDimensional ℝ E] in
theorem punctureNeckMap_ne_zero (L : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) (hv₁ : ‖v‖ < 1) :
    punctureNeckMap L v ≠ 0 :=
  smul_ne_zero (mul_ne_zero (sub_pos.2 hv₁).ne' (inv_ne_zero (norm_ne_zero_iff.2 hv)))
    (L.map_ne_zero_iff.2 hv)

/-- The identification of the collars in the coordinates of the ball. -/
theorem puncturedCollar_param_neck (he : IsOpenEmbedding e) (y₀ : Metric.sphere (0 : E) 1)
    (L : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) (hv₁ : ‖v‖ < 1) :
    (puncturedCollar he y₀).param (1 - (puncturedCollar he y₀).dist (punctureMap he ⟨v, hv⟩),
      sphereHomeomorph L ((puncturedCollar he y₀).proj (punctureMap he ⟨v, hv⟩))) =
      punctureMap he ⟨punctureNeckMap L v, punctureNeckMap_ne_zero L hv hv₁⟩ := by
  have h1 : (puncturedCollar he y₀).dist (punctureMap he ⟨v, hv⟩) = ‖v‖ :=
    (punctureDist_apply he v).trans (min_eq_left hv₁.le)
  have h2 : (puncturedCollar he y₀).proj (punctureMap he ⟨v, hv⟩) = radialDirection y₀ v :=
    congrArg (radialDirection y₀) (leftInverse_invFun he.injective v)
  rw [h1, h2, puncturedCollar_param he y₀ _ (sub_pos.2 hv₁)]
  refine congrArg (punctureMap he) (Subtype.ext ?_)
  change (1 - ‖v‖) • L (radialDirection y₀ v) = ((1 - ‖v‖) * ‖v‖⁻¹) • L v
  rw [coe_radialDirection y₀ hv, map_smul, smul_smul]

/-- The points of the collar. -/
theorem exists_punctureMap_eq (he : IsOpenEmbedding e) (y₀ : Metric.sphere (0 : E) 1)
    {x : punctured e} (hx : x ∈ (puncturedCollar he y₀).collarSet) :
    ∃ (v : E) (hv : v ≠ 0), ‖v‖ < 1 ∧ punctureMap he ⟨v, hv⟩ = x := by
  obtain ⟨v, hv, h1, -⟩ := exists_of_punctureDist_lt he hx
  refine ⟨v, ?_, h1, Subtype.ext hv⟩
  rintro rfl
  exact x.2 hv.symm

variable [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

omit [IsManifold 𝓘(ℝ, E) ∞ Y] in
/-- The identification of the collars is smooth. -/
theorem contMDiffOn_neck (he : IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e) (y₀ : Metric.sphere (0 : E) 1)
    (L : E ≃ₗᵢ[ℝ] E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x ↦ (puncturedCollar he y₀).param
      (1 - (puncturedCollar he y₀).dist x, sphereHomeomorph L ((puncturedCollar he y₀).proj x)))
      (puncturedCollar he y₀).collarSet := by
  intro x hx
  let c := puncturedCollar he y₀
  let N := c.neck (c.twist (sphereHomeomorph L)) rfl
  have hN : ContinuousWithinAt N c.collarSet x := N.continuousOn x hx
  refine contMDiffWithinAt_of_comp_isLocalDiffeomorphAt (e := (Subtype.val : punctured e → Y))
    (TauCeti.isLocalDiffeomorph_subtype_val _) hN ?_
  have h1 : ∀ x ∈ c.collarSet, (N x : Y) = e (punctureNeckMap L (invFun e (x : Y))) := by
    intro x hx
    obtain ⟨v, hv, hv₁, rfl⟩ := exists_punctureMap_eq he y₀ hx
    refine (congrArg Subtype.val (puncturedCollar_param_neck he y₀ L hv hv₁)).trans ?_
    exact congrArg (fun v ↦ e (punctureNeckMap L v)) (leftInverse_invFun he.injective v).symm
  refine ContMDiffWithinAt.congr
    (f := fun x : punctured e ↦ e (punctureNeckMap L (invFun e (x : Y)))) ?_ h1 (h1 x hx)
  obtain ⟨v, hv, hv₁, rfl⟩ := exists_punctureMap_eq he y₀ hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h2 : invFun e (e v) = v := leftInverse_invFun he.injective v
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (punctureNeckMap L) (invFun e (e v)) :=
    (h2.symm ▸ contDiffAt_punctureNeckMap L hv).contMDiffAt
  have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : Y ↦ e (punctureNeckMap L (invFun e y))) (e v) :=
    (hd _).contMDiffAt.comp (e v) (h3.comp (e v) (isLocalDiffeomorphAt_invFun he hd v).contMDiffAt)
  exact ContMDiffAt.comp (g := fun y : Y ↦ e (punctureNeckMap L (invFun e y)))
    (f := (Subtype.val : punctured e → Y)) (punctureMap he ⟨v, hv⟩) h4
    (TauCeti.isLocalDiffeomorph_subtype_val _).contMDiffAt

end Neck

end TopComb
