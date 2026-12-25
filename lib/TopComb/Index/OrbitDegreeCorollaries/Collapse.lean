module

public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.Index.OrbitDegree.Concordance
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The equivariant collapse of a manifold at a fixed point

Let a group `G` act on a compact Hausdorff space `N`, and let `T` be an orthogonal representation of
`G` with an equivariant open embedding `e : T → N`. The map to the unit sphere of `ℝ ⊕ T` which is
the inverse of the stereographic projection on the image of `e` and constant outside this image is
equivariant. If the fixed set `N^H` of a subgroup is a closed connected oriented manifold of
positive dimension, its restriction to a map from `N^H` to the unit sphere of `(ℝ ⊕ T)^H` has degree
`1` or `-1`. The collapse reduces statements on equivariant maps to a manifold with a fixed point to
the case of maps to the unit sphere of a representation, as in Section 3.6 of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (p. 72).

* `TopComb.OrbitDegree.LinearTube.collapseRep`: the representation `ℝ ⊕ T`;
* `TopComb.OrbitDegree.LinearTube.collapse`: the collapse, `LinearTube.isEquiv_collapse`;
* `TopComb.OrbitDegree.LinearTube.degree_collapse`: its degrees on the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-! ### The inverse stereographic projection -/

section Stereographic

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The inverse of the stereographic projection, from `T` to the unit sphere of `ℝ ⊕ T`. The origin
is mapped to `(1, 0)`. -/
def invStereo : C(T, sphere (0 : WithLp 2 (ℝ × T)) 1) where
  toFun t := ⟨WithLp.toLp 2 ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2), (2 / (1 + ‖t‖ ^ 2)) • t), by
    have h : 0 < 1 + ‖t‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖(1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)‖ ^ 2 + ‖(2 / (1 + ‖t‖ ^ 2)) • t‖ ^ 2 = 1 ^ 2
    rw [norm_smul, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 ℝ T).comp ?_) _
    have h (t : T) : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
    fun_prop (disch := exact h _)

theorem invStereo_fst (t : T) :
    (invStereo t : WithLp 2 (ℝ × T)).fst = (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) := rfl

theorem invStereo_snd (t : T) :
    (invStereo t : WithLp 2 (ℝ × T)).snd = (2 / (1 + ‖t‖ ^ 2)) • t := rfl

/-- The centre of the stereographic projection. -/
def stereoPole (T : Type*) [NormedAddCommGroup T] :
    sphere (0 : WithLp 2 (ℝ × T)) 1 :=
  ⟨WithLp.toLp 2 (-1, 0), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp⟩

theorem one_add_invStereo_fst (t : T) :
    1 + (invStereo t : WithLp 2 (ℝ × T)).fst = 2 / (1 + ‖t‖ ^ 2) := by
  have h : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
  rw [invStereo_fst]
  field_simp
  ring

/-- The stereographic projection is a left inverse. -/
theorem stereo_invStereo (t : T) :
    (1 + (invStereo t : WithLp 2 (ℝ × T)).fst)⁻¹ • (invStereo t : WithLp 2 (ℝ × T)).snd = t := by
  have h : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
  rw [one_add_invStereo_fst, invStereo_snd, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem invStereo_ne_stereoPole (t : T) : invStereo t ≠ stereoPole T := fun h => by
  have h₁ := one_add_invStereo_fst t
  rw [h] at h₁
  have h₂ : 0 < 2 / (1 + ‖t‖ ^ 2) := by positivity
  rw [← h₁] at h₂
  change 0 < 1 + (-1 : ℝ) at h₂
  norm_num at h₂

/-- The stereographic projection is a right inverse outside the centre. -/
theorem invStereo_stereo {p : WithLp 2 (ℝ × T)} (hp : ‖p‖ = 1) (h : 1 + p.fst ≠ 0) :
    (invStereo ((1 + p.fst)⁻¹ • p.snd) : WithLp 2 (ℝ × T)) = p := by
  have h₁ : p.fst ^ 2 + ‖p.snd‖ ^ 2 = 1 := by
    have := WithLp.prod_norm_sq_eq_of_L2 p
    rw [hp, Real.norm_eq_abs, sq_abs, one_pow] at this
    exact this.symm
  have h₂ : ‖(1 + p.fst)⁻¹ • p.snd‖ ^ 2 = (1 - p.fst) / (1 + p.fst) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, eq_sub_of_add_eq' h₁]
    field_simp
    ring
  have h₃ : 1 + ‖(1 + p.fst)⁻¹ • p.snd‖ ^ 2 = 2 / (1 + p.fst) := by
    rw [h₂]
    field_simp
    ring
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (1 - _) / (1 + _) = p.fst
    rw [h₃, h₂]
    field_simp
    ring
  · change (2 / (1 + _)) • _ = p.snd
    rw [h₃, smul_smul]
    convert one_smul ℝ p.snd
    field_simp

/-- At infinity the inverse of the stereographic projection tends to the centre. -/
theorem tendsto_invStereo [FiniteDimensional ℝ T] :
    Tendsto (invStereo : T → _) (cocompact T) (𝓝 (stereoPole T)) := by
  have hd (t : T) : dist (invStereo t) (stereoPole T) = 2 / √(1 + ‖t‖ ^ 2) := by
    have h : 0 < 1 + ‖t‖ ^ 2 := by positivity
    rw [Subtype.dist_eq, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2, div_pow, Real.sq_sqrt h.le]
    change ‖(1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) - -1‖ ^ 2 + ‖(2 / (1 + ‖t‖ ^ 2)) • t - 0‖ ^ 2 = _
    rw [sub_zero, norm_smul, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [hd]
  refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_left _ _ ?_))
  exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := T))

end Stereographic

/-! ### The representation `ℝ ⊕ T` -/

section Suspension

variable {Γ T : Type*} [Group Γ] [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The orthogonal sum of the trivial representation `ℝ` and of an orthogonal representation. -/
def suspensionRep (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) :
    Γ →* (WithLp 2 (ℝ × T) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × T)) where
  toFun g :=
    { toFun := fun p => WithLp.toLp 2 (p.fst, θ g p.snd)
      invFun := fun p => WithLp.toLp 2 (p.fst, θ g⁻¹ p.snd)
      map_add' := fun p q => WithLp.ofLp_injective 2 (Prod.ext rfl (map_add (θ g) _ _))
      map_smul' := fun c p => WithLp.ofLp_injective 2 (Prod.ext rfl (map_smul (θ g) _ _))
      left_inv := fun p => WithLp.ofLp_injective 2 (Prod.ext rfl (rep_inv_apply_self g _))
      right_inv := fun p => WithLp.ofLp_injective 2 (Prod.ext rfl (rep_apply_inv_self g _))
      norm_map' := fun p => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖p.fst‖ ^ 2 + ‖θ g p.snd‖ ^ 2 = _
        rw [LinearIsometryEquiv.norm_map] }
  map_one' := LinearIsometryEquiv.ext fun p => WithLp.ofLp_injective 2 (Prod.ext rfl (by
    change θ 1 p.snd = p.snd
    rw [map_one]
    rfl))
  map_mul' g h := LinearIsometryEquiv.ext fun p => WithLp.ofLp_injective 2 (Prod.ext rfl
    (rep_mul_apply g h _))

theorem suspensionRep_apply (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (g : Γ) (p : WithLp 2 (ℝ × T)) :
    suspensionRep θ g p = WithLp.toLp 2 (p.fst, θ g p.snd) := rfl

theorem mem_fixedVec_suspensionRep {θ : Γ →* (T ≃ₗᵢ[ℝ] T)} {H : Subgroup Γ}
    {p : WithLp 2 (ℝ × T)} : p ∈ fixedVec (suspensionRep θ) H ↔ p.snd ∈ fixedVec θ H :=
  forall₂_congr fun _ _ => ⟨fun h => congrArg WithLp.snd h, fun h =>
    WithLp.ofLp_injective 2 (Prod.ext rfl h)⟩

/-- The fixed vectors of `ℝ ⊕ T` are the sum of `ℝ` and of the fixed vectors of `T`. -/
def fixedVecSuspensionEquiv (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (H : Subgroup Γ) :
    fixedVec (suspensionRep θ) H ≃ₗ[ℝ] ℝ × fixedVec θ H where
  toFun p := ((p : WithLp 2 (ℝ × T)).fst, ⟨(p : WithLp 2 (ℝ × T)).snd,
    mem_fixedVec_suspensionRep.mp p.2⟩)
  invFun p := ⟨WithLp.toLp 2 (p.1, (p.2 : T)), mem_fixedVec_suspensionRep.mpr p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_fixedVec_suspensionRep [FiniteDimensional ℝ T] (θ : Γ →* (T ≃ₗᵢ[ℝ] T))
    (H : Subgroup Γ) : finrank ℝ (fixedVec (suspensionRep θ) H) = finrank ℝ (fixedVec θ H) + 1 := by
  rw [(fixedVecSuspensionEquiv θ H).finrank_eq, Module.finrank_prod, finrank_self, add_comm]

theorem invStereo_rep (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (g : Γ) (t : T) :
    (invStereo (θ g t) : WithLp 2 (ℝ × T)) = suspensionRep θ g (invStereo t) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (1 - ‖θ g t‖ ^ 2) / (1 + ‖θ g t‖ ^ 2) = _
    rw [LinearIsometryEquiv.norm_map]
    rfl
  · change (2 / (1 + ‖θ g t‖ ^ 2)) • θ g t = θ g ((2 / (1 + ‖t‖ ^ 2)) • t)
    rw [LinearIsometryEquiv.norm_map, map_smul]

/-- The inverse of the stereographic projection on the fixed vectors is an open embedding. -/
def fixedInvStereo (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (H : Subgroup Γ) :
    OpenPartialHomeomorph (fixedVec θ H) (sphere (0 : fixedVec (suspensionRep θ) H) 1) where
  toFun t := ⟨⟨invStereo (t : T), mem_fixedVec_suspensionRep.mpr
    ((fixedVec θ H).smul_mem _ t.2)⟩, mem_sphere_zero_iff_norm.mpr
      (mem_sphere_zero_iff_norm.mp (invStereo (t : T)).2)⟩
  invFun p := ⟨(1 + ((p : fixedVec (suspensionRep θ) H) : WithLp 2 (ℝ × T)).fst)⁻¹ •
    ((p : fixedVec (suspensionRep θ) H) : WithLp 2 (ℝ × T)).snd,
      (fixedVec θ H).smul_mem _ (mem_fixedVec_suspensionRep.mp p.1.2)⟩
  source := univ
  target := {p | 1 + ((p : fixedVec (suspensionRep θ) H) : WithLp 2 (ℝ × T)).fst ≠ 0}
  map_source' t _ := by
    change 1 + (invStereo (t : T) : WithLp 2 (ℝ × T)).fst ≠ 0
    rw [one_add_invStereo_fst]
    positivity
  map_target' _ _ := mem_univ _
  left_inv' t _ := Subtype.ext (stereo_invStereo (t : T))
  right_inv' p hp := Subtype.ext (Subtype.ext
    (invStereo_stereo (mem_sphere_zero_iff_norm.mp p.2) hp))
  open_source := isOpen_univ
  open_target := isOpen_ne_fun (by
    have := (WithLp.prod_continuous_ofLp 2 ℝ T)
    exact continuous_const.add (continuous_fst.comp
      (this.comp (continuous_subtype_val.comp continuous_subtype_val)))) continuous_const
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    have h := (WithLp.prod_continuous_ofLp 2 ℝ T)
    have h₁ : Continuous fun p : sphere (0 : fixedVec (suspensionRep θ) H) 1 =>
        ((p : fixedVec (suspensionRep θ) H) : WithLp 2 (ℝ × T)).fst :=
      continuous_fst.comp (h.comp (continuous_subtype_val.comp continuous_subtype_val))
    have h₂ : Continuous fun p : sphere (0 : fixedVec (suspensionRep θ) H) 1 =>
        ((p : fixedVec (suspensionRep θ) H) : WithLp 2 (ℝ × T)).snd :=
      continuous_snd.comp (h.comp (continuous_subtype_val.comp continuous_subtype_val))
    exact continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk
      (((continuous_const.add (h₁.comp continuous_subtype_val)).inv₀ fun p => p.2).smul
        (h₂.comp continuous_subtype_val)) _)

theorem isOpenEmbedding_fixedInvStereo (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (H : Subgroup Γ) :
    IsOpenEmbedding (fixedInvStereo θ H) :=
  (fixedInvStereo θ H).isOpenEmbedding rfl

end Suspension

/-! ### The collapse -/

section Collapse

variable {G : Type*} [Group G] {N T : Type} [TopologicalSpace N] [T2Space N] [MulAction G N]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N}

/-- The representation of `G` near a fixed point. -/
def LinearTube.fullRep (τ : LinearTube N T (⊤ : Subgroup G) y) : G →* (T ≃ₗᵢ[ℝ] T) :=
  τ.rep.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom

/-- The representation `ℝ ⊕ T` for a linear chart at a fixed point. -/
def LinearTube.collapseRep (τ : LinearTube N T (⊤ : Subgroup G) y) :
    G →* (WithLp 2 (ℝ × T) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × T)) :=
  suspensionRep τ.fullRep

omit [T2Space N] [FiniteDimensional ℝ T] in
theorem LinearTube.apply_fullRep (τ : LinearTube N T (⊤ : Subgroup G) y) (g : G) (t : T) :
    τ.e (τ.fullRep g t) = g • τ.e t := τ.apply_smul ⟨g, Subgroup.mem_top g⟩ t

omit [T2Space N] [FiniteDimensional ℝ T] in
/-- The vectors which are fixed by `H` in the representation of the chart for `G` are those of the
chart for `H`. -/
theorem LinearTube.fixedVec_fullRep (τ : LinearTube N T (⊤ : Subgroup G) y) (H : Subgroup G) :
    fixedVec τ.fullRep H = (τ.restrict (le_top : H ≤ ⊤)).fix :=
  Submodule.ext fun _ => ⟨fun h k _ => h k k.2, fun h k hk => h ⟨k, hk⟩ (Subgroup.mem_top _)⟩

open Classical in
/-- **The equivariant collapse** at a fixed point: the inverse of the stereographic projection on
the image of the linear chart, and constant outside. -/
def LinearTube.collapse (τ : LinearTube N T (⊤ : Subgroup G) y) :
    C(N, sphere (0 : WithLp 2 (ℝ × T)) 1) where
  toFun x := if h : ∃ t, τ.e t = x then invStereo h.choose else stereoPole T
  continuous_toFun := by
    have hq (t : T) : (if h : ∃ u, τ.e u = τ.e t then invStereo h.choose else stereoPole T) =
        invStereo t := by
      have h : ∃ u, τ.e u = τ.e t := ⟨t, rfl⟩
      rw [dite_eq_left h, τ.isOpenEmbedding.injective h.choose_spec]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ range τ.e
    · obtain ⟨t, rfl⟩ := hx
      rw [← τ.isOpenEmbedding.continuousAt_iff]
      exact ((invStereo (T := T)).continuous.congr fun t => (hq t).symm).continuousAt
    · rw [ContinuousAt, dite_eq_right (c := ∃ t, τ.e t = x) hx]
      intro U hU
      obtain ⟨K, hK, hKU⟩ := mem_cocompact.mp (tendsto_invStereo (T := T) hU)
      refine mem_map.mpr (mem_of_superset ((hK.image τ.e.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨t, _, ht⟩ => hx ⟨t, ht⟩) fun z hz => ?_)
      by_cases hz' : z ∈ range τ.e
      · obtain ⟨t, rfl⟩ := hz'
        rw [mem_preimage, hq]
        exact hKU fun ht => hz ⟨t, ht, rfl⟩
      · rw [mem_preimage, dite_eq_right (c := ∃ t, τ.e t = z) hz']
        exact mem_of_mem_nhds hU

variable (τ : LinearTube N T (⊤ : Subgroup G) y)

theorem LinearTube.collapse_e (t : T) : τ.collapse (τ.e t) = invStereo t := by
  classical
  have h : ∃ u, τ.e u = τ.e t := ⟨t, rfl⟩
  change (if h : ∃ u, τ.e u = τ.e t then invStereo h.choose else stereoPole T) = _
  rw [dite_eq_left h, τ.isOpenEmbedding.injective h.choose_spec]

theorem LinearTube.collapse_of_notMem {x : N} (hx : x ∉ range τ.e) :
    τ.collapse x = stereoPole T := by
  classical
  exact dite_eq_right (c := ∃ t, τ.e t = x) hx

/-- The collapse is equivariant. -/
theorem LinearTube.isEquiv_collapse : IsEquiv τ.collapseRep τ.collapse := by
  intro g x
  by_cases hx : x ∈ range τ.e
  · obtain ⟨t, rfl⟩ := hx
    rw [← τ.apply_fullRep, τ.collapse_e, τ.collapse_e]
    exact invStereo_rep _ g t
  · have h : g • x ∉ range τ.e := by
      rintro ⟨t, ht⟩
      exact hx ⟨τ.fullRep g⁻¹ t, by rw [τ.apply_fullRep, ht, inv_smul_smul]⟩
    rw [τ.collapse_of_notMem hx, τ.collapse_of_notMem h]
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    exact (map_zero (τ.fullRep g)).symm

/-- **The degrees of the collapse.** Let the fixed set `N^H` be a closed connected oriented manifold
of positive dimension. The collapse at a fixed point of `G` has degree `1` or `-1` as a map from
`N^H` to the unit sphere of `(ℝ ⊕ T)^H`. -/
theorem LinearTube.degree_collapse [CompactSpace N] [ContinuousConstSMul G N] {H : Subgroup G}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F (fixedSubMulAction H N)] {m : ℕ} (hF : finrank ℝ F = m + 1)
    [Fact (finrank ℝ (fixedVec τ.collapseRep H) = m + 1 + 1)]
    (o : HomologicalOrientation (fixedSubMulAction H N) F (m + 1))
    (oS : HomologicalOrientation (sphere (0 : fixedVec τ.collapseRep H) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    o.degree oS hF (fixedMap H τ.collapse τ.isEquiv_collapse) = 1 ∨
      o.degree oS hF (fixedMap H τ.collapse τ.isEquiv_collapse) = -1 := by
  have : ConnectedSpace (sphere (0 : fixedVec τ.collapseRep H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := m)
  -- the chart of the fixed set
  let j (t : fixedVec τ.fullRep H) : fixedSubMulAction H N := ⟨τ.e t, fun h hh => by
    rw [← τ.apply_fullRep, t.2 h hh]⟩
  have hj : IsOpenEmbedding j :=
    (τ.restrict (le_top : H ≤ ⊤)).isOpenEmbedding_fix.comp
      (Homeomorph.setCongr (congrArg (fun S : Submodule ℝ T => (S : Set T))
        (τ.fixedVec_fullRep H))).isOpenEmbedding
  have hmem {x : fixedSubMulAction H N} (hx : (x : N) ∈ range τ.e) : x ∈ range j := by
    obtain ⟨t, ht⟩ := hx
    refine ⟨⟨t, fun h hh => τ.isOpenEmbedding.injective ?_⟩, Subtype.ext ht⟩
    rw [τ.apply_fullRep, ht]
    exact x.2 h hh
  let φ := fixedMap H τ.collapse τ.isEquiv_collapse
  have hφ (t : fixedVec τ.fullRep H) : φ (j t) = fixedInvStereo τ.fullRep H t :=
    Subtype.ext (Subtype.ext (by
      change (τ.collapse (τ.e t) : WithLp 2 (ℝ × T)) = invStereo (t : T)
      rw [τ.collapse_e]))
  refine o.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oS hF finrank_euclideanSpace_fin
    φ.continuous.isProperMap (x := j 0) ?_ (s := range j) ?_ ⟨0, rfl⟩
  · refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr rfl)
    have hx' : (x : N) ∈ range τ.e := by
      by_contra h
      have h₁ : τ.collapse x = τ.collapse (τ.e 0) :=
        Subtype.ext (congrArg (fun z : sphere (0 : fixedVec τ.collapseRep H) 1 =>
          ((z : fixedVec τ.collapseRep H) : WithLp 2 (ℝ × T))) (show φ x = φ (j 0) from hx))
      rw [τ.collapse_of_notMem h, τ.collapse_e] at h₁
      exact invStereo_ne_stereoPole _ h₁.symm
    obtain ⟨t, rfl⟩ := hmem hx'
    have h₁ : φ (j t) = φ (j 0) := hx
    rw [hφ, hφ] at h₁
    exact congrArg j ((isOpenEmbedding_fixedInvStereo _ _).injective h₁)
  · rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    refine fun x hx => ⟨range j, hj.isOpen_range.mem_nhds hx, ?_⟩
    have h₁ : (range j).domRestrict φ =
        fixedInvStereo τ.fullRep H ∘ hj.isEmbedding.toHomeomorph.symm := by
      funext ⟨x, u, hu⟩
      subst hu
      change φ (j u) = fixedInvStereo τ.fullRep H (hj.isEmbedding.toHomeomorph.symm
        (hj.isEmbedding.toHomeomorph u))
      rw [hφ, Homeomorph.symm_apply_apply]
    rw [h₁]
    exact (isOpenEmbedding_fixedInvStereo _ _).comp
      hj.isEmbedding.toHomeomorph.symm.isOpenEmbedding

end Collapse

end TopComb.OrbitDegree
