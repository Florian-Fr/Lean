module

public import TopComb.TransformationGroups.SmoothActions.Orbits
public import TopComb.TransformationGroups.SmoothActions.SmoothTube
public import TopComb.TransformationGroups.Mostow
public import TopComb.CompactLie.Approximation
public import TopComb.CompactLie.Stabilizer
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Linear embeddings of the bundles `G ×_H V`

Let `H` be a closed subgroup of the compact Lie group `G` and let `V` be an orthogonal
representation of `H`. The smooth `G`-manifold `G ×_H V` has an equivariant smooth embedding in an
orthogonal representation of `G`: if `H` is the isotropy group of the point `v₀` of the
representation `V₀` and `V` is a direct summand of the restriction to `H` of the representation
`V'`, it is the map `[g, v] ↦ (g v₀, g v)` into `V₀ × V'` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 315).

* `contMDiff_contRepresentation_smul`: a continuous representation is a smooth action;
* `exists_intertwining_summand`: `V` is a summand of the restriction of a representation of `G`;
* `exists_linearTube`: the embedding, with a smooth left inverse on an open set. The left inverse
  is `(w, w') ↦ [r(w), w']`, where `r` is a smooth retraction of a neighbourhood of the orbit of
  `v₀` onto `G/H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

/-- **Continuous representations are smooth.** For a continuous representation `π` of a Lie group
on a finite-dimensional space `V` the action `(g, v) ↦ π(g) v` is smooth. -/
theorem contMDiff_contRepresentation_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : G × V ↦ π p.1 p.2 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let L : G →* (V →L[ℝ] V) :=
    { toFun := fun g ↦ π g
      map_one' := map_one π
      map_mul' := map_mul π }
  let U : G →* (V →L[ℝ] V)ˣ := L.toHomUnits
  have hU : Continuous U := by
    refine Units.continuous_iff.2 ⟨hπ, ?_⟩
    have : (fun g ↦ ((U g)⁻¹ : (V →L[ℝ] V)ˣ).val) = fun g : G ↦ L g⁻¹ := by
      funext g
      rw [← map_inv]
      rfl
    exact this ▸ (hπ.comp continuous_inv : Continuous fun g : G ↦ π g⁻¹)
  have hs : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ L :=
    Units.contMDiff_val.comp (Lie.contMDiff_of_continuous_monoidHom (I' := 𝓘(ℝ, V →L[ℝ] V)) U hU)
  exact (hs.comp contMDiff_fst).clm_apply contMDiff_snd

/-- **Extension of representations** (Theorem 0.4.2 of Bredon, *Introduction to Compact
Transformation Groups*, p. 18). An orthogonal representation `V` of the closed subgroup `H` is a
direct summand of the restriction of a representation `V'` of the compact group `G`: there are
`H`-equivariant linear maps `e : V → V'` and `P : V' → V` with `P ∘ e = 1`. -/
theorem exists_intertwining_summand {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {n : ℕ} (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) :
    ∃ (V' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V')
      (π : ContRepresentation ℝ G V') (e : EuclideanSpace ℝ (Fin n) →L[ℝ] V')
      (P : V' →L[ℝ] EuclideanSpace ℝ (Fin n)), Continuous π ∧
        (∀ (h : H) v, e (orthogonalOp ρ h v) = π h (e v)) ∧
        (∀ (h : H) w, P (π h w) = orthogonalOp ρ h (P w)) ∧ ∀ v, P (e v) = v := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let c : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let σ : ContRepresentation ℝ H (Fin n → ℝ) := .ofMonoidHom
    { toFun := fun h ↦ (c : _ →L[ℝ] _).comp ((orthogonalOp ρ h).comp (c.symm : _ →L[ℝ] _))
      map_one' := ContinuousLinearMap.ext fun v ↦ by simp [orthogonalOp_one]
      map_mul' := fun h k ↦ ContinuousLinearMap.ext fun v ↦ by simp [orthogonalOp_mul] }
  have hσa (h : H) (v : Fin n → ℝ) : σ h v = c (orthogonalOp ρ h (c.symm v)) := rfl
  have hσ : Continuous σ :=
    continuous_const.clm_comp ((continuous_orthogonalOp ρ hρ).clm_comp continuous_const)
  obtain ⟨V', _, _, _, π, hπ, L, hL, hsurj⟩ := exists_intertwining_surjective H σ hH hσ
  let τ : ContRepresentation ℝ H V' := π.restrict H.subtype
  have hτ : Continuous τ := hπ.comp continuous_subtype_val
  have hτa (h : H) (v : V') : τ h v = π h v := rfl
  obtain ⟨s₀, hs₀⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨s, hs, hsapp⟩ := exists_intertwining_average σ hσ τ hτ
    (LinearMap.toContinuousLinearMap s₀)
  have hLs : ∀ u, L (s u) = u := fun u ↦ by
    have hint : MeasureTheory.Integrable
        (fun k : H ↦ τ k⁻¹ (LinearMap.toContinuousLinearMap s₀ (σ k u))) (TauCeti.haarProb H) :=
      integrable_haarProb (((hτ.comp continuous_inv).clm_apply
        ((LinearMap.toContinuousLinearMap s₀).continuous.comp
          (hσ.clm_apply continuous_const))))
    rw [hsapp]
    refine ((LinearMap.toContinuousLinearMap L).integral_comp_comm hint).symm.trans ?_
    have : ∀ k : H, LinearMap.toContinuousLinearMap L
        (τ k⁻¹ (LinearMap.toContinuousLinearMap s₀ (σ k u))) = u := fun k ↦ by
      have h1 : L (s₀ (σ k u)) = σ k u := LinearMap.congr_fun hs₀ _
      change L (π (k⁻¹ : H) (s₀ (σ k u))) = u
      rw [hL, h1, ContRepresentation.apply_apply, inv_mul_cancel, map_one]
      rfl
    simp only [this]
    simp
  refine ⟨V', inferInstance, inferInstance, inferInstance, π, s.comp (c : _ →L[ℝ] _),
    (c.symm : _ →L[ℝ] _).comp (LinearMap.toContinuousLinearMap L), hπ, fun h v ↦ ?_,
    fun h w ↦ ?_, fun v ↦ ?_⟩
  · have := hs h (c v)
    rw [hσa, c.symm_apply_apply, hτa] at this
    exact this
  · change c.symm (L (π h w)) = orthogonalOp ρ h (c.symm (L w))
    rw [hL, hσa, c.symm_apply_apply]
  · change c.symm (L (s (c v))) = v
    rw [hLs, c.symm_apply_apply]

variable [T2Space G] [I.Boundaryless] [CompactSpace G] {H : Subgroup G}

omit [T2Space G] in
/-- **Homogeneous spaces in representations.** For a closed subgroup `H` of the compact Lie group
`G` there are an orthogonal representation of `G`, a point `v₀` with isotropy group `H`, and a
smooth retraction `g v₀ ↦ g H` of a neighbourhood of the orbit of `v₀` onto `G ⧸ H`. -/
theorem exists_orbit_retraction (hH : IsClosed (H : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v₀ : EuclideanSpace ℝ (Fin m))
      (O : Set (EuclideanSpace ℝ (Fin m))) (r : EuclideanSpace ℝ (Fin m) → G ⧸ H),
      Continuous ρ ∧ (∀ g : G, orthogonalOp ρ g v₀ = v₀ ↔ g ∈ H) ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ r O ∧
          ∀ g : G, orthogonalOp ρ g v₀ ∈ O ∧ r (orthogonalOp ρ g v₀) = g := by
  obtain ⟨m, ρ, v₀, hρ, hv₀⟩ := exists_orthogonalHom_stabilizer_eq_of_lieGroup I H hH
  let _ := orthogonalMulAction ρ
  have : ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G (EuclideanSpace ℝ (Fin m)) :=
    ⟨contMDiff_contRepresentation_smul I (orthogonalContRep ρ) (continuous_orthogonalContRep hρ)⟩
  have hst : H = stabilizer G v₀ := by
    ext g
    exact (Set.ext_iff.1 hv₀ g).symm
  subst hst
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have hemb := isSmoothEmbedding_ofQuotientStabilizer I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (G := G) v₀
  obtain ⟨W, hW, hWr, -, r, hr, hrx⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding _ hemb).exists_contMDiffOn_retraction isOpen_univ
      (subset_univ _)
  exact ⟨m, ρ, v₀, W, r, hρ, fun g ↦ Iff.rfl, hW, hr, fun g ↦
    ⟨hWr ⟨(g : G ⧸ stabilizer G v₀), SmoothEmbedding.ofIsSmoothEmbedding_apply _ hemb _⟩,
      (congrArg r (SmoothEmbedding.ofIsSmoothEmbedding_apply _ hemb _).symm).trans
        (hrx (g : G ⧸ stabilizer G v₀))⟩⟩

section Transport

variable {n : ℕ} (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ)
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (π : ContRepresentation ℝ G V')
  (P : V' →L[ℝ] EuclideanSpace ℝ (Fin n))
  (hP : ∀ (h : H) w, P (π h w) = orthogonalOp ρ h (P w))

omit [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  [I.Boundaryless] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HG] in
include hP in
/-- The map `(g H, w) ↦ [g, P (g⁻¹ w)]` from `G ⧸ H × V'` to `G ×_H V`, for an `H`-equivariant
linear map `P : V' → V`. -/
def cosetTransport (p : (G ⧸ H) × V') :
    letI := orthogonalDistribMulAction ρ
    TwistedProduct H (EuclideanSpace ℝ (Fin n)) :=
  letI := orthogonalDistribMulAction ρ
  Quotient.liftOn' p.1 (fun g ↦ mk g (P (π g⁻¹ p.2))) fun g g' hgg' ↦ by
    rw [QuotientGroup.leftRel_apply] at hgg'
    obtain ⟨h, rfl⟩ : ∃ h : H, g' = g * h := ⟨⟨_, hgg'⟩, by simp⟩
    have h1 : π (g * (h : G))⁻¹ p.2 = π (h⁻¹ : H) (π g⁻¹ p.2) := by
      rw [ContRepresentation.apply_apply, mul_inv_rev, Subgroup.coe_inv]
    have h2 : h • P (π (h⁻¹ : H) (π g⁻¹ p.2)) = P (π g⁻¹ p.2) := by
      rw [hP]
      change orthogonalOp ρ h (orthogonalOp ρ h⁻¹ _) = _
      rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]
      rfl
    change mk g _ = mk (g * h) _
    rw [mk_mul_smul, h1, h2]

/-- The map `(g H, w) ↦ [g, P (g⁻¹ w)]` is smooth. -/
theorem contMDiff_cosetTransport [FiniteDimensional ℝ V'] (hH : IsClosed (H : Set G))
    (hρ : Continuous ρ) (hπ : Continuous π) :
    letI := orthogonalDistribMulAction ρ
    letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hH ρ hρ)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ContMDiff (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V'))
      𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n))) ∞ (cosetTransport ρ π P hP) := by
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hH ρ hρ
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have hsub := (Subgroup.isSubmersion_quotientMk (I := I) hH).prodMap
    (IsSubmersion.id (I := 𝓘(ℝ, V')) (n := ∞) (M := V'))
  refine (hsub.contMDiff_comp_iff (QuotientGroup.mk_surjective.prodMap surjective_id)
    le_rfl).1 ?_
  have hinv : ContMDiff (I.prod 𝓘(ℝ, V')) (I.prod 𝓘(ℝ, V')) ∞
      fun p : G × V' ↦ (p.1⁻¹, p.2) :=
    ((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiff_mk' I hS).comp (contMDiff_fst.prodMk
    ((P.contDiff.contMDiff.comp (contMDiff_contRepresentation_smul I π hπ)).comp hinv))

end Transport

/-- **Linear tubes** (Bredon, *Introduction to Compact Transformation Groups*, p. 315). Let `H` be
a closed subgroup of the compact Lie group `G` and let `V = ℝⁿ` be an orthogonal representation of
`H`. There are an orthogonal representation `η` of `G` on some `ℝᵐ` and an equivariant smooth map
`Φ : G ×_H V → ℝᵐ` that has a smooth left inverse `L` on an open set `O` containing its image. -/
theorem exists_linearTube (hH : IsClosed (H : Set G)) {n : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalDistribMulAction ρ
    letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hH ρ hρ)
    ∃ (m : ℕ) (η : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (Φ : TwistedProduct H (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
      (O : Set (EuclideanSpace ℝ (Fin m)))
      (L : EuclideanSpace ℝ (Fin m) → TwistedProduct H (EuclideanSpace ℝ (Fin n))),
      Continuous η ∧ IsOpen O ∧
      ContMDiff 𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ ∧
      (∀ (g : G) z, Φ (g • z) = orthogonalOp η g (Φ z)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n))) ∞ L O ∧
      ∀ z, Φ z ∈ O ∧ L (Φ z) = z := by
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hH ρ hρ
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have hsmul (h : H) (v : EuclideanSpace ℝ (Fin n)) : h • v = orthogonalOp ρ h v := rfl
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨V', _, _, _, π, e, P, hπ, he, hP, hPe⟩ := exists_intertwining_summand hH ρ hρ
  obtain ⟨m₀, ρ₀, v₀, O₀, r, hρ₀, hv₀, hO₀, hr, hrv⟩ := exists_orbit_retraction I hH
  let π₀ := orthogonalContRep ρ₀
  have hπ₀ : Continuous π₀ := continuous_orthogonalContRep hρ₀
  have hsm₀ := contMDiff_contRepresentation_smul I π₀ hπ₀
  have hsm := contMDiff_contRepresentation_smul I π hπ
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let Q := cosetTransport ρ π P hP
  have hQ := contMDiff_cosetTransport I ρ π P hP hH hρ hπ
  have hQmk (g : G) (w : V') : Q ((g : G ⧸ H), w) = mk g (P (π g⁻¹ w)) := rfl
  -- The two components of the embedding.
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : TwistedProduct H (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m₀), ∀ g v, φ₁ (mk g v) = π₀ g v₀ := by
    refine ⟨lift (fun g _ ↦ π₀ g v₀) fun g h _ ↦ ?_, fun g v ↦ lift_mk _ _ g v⟩
    have h1 : π₀ (h : G) v₀ = v₀ := (hv₀ h).2 h.2
    rw [← ContRepresentation.apply_apply, h1]
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂ : TwistedProduct H (EuclideanSpace ℝ (Fin n)) → V',
      ∀ g v, φ₂ (mk g v) = π g (e v) := by
    refine ⟨lift (fun g v ↦ π g (e v)) fun g h v ↦ ?_, fun g v ↦ lift_mk _ _ g v⟩
    rw [← ContRepresentation.apply_apply, hsmul, he]
  have hs₁ : ContMDiff 𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m₀)) ∞ φ₁ := by
    refine (contMDiff_iff_comp_mk' I hS).2 ?_
    exact (hsm₀.comp (contMDiff_fst.prodMk (contMDiff_const (c := v₀)))).congr
      fun p ↦ hφ₁ p.1 p.2
  have hs₂ : ContMDiff 𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, V') ∞ φ₂ := by
    refine (contMDiff_iff_comp_mk' I hS).2 ?_
    exact (hsm.comp (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))).congr
      fun p ↦ hφ₂ p.1 p.2
  obtain ⟨m, η, c, hη, hc⟩ := exists_orthogonalOp_of_contRepresentation (prodContRep π₀ π)
    (continuous_prodContRep hπ₀ hπ)
  have hpr₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m₀)) ∞
      fun w ↦ (c.symm w).1 := (contDiff_fst.comp c.symm.contDiff).contMDiff
  have hpr₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, V') ∞
      fun w ↦ (c.symm w).2 := (contDiff_snd.comp c.symm.contDiff).contMDiff
  refine ⟨m, η, fun z ↦ c (φ₁ z, φ₂ z), (fun w ↦ (c.symm w).1) ⁻¹' O₀,
    fun w ↦ Q (r (c.symm w).1, (c.symm w).2), hη, hO₀.preimage hpr₁.continuous,
    c.contDiff.contMDiff.comp (hs₁.prodMk_space hs₂), fun g ↦ ind fun g' v ↦ ?_,
    hQ.comp_contMDiffOn ((hr.comp hpr₁.contMDiffOn fun w hw ↦ hw).prodMk hpr₂.contMDiffOn),
    ind fun g v ↦ ?_⟩
  · have h1 : φ₁ (mk (g * g') v) = π₀ g (φ₁ (mk g' v)) := by
      rw [hφ₁, hφ₁, ContRepresentation.apply_apply]
    have h2 : φ₂ (mk (g * g') v) = π g (φ₂ (mk g' v)) := by
      rw [hφ₂, hφ₂, ContRepresentation.apply_apply]
    change c (φ₁ (g • mk g' v), φ₂ (g • mk g' v)) =
      orthogonalOp η g (c (φ₁ (mk g' v), φ₂ (mk g' v)))
    rw [← hc, smul_mk, prodContRep_apply]
    exact congrArg c (Prod.ext h1 h2)
  · have h1 : c.symm (c (φ₁ (mk g v), φ₂ (mk g v))) = (φ₁ (mk g v), φ₂ (mk g v)) :=
      c.symm_apply_apply _
    constructor
    · change (c.symm (c (φ₁ (mk g v), φ₂ (mk g v)))).1 ∈ O₀
      rw [h1, hφ₁]
      exact (hrv g).1
    · change Q (r (c.symm (c (φ₁ (mk g v), φ₂ (mk g v)))).1,
        (c.symm (c (φ₁ (mk g v), φ₂ (mk g v)))).2) = mk g v
      have h2 : r (φ₁ (mk g v)) = g := (congrArg r (hφ₁ g v)).trans (hrv g).2
      have h3 : π g⁻¹ (φ₂ (mk g v)) = e v := by
        rw [hφ₂, ContRepresentation.apply_apply, inv_mul_cancel, map_one]
        rfl
      rw [h1]
      change Q (r (φ₁ (mk g v)), φ₂ (mk g v)) = mk g v
      rw [h2, hQmk, h3, hPe]

end TopComb
