module

public import TopComb.GCW.LefschetzCompact.UnitSpheres
public import TopComb.EquivariantHomotopy.DegreeCongruences.PoleProjection
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.EquivariantRetracts.StrataExtension.LocallySmoothPairs

/-!
# Representation spheres as compact `G`-ENRs with locally smooth action

Let `G` be a compact Lie group and `V` a finite-dimensional real representation.

* `TopComb.isGENR_representation`, `TopComb.isLocallySmooth_representation`: `V` is a `G`-ENR with a
  locally smooth action.
* `TopComb.isLocallySmooth_unitSphere`: the action on the unit sphere `S(V)` of an orthogonal
  representation is locally smooth, and `TopComb.hasCoveringDimLE_fixedPoints_unitSphere`:
  `dim S(V)^K ≤ dim V^K - 1`. The unit sphere is a `G`-ENR by `TopComb.isGENR_unitSphere`.
* `TopComb.isGENR_onePoint`, `TopComb.isLocallySmooth_onePoint`,
  `TopComb.hasCoveringDimLE_fixedPoints_onePoint`: the one-point compactification `S^V` is a `G`-ENR
  with locally smooth action, and `dim (S^V)^K ≤ dim V^K`. For this `S^V` is identified with the
  unit sphere of `V ⊕ ℝ` by the stereographic projection.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction Module Metric
open scoped OnePoint

universe u v

namespace TopComb

section Representation

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Orthogonalization** for representations in the form `ρ : Representation ℝ G V` with
`(g, v) ↦ ρ(g) v` continuous. -/
theorem exists_orthogonalOp_of_representation [IsTopologicalGroup G] (ρ : Representation ℝ G V)
    (hc : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    ∃ (m : ℕ) (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      Continuous σ ∧ ∀ g v, e (ρ g v) = orthogonalOp σ g (e v) := by
  let π : ContRepresentation ℝ G V := ⟨
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap (ρ g)
      map_one' := by
        ext v
        change ρ 1 v = v
        rw [map_one, one_apply_eq_self]
      map_mul' := fun g h ↦ by
        ext v
        change ρ (g * h) v = ρ g (ρ h v)
        rw [map_mul, mul_apply_eq_comp] }⟩
  exact exists_orthogonalOp_of_contRepresentation π (continuous_clm_apply.2 fun v ↦
    hc.comp (continuous_id.prodMk continuous_const))

/-- A linear isomorphism `e : V ≃ W` of normed spaces gives a homeomorphism of unit spheres,
`v ↦ e(v)/‖e(v)‖`. -/
noncomputable def unitSphereCongr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) : sphere (0 : V) 1 ≃ₜ sphere (0 : W) 1 :=
  have h1 : ∀ v : sphere (0 : V) 1, e v ≠ 0 := fun v h ↦
    ne_zero_of_mem_unit_sphere v (e.map_eq_zero_iff.1 h)
  have h2 : ∀ w : sphere (0 : W) 1, e.symm w ≠ 0 := fun w h ↦
    ne_zero_of_mem_unit_sphere w (e.symm.map_eq_zero_iff.1 h)
  { toFun := fun v ↦ ⟨‖e v‖⁻¹ • e v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (h1 v))]⟩
    invFun := fun w ↦ ⟨‖e.symm w‖⁻¹ • e.symm w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 w))]⟩
    left_inv := fun v ↦ Subtype.ext (by
      have h3 := norm_ne_zero_iff.2 (h1 v)
      have hv : ‖(v : V)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
      simp only [map_smul, e.symm_apply_apply, norm_smul, norm_inv, norm_norm, hv, mul_one, inv_inv,
        smul_smul, mul_inv_cancel₀ h3, one_smul])
    right_inv := fun w ↦ Subtype.ext (by
      have h3 := norm_ne_zero_iff.2 (h2 w)
      have hw : ‖(w : W)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
      simp only [map_smul, e.apply_symm_apply, norm_smul, norm_inv, norm_norm, hw, mul_one, inv_inv,
        smul_smul, mul_inv_cancel₀ h3, one_smul])
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((e.continuous.comp continuous_subtype_val).norm.inv₀ fun v ↦
        norm_ne_zero_iff.2 (h1 v)).smul (e.continuous.comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((e.symm.continuous.comp continuous_subtype_val).norm.inv₀ fun v ↦
        norm_ne_zero_iff.2 (h2 v)).smul (e.symm.continuous.comp continuous_subtype_val) }

omit [FiniteDimensional ℝ V] in
theorem coe_unitSphereCongr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (v : sphere (0 : V) 1) :
    (unitSphereCongr e v : W) = ‖e v‖⁻¹ • e v := rfl

omit [TopologicalSpace G] [CompactSpace G] in
theorem norm_orthogonalOp {m : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (g : G)
    (v : EuclideanSpace ℝ (Fin m)) : ‖orthogonalOp σ g v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary σ g) v

/-- **The action on the unit sphere of an orthogonal representation is locally smooth** (Bredon,
*Introduction to Compact Transformation Groups*, p. 171), for a representation `ρ` on a
finite-dimensional inner product space which preserves the norm. -/
theorem isLocallySmooth_unitSphere {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hc : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    letI := unitSphereAction ρ hρ
    IsLocallySmooth G (sphere (0 : V) 1) := by
  let _ := unitSphereAction ρ hρ
  have := hG.isTopologicalGroup
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_representation ρ hc
  let _ := orthogonalMulAction σ
  have := continuousSMul_orthogonalMulAction σ hσ
  let S : SubMulAction G (EuclideanSpace ℝ (Fin m)) :=
    (isLinearIsometricAction_orthogonalMulAction σ).sphere
  have h : IsLocallySmooth G S := isLocallySmooth_orthogonalSphere σ hG hσ
  have hc' : ContinuousSMul G (sphere (0 : V) 1) := by
    refine ⟨Continuous.subtype_mk ?_ _⟩
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let f : sphere (0 : V) 1 ≃ₜ S := unitSphereCongr e
  refine (isLocallySmooth_congr (Y := S) f fun g v ↦ Subtype.ext ?_).2 h
  change ‖e (ρ g v)‖⁻¹ • e (ρ g v) = orthogonalOp σ g (‖e v‖⁻¹ • e v)
  rw [he, norm_orthogonalOp, map_smul]

/-- A normed space of dimension `n` has covering dimension at most `n`. -/
theorem hasCoveringDimLE_finrank (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : HasCoveringDimLE W (finrank ℝ W) :=
  (toEuclidean (E := W)).toHomeomorph.isEmbedding.hasCoveringDimLE
    (hasCoveringDimLE_euclideanSpace _)

/-- The unit sphere of a normed space of dimension `n` has covering dimension at most `n - 1`. -/
theorem hasCoveringDimLE_unitSphere (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : HasCoveringDimLE (sphere (0 : W) 1) (finrank ℝ W - 1) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ W) with h | h
  · have h1 := finrank_zero_iff.1 h
    have : IsEmpty (sphere (0 : W) 1) := ⟨fun w ↦
      ne_zero_of_mem_unit_sphere w (Subsingleton.elim _ _)⟩
    exact coveringDim_le_iff.1 (by rw [coveringDim_of_isEmpty]; exact bot_le)
  · obtain ⟨n, hn⟩ : ∃ n, finrank ℝ W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have e : W ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
    rw [hn]
    exact (unitSphereCongr e).isEmbedding.hasCoveringDimLE (hasCoveringDimLE_sphere n)

omit [TopologicalSpace G] [CompactSpace G] in
/-- **The dimension of the fixed point sets of a linear sphere**: `dim S(V)^K ≤ dim V^K - 1`. -/
theorem hasCoveringDimLE_fixedPoints_unitSphere {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (K : Subgroup G) :
    letI := unitSphereAction ρ hρ
    HasCoveringDimLE (MulAction.fixedPoints K (sphere (0 : V) 1))
      (finrank ℝ (repFixedSpace ρ K) - 1) := by
  let _ := unitSphereAction ρ hρ
  let f : MulAction.fixedPoints K (sphere (0 : V) 1) → sphere (0 : repFixedSpace ρ K) 1 := fun v ↦
    ⟨⟨v.1.1, (mem_repFixedSpace ρ).2 fun g hg ↦ congrArg Subtype.val (v.2 ⟨g, hg⟩)⟩,
      mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 v.1.2)⟩
  have h1 : IsEmbedding (((↑) : sphere (0 : V) 1 → V) ∘
      ((↑) : MulAction.fixedPoints K (sphere (0 : V) 1) → sphere (0 : V) 1)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hf : IsEmbedding fun v ↦ (((f v : sphere (0 : repFixedSpace ρ K) 1) :
      repFixedSpace ρ K) : V) := h1
  have hf' : IsEmbedding f := (IsEmbedding.of_comp_iff
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1 hf
  exact hf'.hasCoveringDimLE (hasCoveringDimLE_unitSphere _)

end Representation

section Modules

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

omit [FiniteDimensional ℝ V] in
variable (G V) in
/-- **Orthogonalization** for representations given by an action of `G` on `V`. -/
theorem exists_orthogonalOp_of_distribMulAction [FiniteDimensional ℝ V] [IsTopologicalGroup G] :
    ∃ (m : ℕ) (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      Continuous σ ∧ ∀ (g : G) (v : V), e (g • v) = orthogonalOp σ g (e v) :=
  exists_orthogonalOp_of_representation (Representation.ofDistribMulAction ℝ G V) continuous_smul

variable (V) in
/-- **A finite-dimensional representation of a compact Lie group is a locally smooth `G`-space.** -/
theorem isLocallySmooth_representation (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsLocallySmooth G V := by
  have := hG.isTopologicalGroup
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_distribMulAction G V
  have h := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hG σ hσ
  let _ := orthogonalMulAction σ
  have := continuousSMul_orthogonalMulAction σ hσ
  exact (isLocallySmooth_congr (Y := EuclideanSpace ℝ (Fin m)) e.toHomeomorph he).2 h

variable (G V) in
/-- **A finite-dimensional representation of a compact group is a `G`-ENR.** -/
theorem isGENR_representation [IsTopologicalGroup G] : IsGENR G V := by
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_distribMulAction G V
  refine Or.inr ⟨m, σ, e, univ, e.symm, hσ, e.toHomeomorph.isEmbedding, he, isOpen_univ,
    subset_univ _, fun _ _ _ ↦ mem_univ _, e.symm.continuous.continuousOn, e.symm_apply_apply,
    fun g v _ ↦ ?_⟩
  rw [e.symm_apply_eq, he, e.apply_symm_apply]

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G V] in
/-- `dim V^K` as a covering dimension. -/
theorem hasCoveringDimLE_fixedPoints_representation (K : Subgroup G) :
    HasCoveringDimLE (MulAction.fixedPoints K V) (finrank ℝ (repFixed V K)) := by
  have h : IsEmbedding fun v : MulAction.fixedPoints K V ↦
      (⟨v, fun g hg ↦ v.2 ⟨g, hg⟩⟩ : repFixed V K) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 IsEmbedding.subtypeVal
  exact h.hasCoveringDimLE (hasCoveringDimLE_finrank _)

/-! ### The one-point compactification -/

/-- The representation `σ ⊕ 1` on `ℝᵐ ⊕ ℝ`. -/
noncomputable def orthogonalSumTrivial {m : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) :
    Representation ℝ G (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) where
  toFun g :=
    { toFun := fun w ↦ WithLp.toLp 2 (orthogonalOp σ g w.fst, w.snd)
      map_add' := fun w w' ↦ congrArg (WithLp.toLp 2) (Prod.ext (map_add _ _ _) rfl)
      map_smul' := fun c w ↦ congrArg (WithLp.toLp 2) (Prod.ext (map_smul _ _ _) rfl) }
  map_one' := by
    refine LinearMap.ext fun w ↦ ?_
    change WithLp.toLp 2 (orthogonalOp σ 1 w.fst, w.snd) = w
    rw [orthogonalOp_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun w ↦ ?_
    change WithLp.toLp 2 (orthogonalOp σ (g * h) w.fst, w.snd) =
      WithLp.toLp 2 (orthogonalOp σ g (orthogonalOp σ h w.fst), w.snd)
    rw [orthogonalOp_mul]
    rfl

omit [TopologicalSpace G] [CompactSpace G] in
theorem norm_orthogonalSumTrivial {m : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (g : G)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) : ‖orthogonalSumTrivial σ g w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖orthogonalOp σ g w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 = _
  rw [norm_orthogonalOp]

omit [CompactSpace G] in
theorem continuous_orthogonalSumTrivial {m : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
    (hσ : Continuous σ) : Continuous fun p : G × WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
      orthogonalSumTrivial σ p.1 p.2 := by
  refine (WithLp.prod_continuous_toLp 2 _ ℝ).comp (Continuous.prodMk ?_ ?_)
  · exact ((continuous_orthogonalOp σ hσ).comp continuous_fst).clm_apply
      ((WithLp.continuous_fst 2 _ ℝ).comp continuous_snd)
  · exact (WithLp.continuous_snd 2 _ ℝ).comp continuous_snd

variable (G V) in
/-- **The sphere `S^V` as a linear sphere**: the one-point compactification of a finite-dimensional
representation `V` of a compact group is equivariantly homeomorphic to the unit sphere of `ℝᵐ ⊕ ℝ`
for an orthogonal representation on `ℝᵐ`. -/
theorem exists_onePoint_homeomorph_unitSphere [IsTopologicalGroup G] :
    ∃ (m : ℕ) (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (e : OnePoint V ≃ₜ sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) 1), Continuous σ ∧
      letI := unitSphereAction (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
      ∀ (g : G) (x : OnePoint V), e (g • x) = g • e x := by
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_distribMulAction G V
  refine ⟨m, σ, (e.toHomeomorph.onePointCongr).trans (poleHomeomorph _), hσ, fun g x ↦
    Subtype.ext ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    change poleFun ∞ = orthogonalSumTrivial σ g (poleFun ∞)
    rw [poleFun_infty]
    exact congrArg (WithLp.toLp 2) (Prod.ext (map_zero _).symm rfl)
  | coe v =>
    change poleFun ((e (g • v) : EuclideanSpace ℝ (Fin m)) : OnePoint _) =
      orthogonalSumTrivial σ g (poleFun ((e v : EuclideanSpace ℝ (Fin m)) : OnePoint _))
    rw [he, poleFun_coe, poleFun_coe, norm_orthogonalOp]
    exact congrArg (WithLp.toLp 2) (Prod.ext (map_smul _ _ _).symm rfl)

variable (G V) in
/-- **The sphere `S^V` of a representation of a compact group is a `G`-ENR.** -/
theorem isGENR_onePoint [IsTopologicalGroup G] : IsGENR G (OnePoint V) := by
  obtain ⟨m, σ, e, hσ, he⟩ := exists_onePoint_homeomorph_unitSphere G V
  have h := isGENR_unitSphere (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
    (continuous_orthogonalSumTrivial σ hσ)
  let _ := unitSphereAction (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
  exact IsGENR.of_homeomorph h e.symm fun g x ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]

variable (V) in
/-- **The sphere `S^V` of a representation of a compact Lie group is a locally smooth
`G`-space.** -/
theorem isLocallySmooth_onePoint (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsLocallySmooth G (OnePoint V) := by
  have := hG.isTopologicalGroup
  obtain ⟨m, σ, e, hσ, he⟩ := exists_onePoint_homeomorph_unitSphere G V
  have h := isLocallySmooth_unitSphere hG (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
    (continuous_orthogonalSumTrivial σ hσ)
  let _ := unitSphereAction (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
  have := (isGENR_onePoint G V).continuousSMul
  have : ContinuousSMul G (sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) 1) :=
    (isGENR_unitSphere (orthogonalSumTrivial σ) (norm_orthogonalSumTrivial σ)
      (continuous_orthogonalSumTrivial σ hσ)).continuousSMul
  exact (isLocallySmooth_congr e he).2 h

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G V] in
/-- **The dimension of the fixed point sets of `S^V`**: `dim (S^V)^K ≤ dim V^K`. -/
theorem hasCoveringDimLE_fixedPoints_onePoint (K : Subgroup G) :
    HasCoveringDimLE (MulAction.fixedPoints K (OnePoint V)) (finrank ℝ (repFixed V K)) := by
  have : MetrizableSpace (OnePoint V) := metrizableSpace_onePoint
  let P : Bool → Set (MulAction.fixedPoints K (OnePoint V)) := fun b ↦
    if b then {x | (x : OnePoint V) = ∞} else {x | (x : OnePoint V) ≠ ∞}
  have h1 : IsClosed {x : MulAction.fixedPoints K (OnePoint V) | (x : OnePoint V) = ∞} :=
    isClosed_eq continuous_subtype_val continuous_const
  refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := P) ?_ ?_ ?_
  · rintro (_ | _)
    · exact h1.isOpen_compl.isLocallyClosed
    · exact h1.isLocallyClosed
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases hx : (x : OnePoint V) = ∞
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  · rintro (_ | _)
    · have hP : ∀ x : P false, ∃ v : MulAction.fixedPoints K V,
          ((v : V) : OnePoint V) = ((x : MulAction.fixedPoints K (OnePoint V)) : OnePoint V) := by
        rintro ⟨⟨x, hx⟩, hx'⟩
        obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx'
        exact ⟨⟨v, fun k ↦ OnePoint.coe_injective (hx k)⟩, rfl⟩
      choose f hf using hP
      have hc : IsEmbedding (((↑) : V → OnePoint V) ∘ ((↑) : MulAction.fixedPoints K V → V)) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
      have hfe : IsEmbedding f := by
        refine (IsEmbedding.of_comp_iff hc).1 ?_
        have h2 : (((↑) : V → OnePoint V) ∘ ((↑) : MulAction.fixedPoints K V → V)) ∘ f =
            ((↑) : MulAction.fixedPoints K (OnePoint V) → OnePoint V) ∘
              ((↑) : P false → MulAction.fixedPoints K (OnePoint V)) := funext hf
        rw [h2]
        exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      exact hfe.hasCoveringDimLE (hasCoveringDimLE_fixedPoints_representation K)
    · have : Subsingleton (P true) := ⟨fun x y ↦ Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩
      have h0 : IsEmbedding fun _ : P true ↦ (⟨0, fun k ↦ smul_zero k⟩ :
          MulAction.fixedPoints K V) := .of_subsingleton _
      exact h0.hasCoveringDimLE (hasCoveringDimLE_fixedPoints_representation K)

end Modules

end TopComb
