module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TopComb.CompactLie.Orthogonal
public import TopComb.TransformationGroups.ContractibleManifolds.Disk
public import TopComb.TransformationGroups.SigmaHomology.ComplementaryArc
public import TopComb.TransformationGroups.SigmaHomology.NonOrthogonal

/-!
# Orthogonal actions with fixed point set of complementary dimension

Corollary V.2.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 232, for the actions `TopComb.IsComplementaryAction ρ m M` of Theorem V.2.1.

The unit sphere of `ℝᵏ × ℝᵐ⁺¹`, on which `G` acts by an orthogonal representation `ρ` on `ℝᵏ` and
trivially on `ℝᵐ⁺¹`, is the model `{(w, b) | ‖w‖ = φ(b)}` over the ball `Dᵐ⁺¹` for the function
`φ(b) = √(1 - ‖b‖²)`. So an action whose orbit space is homeomorphic to `Dᵐ⁺¹` is equivalent to this
orthogonal action by the uniqueness in Theorem V.2.1.

* `TopComb.IsOrthogonalAction G M n`: the action of `G` on `M` is equivalent to an orthogonal action
  on `Sⁿ`.
* `TopComb.IsOrthogonalAction.fixedPoints_homeomorph_sphere`: the fixed point set of an orthogonal
  action on `Sⁿ` that is `m`-dimensional at some point is homeomorphic to `Sᵐ`.
* `TopComb.IsComplementaryAction.isOrthogonalAction_of_homeomorph`: the action is orthogonal if the
  orbit space is a ball.
* `TopComb.isOrthogonalAction_of_isolated_fixedPoint`: the case of an isolated fixed point.
* `TopComb.IsComplementaryAction.isOrthogonalAction_iff`: on a simply connected `M` and for
  `m ≠ 0, 2, 3` the action is orthogonal if and only if `M^G` is homeomorphic to `Sᵐ`.
* `TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph_sphere_iff`: for `m ≥ 5` this holds
  if and only if `M^G` is simply connected.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti Metric
open scoped Manifold

namespace TopComb

/-! ### Orthogonal actions on spheres -/

/-- **An action equivalent to an orthogonal action on `Sⁿ`**: there are a continuous homomorphism
`σ : G → O(n + 1)` and a homeomorphism `F` of `M` onto the unit sphere of `ℝⁿ⁺¹` with
`F(g x) = σ(g) F(x)`. -/
def IsOrthogonalAction (G M : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace M]
    [MulAction G M] (n : ℕ) : Prop :=
  ∃ σ : G →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ, Continuous σ ∧
    ∃ F : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ (g : G) (x : M),
      (F (g • x) : EuclideanSpace ℝ (Fin (n + 1))) = orthogonalOp σ g (F x)

section Isometry

variable {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Orthogonal coordinates**: a continuous norm-preserving representation on an inner product
space of dimension `N` is given by a homomorphism into `O(N)` in an orthonormal basis. -/
theorem exists_orthogonalOp_of_norm_map {N : ℕ} (hN : finrank ℝ V = N) (τ : Representation ℝ G V)
    (hτ : ∀ g v, ‖τ g v‖ = ‖v‖) (hc : ∀ v, Continuous fun g => τ g v) :
    ∃ (σ : G →* Matrix.orthogonalGroup (Fin N) ℝ) (L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)),
      Continuous σ ∧ ∀ g v, L (τ g v) = orthogonalOp σ g (L v) := by
  let L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hN)).repr
  let π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin N)) := ⟨
    { toFun := fun g => LinearMap.toContinuousLinearMap
        (L.toLinearEquiv.toLinearMap ∘ₗ τ g ∘ₗ L.symm.toLinearEquiv.toLinearMap)
      map_one' := by
        ext1 v
        change L (τ 1 (L.symm v)) = v
        rw [map_one, one_apply_eq_self, L.apply_symm_apply]
      map_mul' := fun g h => by
        ext1 v
        change L (τ (g * h) (L.symm v)) = L (τ g (L.symm (L (τ h (L.symm v)))))
        rw [map_mul, mul_apply_eq_comp, L.symm_apply_apply] }⟩
  have hπ : ∀ g v, π g v = L (τ g (L.symm v)) := fun _ _ => rfl
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map _).2 fun g v => by
    rw [hπ, L.norm_map, hτ, L.symm.norm_map]
  refine ⟨orthogonalHomOfIsUnitary π hu, L, continuous_orthogonalHomOfIsUnitary π hu
    (continuous_clm_apply.2 fun v => L.continuous.comp (hc _)), fun g v => ?_⟩
  have h₁ := toEuclideanLin_orthogonalHomOfIsUnitary π hu g (L v)
  rw [hπ, L.symm_apply_apply] at h₁
  exact h₁.symm

/-- An action equivalent to a norm-preserving representation on a unit sphere is orthogonal. -/
theorem IsOrthogonalAction.of_representation {M : Type*} [TopologicalSpace M] [MulAction G M]
    {n : ℕ} (hn : finrank ℝ V = n + 1) (τ : Representation ℝ G V) (hτ : ∀ g v, ‖τ g v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun g => τ g v) (F : M ≃ₜ sphere (0 : V) 1)
    (hF : ∀ (g : G) (x : M), (F (g • x) : V) = τ g (F x)) : IsOrthogonalAction G M n := by
  obtain ⟨σ, L, hσ, hL⟩ := exists_orthogonalOp_of_norm_map hn τ hτ hc
  refine ⟨σ, hσ, F.trans (L.toHomeomorph.subtype fun v => ?_), fun g x => ?_⟩
  · rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (congrArg (· = 1) (L.norm_map v)).to_iff.symm
  · change L (F (g • x)) = orthogonalOp σ g (L (F x))
    rw [hF, hL]

end Isometry

section Sum

variable {G : Type*} [Group G] {k : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ)
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The representation `ρ ⊕ 1` on `ℝᵏ × W`. -/
def orthogonalAddTrivial : Representation ℝ G (WithLp 2 (EuclideanSpace ℝ (Fin k) × W)) where
  toFun g :=
    { toFun := fun w => WithLp.toLp 2 (orthogonalOp ρ g w.fst, w.snd)
      map_add' := fun w w' => congrArg (WithLp.toLp 2) (Prod.ext (map_add _ _ _) rfl)
      map_smul' := fun c w => congrArg (WithLp.toLp 2) (Prod.ext (map_smul _ _ _) rfl) }
  map_one' := by
    refine LinearMap.ext fun w => ?_
    change WithLp.toLp 2 (orthogonalOp ρ 1 w.fst, w.snd) = w
    rw [orthogonalOp_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun w => ?_
    change WithLp.toLp 2 (orthogonalOp ρ (g * h) w.fst, w.snd) =
      WithLp.toLp 2 (orthogonalOp ρ g (orthogonalOp ρ h w.fst), w.snd)
    rw [orthogonalOp_mul_apply]

variable {W}

theorem orthogonalAddTrivial_apply (g : G) (w : WithLp 2 (EuclideanSpace ℝ (Fin k) × W)) :
    orthogonalAddTrivial ρ W g w = WithLp.toLp 2 (orthogonalOp ρ g w.fst, w.snd) := rfl

theorem norm_orthogonalAddTrivial (g : G) (w : WithLp 2 (EuclideanSpace ℝ (Fin k) × W)) :
    ‖orthogonalAddTrivial ρ W g w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, orthogonalAddTrivial_apply]
  change ‖orthogonalOp ρ g w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 = _
  rw [norm_orthogonalOp_apply]

theorem continuous_orthogonalAddTrivial [TopologicalSpace G] (hρ : Continuous ρ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin k) × W)) :
    Continuous fun g => orthogonalAddTrivial ρ W g w :=
  (WithLp.prod_continuous_toLp 2 _ _).comp
    (((continuous_orthogonalOp ρ hρ).clm_apply continuous_const).prodMk continuous_const)

end Sum

section Fixed

variable {G M : Type} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M] {n : ℕ}

/-- An orthogonal action in the sense of `IsOrthogonalAction` is one in the sense of
`IsOrthogonalSphere`. -/
theorem IsOrthogonalAction.isOrthogonalSphere (h : IsOrthogonalAction G M n) :
    IsOrthogonalSphere G M := by
  obtain ⟨σ, -, F, hF⟩ := h
  let τ : G →* (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    { toFun := fun g => Unitary.linearIsometryEquiv ⟨orthogonalOp σ g, orthogonalOp_mem_unitary σ g⟩
      map_one' := LinearIsometryEquiv.ext fun v => by
        change orthogonalOp σ 1 v = v
        rw [orthogonalOp_one]
        rfl
      map_mul' := fun g g' => LinearIsometryEquiv.ext (orthogonalOp_mul_apply σ g g') }
  exact ⟨_, _, _, inferInstance, τ, F, hF⟩

/-- **The fixed point set of an orthogonal action on a sphere** is homeomorphic to `Sᵐ` if some
fixed point has a neighbourhood in it homeomorphic to `ℝᵐ`. -/
theorem IsOrthogonalAction.fixedPoints_homeomorph_sphere (h : IsOrthogonalAction G M n) {m : ℕ}
    {x : fixedPoints G M} (hx : IsLocallyEuclideanAt x m) :
    Nonempty (fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  obtain ⟨d, ⟨e⟩⟩ := h.isOrthogonalSphere.exists_fixedPoints_homeomorph ⊤
  have h₁ : fixedPoints G M = fixedPoints (⊤ : Subgroup G) M :=
    Set.ext fun y => ⟨fun hy g => hy g, fun hy g => hy ⟨g, trivial⟩⟩
  let f : fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    (Homeomorph.setCongr h₁).trans e
  rcases d with _ | d
  · exact absurd (mem_sphere_zero_iff_norm.1 (f x).2)
      (by rw [Subsingleton.elim (f x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero]; exact zero_ne_one)
  · have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1))
    have h₂ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin d)) (f x)
    rw [finrank_euclideanSpace_fin] at h₂
    obtain rfl := (hx.map f.isOpenEmbedding).eq h₂
    exact ⟨f⟩

end Fixed

/-! ### The unit sphere as a model over the ball -/

section Ball

variable {G : Type} [Group G] {k : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (m : ℕ)

/-- The function `φ(b) = √(1 - ‖b‖²)` on the ball `Dᵐ⁺¹`. -/
def ballModelHeight (b : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ℝ :=
  √(1 - ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)

variable {m} in
theorem ballModelHeight_nonneg (b : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    0 ≤ ballModelHeight m b := Real.sqrt_nonneg _

variable {m} in
theorem ballModelHeight_sq (b : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ballModelHeight m b ^ 2 = 1 - ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
  refine Real.sq_sqrt (sub_nonneg.2 ?_)
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 b.2)

theorem continuous_ballModelHeight : Continuous (ballModelHeight m) := by
  unfold ballModelHeight
  fun_prop

/-- The ball `Dᵐ⁺¹` is a manifold with boundary. -/
theorem isManifoldWithBoundaryOfDim_closedBall : IsManifoldWithBoundaryOfDim
    (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m :=
  isManifoldWithBoundaryOfDim_of_chartedSpace

variable {m} in
/-- The zeros of `φ` are the points of the sphere, the boundary of the ball. -/
theorem ballModelHeight_eq_zero_iff (b : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ballModelHeight m b = 0 ↔
      b ∈ manifoldBoundary (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1))
  have h₁ : b ∈ manifoldBoundary (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m ↔
      ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
    rw [manifoldBoundary_eq_boundary]
    exact isBoundaryPoint_closedBall_iff
  rw [h₁, ← sq_eq_zero_iff, ballModelHeight_sq, sub_eq_zero, eq_comm]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

variable {ρ m} in
theorem norm_toLp_ballModel (p : ComplementaryModel ρ (ballModelHeight m)) :
    ‖WithLp.toLp 2 (p.vec, (p.base : EuclideanSpace ℝ (Fin (m + 1))))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  change ‖p.vec‖ ^ 2 + ‖(p.base : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = _
  rw [p.norm_vec, ballModelHeight_sq, sub_add_cancel, one_pow]

variable {m} in
theorem norm_snd_le_one
    (q : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1)))) 1) :
    q.1.snd ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 q.1
  rw [mem_sphere_zero_iff_norm.1 q.2] at h
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  nlinarith [sq_nonneg ‖q.1.fst‖]

variable {m} in
theorem norm_fst_eq_ballModelHeight
    (q : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1)))) 1) :
    ‖q.1.fst‖ = ballModelHeight m ⟨q.1.snd, norm_snd_le_one q⟩ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 q.1
  rw [mem_sphere_zero_iff_norm.1 q.2] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (ballModelHeight_nonneg _), ballModelHeight_sq]
  linarith

/-- **The model over the ball is the unit sphere of `ℝᵏ × ℝᵐ⁺¹`.** -/
def ballModelHomeomorph : ComplementaryModel ρ (ballModelHeight m) ≃ₜ
    sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1)))) 1 where
  toFun p := ⟨WithLp.toLp 2 (p.vec, p.base), mem_sphere_zero_iff_norm.2 (norm_toLp_ballModel p)⟩
  invFun q := ComplementaryModel.mk q.1.fst ⟨q.1.snd, norm_snd_le_one q⟩
    (norm_fst_eq_ballModelHeight q)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((WithLp.prod_continuous_toLp 2 _ _).comp
    (ComplementaryModel.continuous_vec.prodMk
      (continuous_subtype_val.comp ComplementaryModel.continuous_base))).subtype_mk _
  continuous_invFun := ComplementaryModel.continuous_mk
    ((WithLp.continuous_fst 2 _ _).comp continuous_subtype_val)
    (((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val).subtype_mk norm_snd_le_one)
    norm_fst_eq_ballModelHeight

end Ball

/-- **Corollary V.2.2 for an isolated fixed point** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232, for `n - d - 1 = 0`): a locally smooth action on a compact
`(d + 1)`-manifold that is a cohomology sphere, with principal orbits of dimension `d` and an
isolated fixed point, is equivalent to an orthogonal action. -/
theorem isOrthogonalAction_of_isolated_fixedPoint {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] {d : ℕ}
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    (hMe : Cech.IsLocallyEuclidean (d + 1) M) (hS : Cech.IsIntCohomologySphere M (d + 1))
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) (hd : coveringDim (G ⧸ H) = d) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0) :
    IsOrthogonalAction G M (d + 1) := by
  obtain ⟨ρ, hρ, -, -, F, hF⟩ := exists_suspension_homeomorph hG hM hMe hS hH hd hx₀ hloc
  exact .of_representation (V := WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ))
    (by rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_self]) _ (norm_orthogonalAddTrivial ρ) (continuous_orthogonalAddTrivial ρ hρ) F
    fun g x => WithLp.ofLp_injective 2 (Prod.ext (hF g x).1 (hF g x).2)

namespace IsComplementaryAction

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (h : IsComplementaryAction ρ m M)
include h

/-- **The action is `ρ ⊕ 1` on the unit sphere of `ℝᵈ⁺¹ × ℝᵐ⁺¹` if the orbit space is a ball**
(Bredon, *Introduction to Compact Transformation Groups*, p. 232). -/
theorem exists_homeomorph_unitSphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) (hρ : Continuous ρ)
    (e : orbitRel.Quotient G M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ F : M ≃ₜ sphere
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) 1,
      ∀ (g : G) (x : M), (F (g • x)).1 = orthogonalAddTrivial ρ _ g (F x).1 := by
  have := hG.isTopologicalGroup
  have hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v := fun _ _ => h.exists_orthogonalOp_eq
  have hB := isManifoldWithBoundaryOfDim_closedBall m
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hφ := continuous_ballModelHeight m
  have hφ₀ := ballModelHeight_nonneg (m := m)
  have := ComplementaryModel.compactSpace (ρ := ρ) hφ
  have := ComplementaryModel.continuousSMul (φ := ballModelHeight m) hρ
  obtain ⟨E, -⟩ := ComplementaryModel.exists_quotientHomeomorph (ρ := ρ) hρt hφ hφ₀
  obtain ⟨F, hF, -⟩ := h.exists_homeomorph hG hm
    (ComplementaryModel.isComplementaryAction hG hρ hρt hB Cech.isAcyclic_of_contractibleSpace
      hφ hφ₀ ballModelHeight_eq_zero_iff) (e.trans E.symm)
  exact ⟨F.trans (ballModelHomeomorph ρ m), fun g x => by
    rw [Homeomorph.trans_apply, hF]
    rfl⟩

/-- **The action is equivalent to an orthogonal action if the orbit space is a ball** (Bredon,
*Introduction to Compact Transformation Groups*, p. 232). -/
theorem isOrthogonalAction_of_homeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) (hρ : Continuous ρ)
    (e : orbitRel.Quotient G M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    IsOrthogonalAction G M (m + d + 1) := by
  obtain ⟨F, hF⟩ := h.exists_homeomorph_unitSphere hG hm hρ e
  exact .of_representation (by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega) _ (norm_orthogonalAddTrivial ρ) (continuous_orthogonalAddTrivial ρ hρ) F hF

/-- **The fixed point set is the boundary of the orbit space.** -/
theorem nonempty_fixedPoints_homeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) :
    Nonempty (fixedPoints G M ≃ₜ manifoldBoundary (orbitRel.Quotient G M) m) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (fixedPoints G M) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_continuousSMul G M).isCompact
  rw [(h.isManifoldWithBoundaryOfDim_and_boundary hG hm).2]
  let f : fixedPoints G M → fixedOrbits G M := fun x => ⟨Quotient.mk _ x.1, x, x.2, rfl⟩
  have hf : Continuous f := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hxy)
      exact Subtype.ext (hg.symm.trans (y.2 g))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- **The orbit space is a ball if `M^G` is homeomorphic to `Sᵐ`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 232), for a simply connected `M` and `m ≠ 0, 2, 3`. -/
theorem nonempty_quotient_homeomorph_closedBall [SimplyConnectedSpace M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0) (h₂ : m ≠ 2) (h₃ : m ≠ 3)
    (e : fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Nonempty (orbitRel.Quotient G M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  have := h.simplyConnectedSpace_quotient hG
  have := h.contractibleSpace_quotient hG hm
  obtain ⟨f⟩ := h.nonempty_fixedPoints_homeomorph hG hm
  exact (h.isManifoldWithBoundaryOfDim_and_boundary hG hm).1.nonempty_homeomorph_closedBall
    h₂ h₃ (f.symm.trans e)

/-- **The first assertion of Corollary V.2.2** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232), for a simply connected `M` and `m ≠ 0, 2, 3`: the action is
equivalent to an orthogonal action if and only if `M^G` is homeomorphic to `Sᵐ`. -/
theorem isOrthogonalAction_iff [SimplyConnectedSpace M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0) (h₂ : m ≠ 2) (h₃ : m ≠ 3)
    (hρ : Continuous ρ) : IsOrthogonalAction G M (m + d + 1) ↔
      Nonempty (fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  constructor
  · intro ho
    obtain ⟨x, hx, hloc⟩ := h.exists_fixedPoint
    exact ho.fixedPoints_homeomorph_sphere hloc
  · rintro ⟨e⟩
    obtain ⟨E⟩ := h.nonempty_quotient_homeomorph_closedBall hG hm h₂ h₃ e
    exact h.isOrthogonalAction_of_homeomorph hG hm hρ E

/-- **The second assertion of Corollary V.2.2** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232), for a simply connected `M` and `m ≥ 5`: the fixed point set is
homeomorphic to `Sᵐ` if and only if it is simply connected. -/
theorem nonempty_fixedPoints_homeomorph_sphere_iff [SimplyConnectedSpace M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : 5 ≤ m) :
    Nonempty (fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ↔
      SimplyConnectedSpace (fixedPoints G M) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  have := h.simplyConnectedSpace_quotient hG
  have := h.contractibleSpace_quotient hG (by omega)
  obtain ⟨f⟩ := h.nonempty_fixedPoints_homeomorph hG (by omega)
  have h₁ := (h.isManifoldWithBoundaryOfDim_and_boundary hG (by omega)).1
    |>.nonempty_homeomorph_sphere_iff hm
  constructor
  · rintro ⟨e⟩
    have := h₁.1 ⟨f.symm.trans e⟩
    exact f.toHomotopyEquiv.simplyConnectedSpace
  · intro
    obtain ⟨e⟩ := h₁.2 f.symm.toHomotopyEquiv.simplyConnectedSpace
    exact ⟨f.trans e⟩

end IsComplementaryAction

end TopComb
