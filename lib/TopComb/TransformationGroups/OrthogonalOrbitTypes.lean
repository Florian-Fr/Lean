module

public import TopComb.TransformationGroups.LinearCone
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.OrthogonalAction
public import TopComb.TransformationGroups.LocallySmooth
public import TopComb.TransformationGroups.LinearSlice

/-!
# Orbit types of orthogonal actions and the unit sphere

Exercise II.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 112: an orthogonal action of a compact Lie group on `ℝⁿ` has only finitely many orbit
types; and the remark of p. 171 that the action on the unit sphere is locally smooth, with linear
slices of dimension less than `n`.

* `orbitTypeMap f`: the map `(H) ↦ (f(H))` of orbit types along a homomorphism `f`;
* `IsLinearIsometricAction.inner_smul_smul`: an additive linear isometric action preserves inner
  products;
* `finite_image_orbitTypeOf_of_submodule`: for a compact Lie group `K` acting linearly and
  isometrically on a finite-dimensional real inner product space `F`, only finitely many orbit
  types occur in an invariant subspace `W` (induction on `dim W`);
* `finite_range_orbitTypeOf_of_isLinearIsometricAction`: the same for `F`, and
  `finite_range_orbitTypeOf_sphere` for the unit sphere of `F`;
* `isLinearIsometricAction_orthogonalMulAction`, `finite_range_orbitTypeOf_orthogonalMulAction`,
  `finite_range_orbitTypeOf_orthogonalMulAction_sphere`: Exercise II.2 for `ℝⁿ` and for its unit
  sphere;
* `subspaceRep`: the orthogonal representation `L →* O(dim W)` on an invariant subspace `W`, in
  an orthonormal basis of `W`;
* `IsLinearSliceOfDim G x S m`: a linear slice whose representation has dimension `m`;
* `IsSlice.preimage_subMulAction`: a slice at a point of an invariant subspace restricts to a
  slice of the subspace;
* `sphereChart`, `sphereChartInv`: the central projection of the unit sphere at `s₀` onto the
  orthogonal complement of `s₀`, and its inverse;
* `exists_isLinearSliceOfDim_sphere`: a slice `N ∩ B(s₀, ε)` of `F` with `N` a subspace gives a
  linear slice of the unit sphere at `s₀` of dimension `dim (N ∩ s₀^⊥)`;
* `exists_isLinearSliceOfDim_orthogonalSphere`, `isLocallySmooth_orthogonalSphere`: the unit
  sphere of an orthogonal representation on `ℝⁿ` is locally smooth, with linear slices of
  dimension less than `n` (from the normal slices of Corollary II.5.2).

## The arguments

For Exercise II.2, as in the hint of the book, consider the unit sphere and the isotropy group
`K_v` at a point `v` of it. A slice `A` at `v` (Theorem II.5.4) gives the neighbourhood `K(A)` of
`v`, and every point of `A` has its isotropy group in `K_v`. Since `K_v` fixes `v` and acts
linearly, the isotropy group of `a ∈ A` is the isotropy group in `K_v` of the projection of `a` to
the orthogonal complement `v^⊥`, a `K_v`-invariant subspace of smaller dimension. By induction
(over all compact Lie groups at once) only finitely many orbit types occur near `v`; the unit
sphere of `W` is compact, and `w ≠ 0` and `w/‖w‖` have the same isotropy group.

For the sphere, the normal slice `V_ε = N ∩ B(s₀, ε)` of Corollary II.5.2 at a point `s₀` of the
unit sphere meets the sphere in a slice of the sphere. The central projection
`s ↦ (s - ⟪s₀, s⟫ s₀)/⟪s₀, s⟫` is `K_{s₀}`-equivariant and maps a neighbourhood of `s₀` in this
slice onto a ball of `N ∩ s₀^⊥`, which is equivalent to `ℝ^{dim (N ∩ s₀^⊥)}` with an orthogonal
action; `N ∩ s₀^⊥` does not contain `s₀`, so its dimension is less than `n`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology Function Pointwise

open scoped RealInnerProductSpace Manifold ContDiff

namespace TopComb

/-! ### Orbit types along a homomorphism -/

section OrbitTypeMap

variable {L K : Type*} [Group L] [Group K]

/-- The map of orbit types induced by a homomorphism `f : L →* K`: the type of `L/H` goes to the
type of `K/f(H)`. -/
def orbitTypeMap (f : L →* K) : OrbitType L → OrbitType K :=
  Quotient.lift (fun H : Subgroup L => OrbitType.mk (H.map f)) fun H₁ H₂ h => by
    obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 (Quotient.sound h)
    refine orbitType_mk_eq_mk_iff.2 ⟨f a, ?_⟩
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext l
    simp [MulAut.conj_apply]

@[simp]
theorem orbitTypeMap_mk (f : L →* K) (H : Subgroup L) :
    orbitTypeMap f (OrbitType.mk H) = OrbitType.mk (H.map f) :=
  rfl

end OrbitTypeMap

/-! ### Linear isometric actions -/

namespace IsLinearIsometricAction

variable {K F : Type*} [Group K] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MulAction K F]
  (h : IsLinearIsometricAction K F) (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v)

include h hadd

/-- An additive linear isometric action is compatible with linear combinations. -/
theorem smul_sub_smul (g : K) (u v : F) (c : ℝ) : g • (u - c • v) = g • u - c • g • v := by
  rw [sub_eq_add_neg, hadd, ← neg_smul, h.smul_real_smul, neg_smul, ← sub_eq_add_neg]

/-- An additive linear isometric action preserves inner products. -/
theorem inner_smul_smul (g : K) (u v : F) : ⟪g • u, g • v⟫ = ⟪u, v⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← hadd,
    h.norm_smul_eq, h.norm_smul_eq, h.norm_smul_eq]

omit hadd in
/-- A nonzero multiple `c v` has the same isotropy group as `v`. -/
theorem stabilizer_real_smul {c : ℝ} (hc : c ≠ 0) (v : F) :
    stabilizer K (c • v) = stabilizer K v := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, h.smul_real_smul]
  exact (smul_right_injective F hc).eq_iff

omit hadd in
/-- The restriction of a linear isometric action to a subgroup is linear isometric. -/
theorem subgroup (L : Subgroup K) : IsLinearIsometricAction L F :=
  ⟨fun g => h.smul_real_smul g, fun g => h.norm_smul_eq g⟩

end IsLinearIsometricAction

/-! ### Exercise II.2 -/

section Finite

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

universe u

omit [FiniteDimensional ℝ F] in
/-- The isotropy group of a point `a` whose isotropy group lies in `K_v`, `‖v‖ = 1`, is the
image of the isotropy group in `K_v` of `a - ⟪v, a⟫ v`. -/
theorem stabilizer_eq_map_stabilizer_sub {K : Type*} [Group K] [MulAction K F]
    (h : IsLinearIsometricAction K F) (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v)
    {v a : F} (hle : stabilizer K a ≤ stabilizer K v) :
    stabilizer K a =
      (stabilizer (stabilizer K v) (a - ⟪v, a⟫ • v)).map (stabilizer K v).subtype := by
  ext k
  constructor
  · intro hk
    refine ⟨⟨k, hle hk⟩, ?_, rfl⟩
    change k • (a - ⟪v, a⟫ • v) = a - ⟪v, a⟫ • v
    rw [h.smul_sub_smul hadd, show k • a = a from hk, show k • v = v from hle hk]
  · rintro ⟨⟨k, hkv⟩, hk, rfl⟩
    have hk' : k • (a - ⟪v, a⟫ • v) = a - ⟪v, a⟫ • v := hk
    have hkv' : k • v = v := hkv
    rw [h.smul_sub_smul hadd, hkv', sub_left_inj] at hk'
    exact hk'

/-- **Orbit types in an invariant subspace.** For a compact Lie group `K` acting continuously,
linearly and isometrically on a finite-dimensional real inner product space `F`, only finitely
many orbit types occur in a `K`-invariant subspace `W` of `F`. The induction on `dim W` of
Exercise II.2 of Bredon, *Introduction to Compact Transformation Groups* (p. 112). -/
theorem finite_image_orbitTypeOf_of_submodule :
    ∀ (n : ℕ) (K : Type u) [Group K] [TopologicalSpace K] [CompactSpace K] [MulAction K F]
      [ContinuousSMul K F], TopologicalGroup.IsFiniteDimRealLieGroup K →
      IsLinearIsometricAction K F → (∀ (g : K) (u v : F), g • (u + v) = g • u + g • v) →
      ∀ W : Submodule ℝ F, Module.finrank ℝ W ≤ n → (∀ (g : K), ∀ w ∈ W, g • w ∈ W) →
        (orbitTypeOf K '' (W : Set F)).Finite := by
  intro n
  induction n with
  | zero =>
    intro K _ _ _ _ _ _ _ _ W hW _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)
    rw [hbot, Submodule.bot_coe, image_singleton]
    exact finite_singleton _
  | succ n ih =>
    intro K _ _ _ _ _ hK h hadd W hW hWinv
    have := hK.isTopologicalGroup
    have := hK.t2Space
    -- the points of the unit sphere of `W`
    set Sph : Set F := (W : Set F) ∩ Metric.sphere 0 1 with hSph
    have hSphc : IsCompact Sph :=
      (isCompact_sphere (0 : F) 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
    -- a slice at every point of `F`
    have hslice : ∀ v : F, ∃ A : Set F, IsSlice K v A := fun v =>
      exists_isSlice_of_isFiniteDimRealLieGroup hK v
    choose A hA using hslice
    -- the orbit types of the points of `W` in the saturation of the slice at `v ∈ Sph`
    have hloc : ∀ v ∈ Sph, (orbitTypeOf K '' ((W : Set F) ∩ (univ : Set K) • A v)).Finite := by
      intro v hv
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv.2
      set Kv := stabilizer K v
      have hKv : TopologicalGroup.IsFiniteDimRealLieGroup Kv :=
        isFiniteDimRealLieGroup_stabilizer hK v
      have : CompactSpace Kv := compactSpace_stabilizer v
      set W' : Submodule ℝ F := W ⊓ (ℝ ∙ v)ᗮ
      have hW'lt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        have hvW' : v ∈ W' := by rw [heq]; exact hv.1
        have h0 : ⟪v, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hvW'.2
        rw [real_inner_self_eq_norm_sq, hv1] at h0
        norm_num at h0
      have hW'n : Module.finrank ℝ W' ≤ n := by
        have := Submodule.finrank_lt_finrank_of_lt hW'lt
        omega
      have hW'inv : ∀ g : Kv, ∀ w ∈ W', g • w ∈ W' := by
        intro g w hw
        refine ⟨hWinv g w hw.1, ?_⟩
        show (g : K) • w ∈ (ℝ ∙ v)ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hgv : (g : K) • v = v := g.2
        change ⟪v, (g : K) • w⟫ = 0
        rw [← hgv, h.inner_smul_smul hadd]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw.2
      have hfin := ih Kv hKv (h.subgroup Kv) (fun g u w => hadd g u w) W' hW'n hW'inv
      refine (hfin.image (orbitTypeMap Kv.subtype)).subset ?_
      rintro _ ⟨w, ⟨hwW, hwA⟩, rfl⟩
      obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hwA
      set a := g⁻¹ • w with ha_def
      have haW : a ∈ W := hWinv _ w hwW
      have hle : stabilizer K a ≤ stabilizer K v := fun k hk =>
        (hA v).mem_stabilizer hg (by rw [show k • a = a from hk]; exact hg)
      set p := a - ⟪v, a⟫ • v
      have hpW' : p ∈ W' := by
        refine ⟨W.sub_mem haW (W.smul_mem _ hv.1), ?_⟩
        show p ∈ (ℝ ∙ v)ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]
        ring
      refine ⟨orbitTypeOf Kv p, ⟨p, hpW', rfl⟩, ?_⟩
      rw [show w = g • a by rw [ha_def, smul_inv_smul], orbitTypeOf_smul, orbitTypeOf,
        orbitTypeOf, stabilizer_eq_map_stabilizer_sub h hadd hle]
      rfl
    -- a finite subcover of the unit sphere of `W`
    have hopen : ∀ v : F, IsOpen ((univ : Set K) • A v) := fun v =>
      ((isSlice_iff (hA v).mem).1 (hA v)).2.1
    obtain ⟨t, ht⟩ := hSphc.elim_finite_subcover (fun v : Sph => (univ : Set K) • A v)
      (fun v => hopen v) fun v hv => mem_iUnion.2 ⟨⟨v, hv⟩, subset_saturation _ (hA v).mem⟩
    refine ((finite_singleton (OrbitType.mk (⊤ : Subgroup K))).union
      (t.finite_toSet.biUnion fun v _ => hloc v v.2)).subset ?_
    rintro _ ⟨w, hwW, rfl⟩
    by_cases hw : w = 0
    · left
      rw [hw, mem_singleton_iff, orbitTypeOf]
      congr 1
      ext k
      simp only [mem_stabilizer_iff, Subgroup.mem_top, iff_true]
      exact h.smul_zero k
    · right
      have hn : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hw)
      have hs : ‖w‖⁻¹ • w ∈ Sph := ⟨W.smul_mem _ hwW,
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])⟩
      obtain ⟨v, hvt, hsv⟩ := mem_iUnion₂.1 (ht hs)
      refine mem_iUnion₂.2 ⟨v, hvt, ⟨_, ⟨hs.1, hsv⟩, ?_⟩⟩
      rw [orbitTypeOf, orbitTypeOf, h.stabilizer_real_smul hn]

/-- **Finitely many orbit types for linear isometric actions.** A compact Lie group acting
continuously, linearly and isometrically on a finite-dimensional real inner product space has only
finitely many orbit types (Bredon, *Introduction to Compact Transformation Groups*, Exercise II.2
(p. 112)). -/
theorem finite_range_orbitTypeOf_of_isLinearIsometricAction {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] [MulAction K F] [ContinuousSMul K F]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (h : IsLinearIsometricAction K F)
    (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v) :
    (range (orbitTypeOf K : F → OrbitType K)).Finite := by
  rw [← image_univ, ← Submodule.top_coe (R := ℝ)]
  exact finite_image_orbitTypeOf_of_submodule _ K hK h hadd ⊤ le_rfl fun _ _ _ => trivial

/-- **Finitely many orbit types on the unit sphere.** A compact Lie group acting continuously,
linearly and isometrically on a finite-dimensional real inner product space has only finitely
many orbit types on the unit sphere. -/
theorem finite_range_orbitTypeOf_sphere {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [MulAction K F] [ContinuousSMul K F]
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (h : IsLinearIsometricAction K F)
    (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v) :
    (range (orbitTypeOf K : h.sphere → OrbitType K)).Finite := by
  refine (finite_range_orbitTypeOf_of_isLinearIsometricAction hK h hadd).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨s, by rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]⟩

end Finite

/-! ### The orthogonal representation on an invariant subspace -/

section SubspaceRep

variable {L F : Type*} [Group L] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MulAction L F] (h : IsLinearIsometricAction L F)
  (hadd : ∀ (g : L) (u v : F), g • (u + v) = g • u + g • v) (W : Submodule ℝ F)
  (hW : ∀ (g : L), ∀ w ∈ W, g • w ∈ W)

include h hadd hW

/-- The action of `g` on an invariant subspace `W`, as a linear isometric equivalence of `W`. -/
def subspaceIsometry (g : L) : W ≃ₗᵢ[ℝ] W where
  toFun w := ⟨g • (w : F), hW g w w.2⟩
  map_add' u v := Subtype.ext (hadd g u v)
  map_smul' r v := Subtype.ext (h.smul_real_smul g r v)
  invFun w := ⟨g⁻¹ • (w : F), hW g⁻¹ w w.2⟩
  left_inv w := Subtype.ext (inv_smul_smul g (w : F))
  right_inv w := Subtype.ext (smul_inv_smul g (w : F))
  norm_map' w := h.norm_smul_eq g w

/-- The action of `g` on an invariant subspace `W` in the coordinates of the standard orthonormal
basis of `W`. -/
def subspaceRepIsometry (g : L) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  ((stdOrthonormalBasis ℝ W).repr.symm.trans (subspaceIsometry h hadd W hW g)).trans
    (stdOrthonormalBasis ℝ W).repr

theorem subspaceRepIsometry_apply (g : L) (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :
    subspaceRepIsometry h hadd W hW g v = (stdOrthonormalBasis ℝ W).repr
      ⟨g • ((stdOrthonormalBasis ℝ W).repr.symm v : F),
        hW g _ ((stdOrthonormalBasis ℝ W).repr.symm v).2⟩ :=
  rfl

/-- The unitary operator of `ℝ^{dim W}` given by `subspaceRepIsometry`. -/
def subspaceRepUnitary (g : L) :
    unitary (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :=
  Unitary.linearIsometryEquiv.symm (subspaceRepIsometry h hadd W hW g)

theorem subspaceRepUnitary_apply (g : L) (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :
    (subspaceRepUnitary h hadd W hW g : _ →L[ℝ] _) v = subspaceRepIsometry h hadd W hW g v :=
  rfl

/-- **The orthogonal representation on an invariant subspace.** For a group acting linearly and
isometrically on `F` and an invariant subspace `W`, the homomorphism `L →* O(dim W)` given by the
matrices of the action on `W` in the standard orthonormal basis of `W`. -/
def subspaceRep : L →* Matrix.orthogonalGroup (Fin (Module.finrank ℝ W)) ℝ where
  toFun g := ⟨(Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ W)) (𝕜 := ℝ)).symm
      (subspaceRepUnitary h hadd W hW g),
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ W)) (𝕜 := ℝ)).symm
      (subspaceRepUnitary h hadd W hW g).2⟩
  map_one' := by
    refine Subtype.ext ((StarAlgEquiv.symm_apply_eq _).2 ?_)
    rw [Submonoid.coe_one, map_one]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [subspaceRepUnitary_apply, subspaceRepIsometry_apply]
    simp
  map_mul' g g' := by
    refine Subtype.ext ((StarAlgEquiv.symm_apply_eq _).2 ?_)
    rw [Submonoid.coe_mul, map_mul, StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.apply_symm_apply]
    refine ContinuousLinearMap.ext fun v => ?_
    show subspaceRepIsometry h hadd W hW (g * g') v =
      subspaceRepIsometry h hadd W hW g (subspaceRepIsometry h hadd W hW g' v)
    simp [subspaceRepIsometry_apply, mul_smul]

theorem orthogonalOp_subspaceRep (g : L) (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :
    orthogonalOp (subspaceRep h hadd W hW) g v = subspaceRepIsometry h hadd W hW g v := by
  rw [← subspaceRepUnitary_apply]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ]
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) => A v) (StarAlgEquiv.apply_symm_apply _ _)

/-- The orthogonal representation on an invariant subspace is continuous for a continuous
action. -/
theorem continuous_subspaceRep [TopologicalSpace L] [ContinuousSMul L F] :
    Continuous (subspaceRep h hadd W hW) := by
  have hc : Continuous fun g => ((subspaceRepUnitary h hadd W hW g :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))) := by
    refine continuous_clm_apply.2 fun v => ?_
    simp_rw [subspaceRepUnitary_apply, subspaceRepIsometry_apply]
    exact (stdOrthonormalBasis ℝ W).repr.continuous.comp
      ((continuous_id.smul continuous_const).subtype_mk _)
  refine Continuous.subtype_mk ?_ _
  exact (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ W))
      (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap).comp
      hc

end SubspaceRep

/-! ### Linear slices of a given dimension -/

section LinearSliceDim

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [TopologicalSpace X]

/-- **Linear slice of dimension `m`.** A slice `S` at `x` with a continuous orthogonal
representation `ρ : G_x →* O(m)` and a homeomorphism `e : S ≃ₜ ℝᵐ` carrying the action of `G_x`
on `S` to `ρ`: a linear slice (`IsLinearSlice`) with the dimension `m` of the representation
fixed. -/
def IsLinearSliceOfDim (x : X) (S : Set X) (m : ℕ) : Prop :=
  IsSlice G x S ∧ ∃ (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m)), Continuous ρ ∧
    ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X)

variable {G}

/-- A linear slice is a linear slice of some dimension. -/
theorem isLinearSlice_iff_exists_isLinearSliceOfDim {x : X} {S : Set X} :
    IsLinearSlice G x S ↔ ∃ m, IsLinearSliceOfDim G x S m :=
  ⟨fun ⟨hS, m, ρ, e, hρ, he⟩ => ⟨m, hS, ρ, e, hρ, he⟩,
    fun ⟨m, hS, ρ, e, hρ, he⟩ => ⟨hS, m, ρ, e, hρ, he⟩⟩

theorem IsLinearSliceOfDim.isLinearSlice {x : X} {S : Set X} {m : ℕ}
    (h : IsLinearSliceOfDim G x S m) : IsLinearSlice G x S :=
  isLinearSlice_iff_exists_isLinearSliceOfDim.2 ⟨m, h⟩

end LinearSliceDim

/-! ### Slices in invariant subspaces -/

section SubSlice

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X] [T1Space X]

/-- **Slices in an invariant subspace.** If `S` is a slice at a point `x` of an invariant subspace
`Y ⊆ X`, then `S ∩ Y` is a slice at `x` for the `G`-space `Y`. -/
theorem IsSlice.preimage_subMulAction (Y : SubMulAction G X) {x : Y} {S : Set X}
    (hS : IsSlice G (x : X) S) : IsSlice G x (Subtype.val ⁻¹' S : Set Y) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hS.mem).1 hS
  have hstab : stabilizer G x = stabilizer G (x : X) := SubMulAction.stabilizer_of_subMul x
  have hsat : (univ : Set G) • (Subtype.val ⁻¹' S : Set Y) =
      Subtype.val ⁻¹' ((univ : Set G) • S) := by
    ext y
    simp only [mem_preimage, mem_univ_smul_iff, SubMulAction.val_smul]
  refine (isSlice_iff (G := G) (show x ∈ (Subtype.val ⁻¹' S : Set Y) from hS.mem)).2
    ⟨fun y hy hcl => ?_, ?_, ?_, ?_⟩
  · rw [hsat] at hy
    exact h1 _ hy (continuous_subtype_val.closure_preimage_subset S hcl)
  · rw [hsat]
    exact h2.preimage continuous_subtype_val
  · intro g hg s hs
    rw [hstab] at hg
    exact h3 g hg _ hs
  · intro g s hs hgs
    rw [hstab]
    exact h4 g _ hs hgs

end SubSlice

/-! ### The central projection of the unit sphere -/

section Gnomonic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The central projection chart `w ↦ (s₀ + w)/‖s₀ + w‖` of the unit sphere at `s₀`, defined on
the orthogonal complement of `s₀`. -/
def sphereChart (s₀ w : F) : F := ‖s₀ + w‖⁻¹ • (s₀ + w)

/-- The inverse `s ↦ (s - ⟪s₀, s⟫ s₀)/⟪s₀, s⟫` of the central projection chart at `s₀`. -/
def sphereChartInv (s₀ s : F) : F := ⟪s₀, s⟫⁻¹ • (s - ⟪s₀, s⟫ • s₀)

variable {s₀ : F}

theorem inner_add_eq_one (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) : ⟪s₀, s₀ + w⟫ = 1 := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, hs₀, hw]
  norm_num

theorem add_ne_zero_of_inner_eq_zero (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) :
    s₀ + w ≠ 0 := fun h0 => by
  have := inner_add_eq_one hs₀ hw
  rw [h0, inner_zero_right] at this
  exact zero_ne_one this

theorem norm_sphereChart (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) :
    ‖sphereChart s₀ w‖ = 1 := by
  rw [sphereChart, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (add_ne_zero_of_inner_eq_zero hs₀ hw))]

theorem inner_sphereChart (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) :
    ⟪s₀, sphereChart s₀ w⟫ = ‖s₀ + w‖⁻¹ := by
  rw [sphereChart, real_inner_smul_right, inner_add_eq_one hs₀ hw, mul_one]

theorem inner_sphereChart_pos (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) :
    0 < ⟪s₀, sphereChart s₀ w⟫ := by
  rw [inner_sphereChart hs₀ hw]
  exact inv_pos.2 (norm_pos_iff.2 (add_ne_zero_of_inner_eq_zero hs₀ hw))

theorem sphereChart_zero (hs₀ : ‖s₀‖ = 1) : sphereChart s₀ 0 = s₀ := by
  rw [sphereChart, add_zero, hs₀, inv_one, one_smul]

theorem inner_sphereChartInv (hs₀ : ‖s₀‖ = 1) (s : F) : ⟪s₀, sphereChartInv s₀ s⟫ = 0 := by
  rw [sphereChartInv, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hs₀]
  ring

theorem sphereChartInv_self (hs₀ : ‖s₀‖ = 1) : sphereChartInv s₀ s₀ = 0 := by
  rw [sphereChartInv, real_inner_self_eq_norm_sq, hs₀, one_pow, one_smul, sub_self, smul_zero]

theorem sphereChartInv_sphereChart (hs₀ : ‖s₀‖ = 1) {w : F} (hw : ⟪s₀, w⟫ = 0) :
    sphereChartInv s₀ (sphereChart s₀ w) = w := by
  have hc : ‖s₀ + w‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.2 (add_ne_zero_of_inner_eq_zero hs₀ hw))
  rw [sphereChartInv, inner_sphereChart hs₀ hw, sphereChart, ← smul_sub, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem sphereChart_sphereChartInv {s : F} (hs : ‖s‖ = 1)
    (ht : 0 < ⟪s₀, s⟫) : sphereChart s₀ (sphereChartInv s₀ s) = s := by
  have heq : s₀ + sphereChartInv s₀ s = ⟪s₀, s⟫⁻¹ • s := by
    rw [sphereChartInv, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      add_sub_cancel]
  rw [sphereChart, heq, norm_smul, hs, mul_one, norm_inv, Real.norm_of_nonneg ht.le, inv_inv,
    smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

theorem continuousOn_sphereChartInv (s₀ : F) :
    ContinuousOn (sphereChartInv s₀) {s | ⟪s₀, s⟫ ≠ 0} :=
  ((continuous_const.inner continuous_id).continuousOn.inv₀ fun _ hs => hs).smul
    (continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)).continuousOn

theorem continuousOn_sphereChart (s₀ : F) : ContinuousOn (sphereChart s₀) {w | s₀ + w ≠ 0} :=
  ((continuous_const.add continuous_id).norm.continuousOn.inv₀ fun _ hw =>
    norm_ne_zero_iff.2 hw).smul (continuous_const.add continuous_id).continuousOn

variable {K : Type*} [Group K] [MulAction K F] (h : IsLinearIsometricAction K F)
  (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v)

include h hadd

theorem sphereChart_smul {g : K} (hg : g • s₀ = s₀) (w : F) :
    sphereChart s₀ (g • w) = g • sphereChart s₀ w := by
  have hn : ‖s₀ + g • w‖ = ‖s₀ + w‖ := by
    conv_lhs => rw [← hg]
    rw [← hadd, h.norm_smul_eq]
  rw [sphereChart, sphereChart, h.smul_real_smul, hadd, hg, hn]

theorem sphereChartInv_smul {g : K} (hg : g • s₀ = s₀) (s : F) :
    sphereChartInv s₀ (g • s) = g • sphereChartInv s₀ s := by
  have ht : ⟪s₀, g • s⟫ = ⟪s₀, s⟫ := by
    conv_lhs => rw [← hg]
    exact h.inner_smul_smul hadd g s₀ s
  rw [sphereChartInv, sphereChartInv, ht, h.smul_real_smul, h.smul_sub_smul hadd, hg]

end Gnomonic

/-! ### Orthogonal actions on `ℝⁿ` -/

section Orthogonal

variable {n : ℕ} {G : Type*} [Group G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The action of an orthogonal representation is linear and isometric. -/
theorem isLinearIsometricAction_orthogonalMulAction :
    letI := orthogonalMulAction ρ
    IsLinearIsometricAction G (EuclideanSpace ℝ (Fin n)) :=
  letI := orthogonalMulAction ρ
  ⟨fun g r v => by
    rw [orthogonalMulAction_smul, orthogonalMulAction_smul, map_smul],
   fun g v => by
    rw [orthogonalMulAction_smul]
    exact ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g) v⟩

/-- The action of an orthogonal representation is additive. -/
theorem orthogonalMulAction_smul_add (g : G) (u v : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    g • (u + v) = g • u + g • v := by
  simp only [orthogonalMulAction_smul, map_add]

variable [TopologicalSpace G] [CompactSpace G]

/-- **Orthogonal actions have finitely many orbit types.** An orthogonal action of a compact Lie
group on `ℝⁿ` has only finitely many orbit types (Bredon, *Introduction to Compact Transformation
Groups*, Exercise II.2 (p. 112)). -/
theorem finite_range_orbitTypeOf_orthogonalMulAction
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    (range (orbitTypeOf G : EuclideanSpace ℝ (Fin n) → OrbitType G)).Finite :=
  letI := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  finite_range_orbitTypeOf_of_isLinearIsometricAction hG
    (isLinearIsometricAction_orthogonalMulAction ρ) (orthogonalMulAction_smul_add ρ)

/-- **Orthogonal actions on spheres have finitely many orbit types.** An orthogonal action of a
compact Lie group on `ℝⁿ` has only finitely many orbit types on the unit sphere (Bredon,
*Introduction to Compact Transformation Groups*, Exercise II.2 (p. 112)). -/
theorem finite_range_orbitTypeOf_orthogonalMulAction_sphere
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    (range (orbitTypeOf G :
      (isLinearIsometricAction_orthogonalMulAction ρ).sphere → OrbitType G)).Finite :=
  letI := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  finite_range_orbitTypeOf_sphere hG
    (isLinearIsometricAction_orthogonalMulAction ρ) (orthogonalMulAction_smul_add ρ)

end Orthogonal


/-! ### Linear slices on the unit sphere -/

section SphereSlice

variable {K F : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MulAction K F]
  [ContinuousSMul K F] (h : IsLinearIsometricAction K F)
  (hadd : ∀ (g : K) (u v : F), g • (u + v) = g • u + g • v)

include hadd in
/-- **Linear slices on the unit sphere.** Let `K` act linearly and isometrically on `F`, let `s₀`
be a point of the unit sphere `S(F)` and let `N` be a `K_{s₀}`-invariant subspace through `s₀`
such that `N ∩ B(s₀, ε)` is a slice at `s₀` for `K` on `F`. Then `s₀` has a linear slice in
`S(F)` of dimension `dim (N ∩ s₀^⊥)`: a neighbourhood of `s₀` in `S(F) ∩ N`, mapped to a ball of
`N ∩ s₀^⊥` by the central projection. -/
theorem exists_isLinearSliceOfDim_sphere (s₀ : h.sphere) (N : Submodule ℝ F)
    (hs₀N : (s₀ : F) ∈ N) (hN : ∀ g ∈ stabilizer K (s₀ : F), ∀ w ∈ N, g • w ∈ N) {ε : ℝ}
    (hslice : IsSlice K (s₀ : F) ((N : Set F) ∩ Metric.ball (s₀ : F) ε)) :
    ∃ S : Set h.sphere,
      IsLinearSliceOfDim K s₀ S (Module.finrank ℝ ↥(N ⊓ (ℝ ∙ (s₀ : F))ᗮ)) := by
  set W := N ⊓ (ℝ ∙ (s₀ : F))ᗮ with hWdef
  have hs₀ : ‖(s₀ : F)‖ = 1 := h.norm_coe_sphere s₀
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hslice.mem.2
  have hstab : stabilizer K s₀ = stabilizer K (s₀ : F) := SubMulAction.stabilizer_of_subMul s₀
  have hL : ∀ g : stabilizer K s₀, (g : K) • (s₀ : F) = s₀ := fun g => congrArg Subtype.val g.2
  have horth : ∀ w ∈ W, ⟪(s₀ : F), w⟫ = 0 := fun w hw =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw.2
  have hWinv : ∀ g : stabilizer K s₀, ∀ w ∈ W, g • w ∈ W := by
    intro g w hw
    refine ⟨hN g (hstab ▸ g.2) w hw.1, ?_⟩
    show (g : K) • w ∈ (ℝ ∙ (s₀ : F))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    conv_lhs => rw [← hL g]
    rw [h.inner_smul_smul hadd]
    exact horth w hw
  let ρ := subspaceRep (h.subgroup (stabilizer K s₀)) (fun g => hadd g) W hWinv
  let ι := (stdOrthonormalBasis ℝ W).repr
  have hT₀ := hslice.preimage_subMulAction h.sphere (x := s₀)
  -- the radius of the ball in `N ∩ s₀^⊥`
  obtain ⟨R, hR, hRε⟩ : ∃ R > 0, ∀ w : F, ‖w‖ < R →
      dist (sphereChart (s₀ : F) w) (s₀ : F) < ε := by
    have hc : ContinuousAt (sphereChart (s₀ : F)) 0 :=
      (continuousOn_sphereChart (s₀ : F)).continuousAt (IsOpen.mem_nhds
        (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const)
        (show (s₀ : F) + 0 ≠ 0 by
          rw [add_zero, ← norm_ne_zero_iff, hs₀]
          exact one_ne_zero))
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have := hδε (x := w) (by rwa [dist_zero_right])
    rwa [sphereChart_zero hs₀] at this
  -- the open set `O` of points `s` with `⟪s₀, s⟫ > 0` and central projection in the ball
  set O' : Set F := {x | 0 < ⟪(s₀ : F), x⟫ ∧ ‖sphereChartInv (s₀ : F) x‖ < R} with hO'def
  have hO' : IsOpen O' := by
    have h1 : IsOpen {x : F | 0 < ⟪(s₀ : F), x⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have := ((continuousOn_sphereChartInv (s₀ : F)).mono (t := {x : F | 0 < ⟪(s₀ : F), x⟫})
      fun x hx => ne_of_gt hx).isOpen_inter_preimage h1
      (Metric.isOpen_ball (x := (0 : F)) (ε := R))
    convert this using 1
    ext x
    simp only [hO'def, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  have hOinv : ∀ g ∈ stabilizer K s₀, ∀ s ∈ (Subtype.val ⁻¹' O' : Set h.sphere),
      g • s ∈ (Subtype.val ⁻¹' O' : Set h.sphere) := by
    intro g hg s hs
    have hg' : g • (s₀ : F) = s₀ := hL ⟨g, hg⟩
    have ht : ⟪(s₀ : F), g • (s : F)⟫ = ⟪(s₀ : F), s⟫ := by
      conv_lhs => rw [← hg']
      exact h.inner_smul_smul hadd g _ _
    refine ⟨?_, ?_⟩
    · rw [SubMulAction.val_smul, ht]
      exact hs.1
    · rw [SubMulAction.val_smul, sphereChartInv_smul h hadd hg', h.norm_smul_eq]
      exact hs.2
  have hs₀O : s₀ ∈ (Subtype.val ⁻¹' O' : Set h.sphere) := by
    refine ⟨?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq, hs₀]
      norm_num
    · rw [sphereChartInv_self hs₀, norm_zero]
      exact hR
  have hT := hT₀.inter_isOpen (hO'.preimage continuous_subtype_val) hs₀O hOinv
  set T : Set h.sphere := Subtype.val ⁻¹' ((N : Set F) ∩ Metric.ball (s₀ : F) ε) ∩
    Subtype.val ⁻¹' O' with hTdef
  -- points of `T` and their central projections
  have hmemW : ∀ s : T, sphereChartInv (s₀ : F) ((s : h.sphere) : F) ∈ W := fun s =>
    ⟨N.smul_mem _ (N.sub_mem s.2.1.1 (N.smul_mem _ hs₀N)),
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_sphereChartInv hs₀ _)⟩
  have hchart : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) R,
      sphereChart (s₀ : F) (ι.symm x : F) ∈ h.sphere ∧
        ∀ hx : sphereChart (s₀ : F) (ι.symm x : F) ∈ h.sphere,
          (⟨_, hx⟩ : h.sphere) ∈ T := by
    intro x
    have hw := horth _ (ι.symm x).2
    have hnorm : ‖(ι.symm x : F)‖ < R := by
      change ‖ι.symm x‖ < R
      rw [LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff]
      exact x.2
    refine ⟨h.mem_sphere_iff.2 (norm_sphereChart hs₀ hw), fun hx => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact N.smul_mem _ (N.add_mem hs₀N (ι.symm x).2.1)
    · exact hRε _ hnorm
    · exact inner_sphereChart_pos hs₀ hw
    · change ‖sphereChartInv (s₀ : F) (sphereChart (s₀ : F) (ι.symm x : F))‖ < R
      rw [sphereChartInv_sphereChart hs₀ hw]
      exact hnorm
  let e₁ : T ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) R :=
    { toFun := fun s => ⟨ι ⟨_, hmemW s⟩, by
        rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
        exact s.2.2.2⟩
      invFun := fun x => ⟨⟨_, (hchart x).1⟩, (hchart x).2 _⟩
      left_inv := fun s => by
        refine Subtype.ext (Subtype.ext ?_)
        change sphereChart (s₀ : F) (ι.symm (ι ⟨_, hmemW s⟩) : F) = _
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact sphereChart_sphereChartInv (h.norm_coe_sphere _) s.2.2.1
      right_inv := fun x => by
        refine Subtype.ext ?_
        change ι ⟨sphereChartInv (s₀ : F) (sphereChart (s₀ : F) (ι.symm x : F)), _⟩ = x
        have : (⟨sphereChartInv (s₀ : F) (sphereChart (s₀ : F) (ι.symm x : F)),
            hmemW ⟨⟨_, (hchart x).1⟩, (hchart x).2 _⟩⟩ : W) = ι.symm x :=
          Subtype.ext (sphereChartInv_sphereChart hs₀ (horth _ (ι.symm x).2))
        rw [this, LinearIsometryEquiv.apply_symm_apply]
      continuous_toFun := by
        have hc : Continuous fun s : T => sphereChartInv (s₀ : F) ((s : h.sphere) : F) :=
          (continuousOn_sphereChartInv (s₀ : F)).comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun s => s.2.2.1.ne'
        exact (ι.continuous.comp (hc.subtype_mk _)).subtype_mk _
      continuous_invFun := by
        have hc : Continuous fun x : Metric.ball
            (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) R =>
              sphereChart (s₀ : F) (ι.symm x : F) :=
          (continuousOn_sphereChart (s₀ : F)).comp_continuous
            ((continuous_subtype_val.comp ι.symm.continuous).comp continuous_subtype_val)
            fun x => add_ne_zero_of_inner_eq_zero hs₀ (horth _ (ι.symm x).2)
        exact (hc.subtype_mk _).subtype_mk _ }
  let scaled : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) 1 ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) R :=
    (Homeomorph.smulOfNeZero R hR.ne').subtype fun x => by
      simp only [mem_ball_zero_iff, Homeomorph.smulOfNeZero_apply, norm_smul,
        Real.norm_of_nonneg hR.le]
      exact (mul_lt_iff_lt_one_right hR).symm
  let e : T ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    e₁.trans (Homeomorph.unitBall.trans scaled).symm
  have he : ∀ v, (((e.symm v : T) : h.sphere) : F) =
      sphereChart (s₀ : F) (ι.symm (ballMap R v) : F) := fun v => rfl
  refine ⟨T, hT, ρ, e, continuous_subspaceRep _ _ _ _, fun g v => ?_⟩
  apply Subtype.ext
  rw [SubMulAction.val_smul, he, he]
  have hb : ballMap R (orthogonalOp ρ g v) =
      subspaceRepIsometry (h.subgroup (stabilizer K s₀)) (fun g => hadd g) W hWinv g
        (ballMap R v) := by
    rw [← orthogonalOp_subspaceRep]
    let _ := orthogonalMulAction ρ
    exact (isLinearIsometricAction_orthogonalMulAction ρ).ballMap_smul R g v
  have hι : (ι.symm (ballMap R (orthogonalOp ρ g v)) : F) =
      (g : K) • (ι.symm (ballMap R v) : F) := by
    rw [hb, subspaceRepIsometry_apply]
    exact congrArg Subtype.val (LinearIsometryEquiv.symm_apply_apply _ _)
  rw [hι, sphereChart_smul h hadd (hL g)]

end SphereSlice

/-! ### The unit sphere of an orthogonal representation -/

section OrthogonalSphere

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- **Linear slices on the unit sphere of an orthogonal representation.** For an orthogonal
action of a compact Lie group on `ℝⁿ`, every point of the unit sphere `S^{n-1}` has a linear slice
in `S^{n-1}` of dimension less than `n` (Bredon, *Introduction to Compact Transformation Groups*,
p. 171). -/
theorem exists_isLinearSliceOfDim_orthogonalSphere
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere,
      ∃ (S : Set (isLinearIsometricAction_orthogonalMulAction ρ).sphere) (k : ℕ),
        k < n ∧ IsLinearSliceOfDim G s S k := by
  let _ := orthogonalMulAction ρ
  intro s
  have := hG.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  have hs : ‖(s : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    (isLinearIsometricAction_orthogonalMulAction ρ).norm_coe_sphere s
  obtain ⟨ε₀, hε₀, hsl⟩ := exists_isSlice_orthogonalNormalBall (𝓡 d) ρ hρ
    (s : EuclideanSpace ℝ (Fin n))
  obtain ⟨S, hS⟩ := exists_isLinearSliceOfDim_sphere
    (isLinearIsometricAction_orthogonalMulAction ρ) (orthogonalMulAction_smul_add ρ) s
    (orthogonalNormal (𝓡 d) ρ (s : EuclideanSpace ℝ (Fin n)))
    (mem_orthogonalNormal_self (𝓡 d) ρ hρ _) (smul_mem_orthogonalNormal (𝓡 d) ρ hρ _)
    (hsl ε₀ hε₀ le_rfl)
  refine ⟨S, _, ?_, hS⟩
  have hne : orthogonalNormal (𝓡 d) ρ (s : EuclideanSpace ℝ (Fin n)) ⊓
      (ℝ ∙ (s : EuclideanSpace ℝ (Fin n)))ᗮ ≠ ⊤ := by
    intro htop
    have hmem : (s : EuclideanSpace ℝ (Fin n)) ∈ orthogonalNormal (𝓡 d) ρ
        (s : EuclideanSpace ℝ (Fin n)) ⊓ (ℝ ∙ (s : EuclideanSpace ℝ (Fin n)))ᗮ := by
      rw [htop]
      exact Submodule.mem_top
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem.2
    rw [real_inner_self_eq_norm_sq, hs] at h0
    norm_num at h0
  have := Submodule.finrank_lt hne
  rwa [finrank_euclideanSpace_fin] at this

/-- **The unit sphere of an orthogonal representation is locally smooth.** For an orthogonal
action of a compact Lie group on `ℝⁿ`, the action on the unit sphere `S^{n-1}` is locally smooth
(Bredon, *Introduction to Compact Transformation Groups*, p. 171). -/
theorem isLocallySmooth_orthogonalSphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    IsLocallySmooth G (isLinearIsometricAction_orthogonalMulAction ρ).sphere := fun s =>
  let _ := orthogonalMulAction ρ
  let ⟨S, _, _, hS⟩ := exists_isLinearSliceOfDim_orthogonalSphere ρ hG hρ s
  ⟨S, hS.isLinearSlice⟩

end OrthogonalSphere

end TopComb
