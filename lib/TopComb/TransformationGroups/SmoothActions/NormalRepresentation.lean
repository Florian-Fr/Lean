module

public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
public import TopComb.TransformationGroups.SmoothActions.Strata

/-!
# Normal representations

Let the compact Lie group `G` act smoothly on `M`. The slice representation at `x` is the
representation of `G_x` on `S_x = T_x M / T_x(G x)` (`Manifold.OrbitNormalSpace`). Let `F_x` be the
subspace of the vectors of `S_x` that are fixed by `G_x`. The representation of `G_x` on
`V_x = S_x / F_x` is called the *normal representation* at `x` (T. tom Dieck, *Transformation
Groups*, p. 70).

* `NormalQuotient L V`: the representation `V / V^L` of `L`;
* `IsConjugatePair H V K W`: the pairs `(H, V)` and `(K, W)` of a subgroup of `G` and a
  representation of it are equivalent, that is, there are `a ∈ G` and a linear isomorphism
  `L : V → W` with `a⁻¹ H a = K` and `L(h v) = (a⁻¹ h a) L(v)`; this is an equivalence relation, and
  it passes to the quotients `V / V^H` (`IsConjugatePair.normalQuotient`);
* `NormalRepresentation I IM G x`: the normal representation at `x`;
* `isConjugatePair_orbitNormalSpace_smul`, `isConjugatePair_normalRepresentation_smul`: the
  differential of the translation by `g` identifies the pairs at `x` and `g x`;
* `IsSmoothTube.isConjugatePair_orbitNormalSpace`: in a smooth tube `φ : G ×_H V → M` the slice
  representation at `φ[e, 0]` is `V`;
* `fixedProjection ρ`: the projection of an orthogonal representation onto its fixed vectors, and
  `fixedVectorSubspace_normalQuotient_orthogonal`: `V / V^L` has no fixed vectors other than `0`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The quotient by the fixed vectors -/

section Quotients

variable (L V : Type*) [Group L] [AddCommGroup V] [Module ℝ V] [DistribMulAction L V]
  [SMulCommClass L ℝ V]

/-- The quotient `V / V^L` of a representation `V` of `L` by the subspace of the fixed vectors. -/
def NormalQuotient : Type _ :=
  V ⧸ fixedVectorSubspace L V

/-- The quotient `V / V^L` is an abelian group. -/
instance : AddCommGroup (NormalQuotient L V) :=
  inferInstanceAs (AddCommGroup (V ⧸ fixedVectorSubspace L V))

/-- The quotient `V / V^L` is a real vector space. -/
instance : Module ℝ (NormalQuotient L V) :=
  inferInstanceAs (Module ℝ (V ⧸ fixedVectorSubspace L V))

/-- The quotient `V / V^L` is finite-dimensional if `V` is. -/
instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (NormalQuotient L V) :=
  inferInstanceAs (FiniteDimensional ℝ (V ⧸ fixedVectorSubspace L V))

/-- The quotient topology on `V / V^L`. -/
instance [TopologicalSpace V] : TopologicalSpace (NormalQuotient L V) :=
  inferInstanceAs (TopologicalSpace (V ⧸ fixedVectorSubspace L V))

/-- The quotient `V / V^L` is a topological group. -/
instance [TopologicalSpace V] [IsTopologicalAddGroup V] :
    IsTopologicalAddGroup (NormalQuotient L V) :=
  inferInstanceAs (IsTopologicalAddGroup (V ⧸ fixedVectorSubspace L V))

/-- The quotient map `V → V / V^L`. -/
def mkNormalQuotient : V →ₗ[ℝ] NormalQuotient L V :=
  (fixedVectorSubspace L V).mkQ

/-- The quotient map `V → V / V^L` is surjective. -/
theorem mkNormalQuotient_surjective : Surjective (mkNormalQuotient L V) :=
  (fixedVectorSubspace L V).mkQ_surjective

variable {L V} in
/-- The kernel of `V → V / V^L` is `V^L`. -/
theorem mkNormalQuotient_eq_zero_iff {v : V} :
    mkNormalQuotient L V v = 0 ↔ v ∈ fixedVectorSubspace L V :=
  Submodule.Quotient.mk_eq_zero _

/-- The group `L` acts on `V / V^L`. -/
instance : DistribMulAction L (NormalQuotient L V) where
  smul h := (fixedVectorSubspace L V).mapQ (fixedVectorSubspace L V) (DistribSMul.toLinearMap ℝ V h)
    fun v hv ↦ by
      change h • v ∈ fixedVectorSubspace L V
      rwa [hv h]
  one_smul u := by
    obtain ⟨v, rfl⟩ := mkNormalQuotient_surjective L V u
    exact congrArg (mkNormalQuotient L V) (one_smul L v)
  mul_smul g h u := by
    obtain ⟨v, rfl⟩ := mkNormalQuotient_surjective L V u
    exact congrArg (mkNormalQuotient L V) (mul_smul g h v)
  smul_zero h := map_zero ((fixedVectorSubspace L V).mapQ (fixedVectorSubspace L V) _ _)
  smul_add h := map_add ((fixedVectorSubspace L V).mapQ (fixedVectorSubspace L V) _ _)

/-- The quotient map `V → V / V^L` is equivariant. -/
theorem smul_mkNormalQuotient (h : L) (v : V) :
    h • mkNormalQuotient L V v = mkNormalQuotient L V (h • v) :=
  rfl

/-- The action of `L` on `V / V^L` is linear. -/
instance : SMulCommClass L ℝ (NormalQuotient L V) where
  smul_comm h c u := by
    obtain ⟨v, rfl⟩ := mkNormalQuotient_surjective L V u
    rw [← _root_.map_smul, smul_mkNormalQuotient, smul_mkNormalQuotient, ← _root_.map_smul,
      smul_comm]

/-- The dimensions of `V / V^L` and `V^L` add up to the dimension of `V`. -/
theorem finrank_normalQuotient_add [FiniteDimensional ℝ V] :
    finrank ℝ (NormalQuotient L V) + finrank ℝ (fixedVectorSubspace L V) = finrank ℝ V :=
  (fixedVectorSubspace L V).finrank_quotient_add_finrank

section Topology

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The quotient map `V → V / V^L` is open. -/
theorem isOpenQuotientMap_mkNormalQuotient : IsOpenQuotientMap (mkNormalQuotient L V) :=
  (fixedVectorSubspace L V).isOpenQuotientMap_mkQL

/-- The quotient `V / V^L` is a topological vector space. -/
instance [ContinuousSMul ℝ V] : ContinuousSMul ℝ (NormalQuotient L V) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_mkNormalQuotient L V)).isQuotientMap.continuous_iff]
    exact ((isOpenQuotientMap_mkNormalQuotient L V).continuous.comp continuous_smul).congr
      fun p ↦ map_smul (mkNormalQuotient L V) p.1 p.2

/-- The action of `L` on `V / V^L` is continuous. -/
instance [TopologicalSpace L] [ContinuousSMul L V] : ContinuousSMul L (NormalQuotient L V) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_mkNormalQuotient L V)).isQuotientMap.continuous_iff]
    exact ((isOpenQuotientMap_mkNormalQuotient L V).continuous.comp continuous_smul).congr
      fun p ↦ (smul_mkNormalQuotient L V p.1 p.2).symm

/-- The quotient `V / V^L` is a Hausdorff space. -/
instance [ContinuousConstSMul L V] [T2Space V] : T2Space (NormalQuotient L V) := by
  have hcl : IsClosed (fixedVectorSubspace L V : Set V) := by
    have h : (fixedVectorSubspace L V : Set V) = ⋂ g : L, {v : V | g • v = v} := by
      ext v
      simp
    rw [h]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id
  have := hcl
  exact inferInstanceAs (T2Space (V ⧸ fixedVectorSubspace L V))

end Topology

end Quotients

/-! ### Conjugate pairs -/

section Pairs

variable {G : Type*} [Group G]

/-- Two pairs `(H, V)` and `(K, W)` of a subgroup of `G` and a representation of it are equivalent
if there are `a ∈ G` and a linear isomorphism `L : V → W` with `a⁻¹ H a = K` and
`L(h v) = (a⁻¹ h a) L(v)` for `h ∈ H` and `v ∈ V` (T. tom Dieck, *Transformation Groups*,
p. 70). -/
def IsConjugatePair (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module ℝ V]
    [DistribMulAction H V] (K : Subgroup G) (W : Type*) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] : Prop :=
  ∃ (a : G) (h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K) (L : V ≃ₗ[ℝ] W),
    ∀ (k : H) (v : V), L (k • v) = (⟨a⁻¹ * k * a, (h k).1 k.2⟩ : K) • L v

variable {H : Subgroup G} {V : Type*} [AddCommGroup V] [Module ℝ V] [DistribMulAction H V]
  {K : Subgroup G} {W : Type*} [AddCommGroup W] [Module ℝ W] [DistribMulAction K W]
  {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U] [DistribMulAction P U]

/-- Isomorphic representations of `H` define equivalent pairs. -/
theorem isConjugatePair_of_equiv {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    [DistribMulAction H V'] (e : V ≃ₗ[ℝ] V') (he : ∀ (h : H) (v : V), e (h • v) = h • e v) :
    IsConjugatePair H V H V' :=
  ⟨1, fun g ↦ by simp, e, fun k v ↦ (he k v).trans
    (congrArg (· • e v) (Subtype.ext (by simp)))⟩

namespace IsConjugatePair

/-- The equivalence of pairs is symmetric. -/
theorem symm (h : IsConjugatePair H V K W) : IsConjugatePair K W H V := by
  obtain ⟨a, ha, L, hL⟩ := h
  have ha' : ∀ g : G, g ∈ K ↔ a⁻¹⁻¹ * g * a⁻¹ ∈ H := fun g ↦ by
    rw [ha]
    simp [mul_assoc]
  refine ⟨a⁻¹, ha', L.symm, fun k w ↦ L.injective ?_⟩
  rw [hL, L.apply_symm_apply, L.apply_symm_apply]
  exact congrArg (· • w) (Subtype.ext (by group))

/-- The equivalence of pairs is transitive. -/
theorem trans (h : IsConjugatePair H V K W) (h' : IsConjugatePair K W P U) :
    IsConjugatePair H V P U := by
  obtain ⟨a, ha, L, hL⟩ := h
  obtain ⟨b, hb, L', hL'⟩ := h'
  refine ⟨a * b, fun g ↦ ?_, L.trans L', fun k v ↦ ?_⟩
  · rw [ha, hb]
    simp [mul_assoc]
  · change L' (L (k • v)) = _ • L' (L v)
    rw [hL, hL']
    exact congrArg (· • L' (L v)) (Subtype.ext (by simp [mul_assoc]))

/-- The dimensions of the representations of equivalent pairs agree. -/
theorem finrank_eq (h : IsConjugatePair H V K W) : finrank ℝ V = finrank ℝ W := by
  obtain ⟨-, -, L, -⟩ := h
  exact L.finrank_eq

/-- If `V` has no fixed vectors other than `0`, then neither has `W` for an equivalent pair
`(K, W)`. -/
theorem fixedVectorSubspace_eq_bot [SMulCommClass H ℝ V] [SMulCommClass K ℝ W]
    (h : IsConjugatePair H V K W) (hV : fixedVectorSubspace H V = ⊥) :
    fixedVectorSubspace K W = ⊥ := by
  obtain ⟨a, ha, L, hL⟩ := h
  refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
  have h1 : L.symm w ∈ fixedVectorSubspace H V := fun h ↦ L.injective (by
    rw [hL, L.apply_symm_apply]
    exact hw _)
  rw [hV, Submodule.mem_bot] at h1
  exact L.symm.map_eq_zero_iff.1 h1

/-- Equivalent pairs `(H, V)` and `(K, W)` have equivalent quotients `V / V^H` and `W / W^K`. -/
theorem normalQuotient [SMulCommClass H ℝ V] [SMulCommClass K ℝ W]
    (h : IsConjugatePair H V K W) :
    IsConjugatePair H (NormalQuotient H V) K (NormalQuotient K W) := by
  obtain ⟨a, ha, L, hL⟩ := h
  have hmap : (fixedVectorSubspace H V).map (L : V →ₗ[ℝ] W) = fixedVectorSubspace K W := by
    ext w
    refine (Submodule.mem_map_equiv (fixedVectorSubspace H V) (e := L)).trans
      ⟨fun hw k ↦ ?_, fun hw h ↦ L.injective ?_⟩
    · have hk : a * k * a⁻¹ ∈ H := (ha _).2 (by simp [mul_assoc])
      have h1 := congrArg L (hw ⟨_, hk⟩)
      rw [hL, L.apply_symm_apply] at h1
      exact (congrArg (· • w) (Subtype.ext (by simp [mul_assoc]))).trans h1
    · rw [hL, L.apply_symm_apply]
      exact hw _
  refine ⟨a, ha, Submodule.Quotient.equiv _ _ L hmap, fun k u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := mkNormalQuotient_surjective H V u
  exact congrArg (mkNormalQuotient K W) (hL k v)

end IsConjugatePair

end Pairs

/-! ### Orthogonal representations -/

section Orthogonal

variable {L : Type*} [Group L] {m : ℕ} (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The fixed vectors of an orthogonal representation `ρ` on `ℝᵐ`. -/
abbrev orthogonalFixedVectors : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  letI := orthogonalDistribMulAction ρ
  haveI := smulCommClass_orthogonalDistribMulAction ρ
  fixedVectorSubspace L (EuclideanSpace ℝ (Fin m))

/-- The orthogonal projection of an orthogonal representation onto the fixed vectors. -/
def fixedProjection : EuclideanSpace ℝ (Fin m) →L[ℝ] orthogonalFixedVectors ρ :=
  (orthogonalFixedVectors ρ).orthogonalProjectionOnto

/-- The projection onto the fixed vectors is the identity on the fixed vectors. -/
theorem fixedProjection_coe (v : orthogonalFixedVectors ρ) : fixedProjection ρ v = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- The projection onto the fixed vectors is invariant. -/
theorem fixedProjection_smul (h : L) (v : EuclideanSpace ℝ (Fin m)) :
    letI := orthogonalDistribMulAction ρ
    fixedProjection ρ (h • v) = fixedProjection ρ v := by
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
  refine (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 ?_
  refine (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
  rw [inner_sub_right, sub_eq_zero]
  have h1 : orthogonalOp ρ h u = u := hu h
  exact (congrArg (inner ℝ · (orthogonalOp ρ h v)) h1).symm.trans
    (inner_orthogonalOp_apply ρ h u v)

/-- The representation `V / V^L` has no fixed vectors other than `0`. -/
theorem fixedVectorSubspace_normalQuotient_orthogonal :
    letI := orthogonalDistribMulAction ρ
    haveI := smulCommClass_orthogonalDistribMulAction ρ
    fixedVectorSubspace L (NormalQuotient L (EuclideanSpace ℝ (Fin m))) = ⊥ := by
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
  obtain ⟨v, rfl⟩ := mkNormalQuotient_surjective _ _ u
  refine mkNormalQuotient_eq_zero_iff.2 fun h ↦ ?_
  have h1 : h • v - v ∈ fixedVectorSubspace L (EuclideanSpace ℝ (Fin m)) := by
    refine mkNormalQuotient_eq_zero_iff.1 ?_
    rw [map_sub, ← smul_mkNormalQuotient, hu h, sub_self]
  have h2 : fixedProjection ρ (h • v - v) = 0 := by
    rw [map_sub, fixedProjection_smul, sub_self]
  have h3 := (fixedProjection_coe ρ ⟨_, h1⟩).symm.trans h2
  exact sub_eq_zero.1 (congrArg Subtype.val h3)

end Orthogonal

/-! ### Slice and normal representations -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **The normal representation** at `x` (T. tom Dieck, *Transformation Groups*, p. 70): the
quotient `V_x = S_x / F_x` of the slice representation `S_x = T_x M / T_x(G x)` of `G_x` by the
subspace `F_x` of the vectors on which `G_x` acts trivially. -/
abbrev NormalRepresentation (x : M) : Type _ :=
  NormalQuotient (stabilizer G x) (OrbitNormalSpace I IM G x)

variable {G}

/-- **Slice representations along an orbit.** The differential of the translation by `g` induces a
linear isomorphism `S_x → S_{g x}`, and `(G_x, S_x)` and `(G_{g x}, S_{g x})` are equivalent
pairs. -/
theorem isConjugatePair_orbitNormalSpace_smul (g : G) (x : M) :
    IsConjugatePair (stabilizer G x) (OrbitNormalSpace I IM G x)
      (stabilizer G (g • x)) (OrbitNormalSpace I IM G (g • x)) := by
  have hsm (k : G) (y : M) : MDifferentiableAt IM IM (fun y : M ↦ k • y) y :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) k).mdifferentiable (by simp) y
  -- The chain rule for two translations.
  have hchain (k l : G) (y : M) (v : EM) : (mfderiv IM IM (fun y : M ↦ k • y) (l • y)
      (mfderiv IM IM (fun y : M ↦ l • y) y v) : EM) =
        mfderiv IM IM (fun y : M ↦ (k * l) • y) y v :=
    (mfderiv_comp_apply y (hsm k (l • y)) (hsm l y) v).symm.trans
      (congrArg (fun f : M → M ↦ (mfderiv IM IM f y v : EM)) (funext fun z ↦ (mul_smul k l z).symm))
  let A : EM →ₗ[ℝ] EM := (mfderiv IM IM (fun y : M ↦ g • y) x).toLinearMap
  have hA : Injective A := by
    refine LeftInverse.injective (g := fun w : EM ↦
      (mfderiv IM IM (fun y : M ↦ g⁻¹ • y) (g • x) w : EM)) fun v ↦ (hchain g⁻¹ g x v).trans ?_
    have h1 : (fun y : M ↦ (g⁻¹ * g) • y) = id := funext fun y ↦ by simp
    exact (congrArg (fun f : M → M ↦ (mfderiv IM IM f x v : EM)) h1).trans
      (congrArg (fun T : EM →L[ℝ] EM ↦ T v) (mfderiv_id (I := IM) (x := x)))
  let Ae : EM ≃ₗ[ℝ] EM := LinearEquiv.ofInjectiveEndo A hA
  -- The differential maps the tangent space of the orbit onto the tangent space of the orbit.
  let S : Submodule ℝ EM := orbitTangentSubspace I IM G x
  let S' : Submodule ℝ EM := orbitTangentSubspace I IM G (g • x)
  have hS : S.map (Ae : EM →ₗ[ℝ] EM) = S' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact mfderiv_smul_mem_orbitTangentSubspace I IM G g hv
    · exact (LinearEquiv.finrank_map_eq Ae S).trans
        (finrank_orbitTangent_fundamental_smul (I := I) (I' := IM) g x).symm
  have hst : ∀ k : G, k ∈ stabilizer G x ↔ g⁻¹⁻¹ * k * g⁻¹ ∈ stabilizer G (g • x) := fun k ↦ by
    simp [mem_stabilizer_iff, mul_smul]
  refine ⟨g⁻¹, hst, Submodule.Quotient.equiv S S' Ae hS, fun k u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := mkOrbitNormal_surjective I IM G x u
  rw [smul_mkOrbitNormal]
  refine Eq.trans ?_ (smul_mkOrbitNormal I IM G (g • x) _ _).symm
  refine congrArg (mkOrbitNormal I IM G (g • x)) ?_
  -- Both sides are the differential of `y ↦ g k y = (g k g⁻¹) g y` at `x`.
  have h1 := isotropyTangentRepresentation_apply_eq_mfderiv I IM G x k v
  have h2 := isotropyTangentRepresentation_apply_eq_mfderiv I IM G (g • x)
    ⟨g⁻¹⁻¹ * k * g⁻¹, (hst k).1 k.2⟩ (A v)
  refine (congrArg A h1).trans (Eq.trans ?_ h2.symm)
  have h3 : (A (mfderiv IM IM (fun y : M ↦ (k : G) • y) x v) : EM) =
      mfderiv IM IM (fun y : M ↦ g • y) ((k : G) • x)
        (mfderiv IM IM (fun y : M ↦ (k : G) • y) x v) :=
    congrArg (fun z : M ↦ (mfderiv IM IM (fun y : M ↦ g • y) z
      (mfderiv IM IM (fun y : M ↦ (k : G) • y) x v : EM) : EM)) (mem_stabilizer_iff.1 k.2).symm
  refine h3.trans ((hchain g k x v).trans (Eq.trans ?_ (hchain (g⁻¹⁻¹ * k * g⁻¹) g x v).symm))
  exact congrArg (fun l : G ↦ (mfderiv IM IM (fun y : M ↦ l • y) x v : EM)) (by group)

/-- **Normal representations along an orbit** (T. tom Dieck, *Transformation Groups*, p. 71). The
pairs `(G_x, V_x)` and `(G_{g x}, V_{g x})` are equivalent. -/
theorem isConjugatePair_normalRepresentation_smul (g : G) (x : M) :
    IsConjugatePair (stabilizer G x) (NormalRepresentation I IM G x)
      (stabilizer G (g • x)) (NormalRepresentation I IM G (g • x)) :=
  (isConjugatePair_orbitNormalSpace_smul I IM g x).normalQuotient

end Geometry

section Tubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {H : Subgroup G} {hH : IsClosed (H : Set G)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
  {hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hH} {φ : TwistedProduct H V → M}

/-- In a smooth tube `φ : G ×_H V → M` the pair of the isotropy group and the slice representation
at the point `φ[e, 0]` is equivalent to `(H, V)`. -/
theorem IsSmoothTube.isConjugatePair_orbitNormalSpace (hφ : IsSmoothTube I IM hV φ) {y : M}
    (h0 : φ (TwistedProduct.mk 1 0) = y) :
    IsConjugatePair H V (stabilizer G y) (OrbitNormalSpace I IM G y) := by
  obtain rfl : H = stabilizer G y := by
    rw [← h0, hφ.stabilizer_apply_mk_one]
    ext g
    constructor
    · exact fun hg ↦ ⟨⟨g, hg⟩, smul_zero _, rfl⟩
    · rintro ⟨h, -, rfl⟩
      exact h.2
  obtain ⟨e, -, he⟩ := hφ.exists_equiv_orbitNormalSpace h0
  exact isConjugatePair_of_equiv e.toLinearEquiv he

/-- **Slice representations in a tube.** Let `φ : G ×_H V → M` be a smooth tube and `v` a fixed
vector of `V`. The pair of the isotropy group and the slice representation at `φ[g, v]` is
equivalent to `(H, V)`. -/
theorem IsSmoothTube.isConjugatePair_apply_mk (hφ : IsSmoothTube I IM hV φ) (g : G) {v : V}
    (hv : v ∈ fixedVectorSubspace H V) :
    IsConjugatePair H V (stabilizer G (φ (TwistedProduct.mk g v)))
      (OrbitNormalSpace I IM G (φ (TwistedProduct.mk g v))) := by
  let _ := smoothChartedSpace I hV
  -- The translations by `v` and `-v` are equivariant and induce diffeomorphisms of `G ×_H V`.
  have h1 : ∀ (h : H) (u : V), h • u + v = h • (u + v) := fun h u ↦ by rw [smul_add, hv h]
  have h2 : ∀ (h : H) (u : V), h • u + -v = h • (u + -v) := fun h u ↦ by
    rw [smul_add, smul_neg, hv h]
  let τ : TwistedProduct H V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H V), 𝓘(ℝ, SmoothModelSpace I H V)⟯
      TwistedProduct H V :=
    { toFun := TwistedProduct.map (· + v) h1
      invFun := TwistedProduct.map (· + -v) h2
      left_inv := TwistedProduct.ind fun g u ↦ by simp
      right_inv := TwistedProduct.ind fun g u ↦ by simp
      contMDiff_toFun := contMDiff_map I hV hV (contMDiff_id.add contMDiff_const) h1
      contMDiff_invFun := contMDiff_map I hV hV (contMDiff_id.add contMDiff_const) h2 }
  have hψ : IsSmoothTube I IM hV (φ ∘ τ) :=
    { equivariant := fun g z ↦
        (congrArg φ (TwistedProduct.map_smul _ h1 g z)).trans (hφ.equivariant g _)
      injective := hφ.injective.comp τ.injective
      isLocalDiffeomorph := fun z ↦
        (τ.isLocalDiffeomorph z).comp (hg := hφ.isLocalDiffeomorph (τ z)) }
  have h0 : (φ ∘ τ) (TwistedProduct.mk 1 0) = φ (TwistedProduct.mk 1 v) := by
    refine congrArg φ ((TwistedProduct.map_mk _ h1 1 0).trans ?_)
    rw [zero_add]
  rw [hφ.apply_mk g v]
  exact (hψ.isConjugatePair_orbitNormalSpace h0).trans
    (isConjugatePair_orbitNormalSpace_smul I IM g _)

end Tubes

end TopComb
