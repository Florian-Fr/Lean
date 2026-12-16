module

public import TopComb.TransformationGroups.TubesSlices
public import TopComb.TransformationGroups.OrthogonalAction
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Slices for orthogonal actions on `ℝⁿ`

The first results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Section II.5: slices at the points of `ℝⁿ` for an orthogonal action of a compact Lie
group.

The Lie group `G` carries a smooth structure `LieGroup I ∞ G` modelled on a finite-dimensional
real space `E`. An orthogonal action on `ℝⁿ = EuclideanSpace ℝ (Fin n)` is a continuous
homomorphism `ρ : G →* O(n)` (`Matrix.orthogonalGroup (Fin n) ℝ`), `g` acting by the matrix
`ρ(g)`; `orthogonalMulAction ρ` is this action, a definition used through `letI`, and
`orthogonalOp ρ g` is `ρ(g)` as an operator. For a point `v₀` with isotropy group `H = G_{v₀}`:

* `orthogonalOrbitTangent`: the tangent space `T` at `v₀` of the orbit `G(v₀)`, the range of the
  differential at `e` of `g ↦ ρ(g) v₀`; `orthogonalNormal`: the normal space `V = Tᗮ`;
  `orthogonalNormalBall`: `V_ε = V ∩ B(v₀, ε)`;
* `mem_orthogonalNormal_self`, `smul_mem_orthogonalNormal`: `v₀ ∈ V`, so `V` is the normal space
  of the book through `v₀`, and `H` maps `V` into itself;
* `exists_localCrossSection_isOpenEmbedding`: a local cross section `σ` of `G → G/H` and `ε > 0`
  with `σ(U) × V_ε → ℝⁿ` a homeomorphism onto an open neighborhood of `v₀` (Lemma II.5.1);
* `exists_isSlice_orthogonalNormalBall`: `V_ε` is a slice at `v₀` for small `ε`;
* `exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall`: `G ×_H V_ε → ℝⁿ` is a homeomorphism
  onto the open neighborhood `G(V_ε)` of `G(v₀)` for small `ε` (Corollary II.5.2);
* `exists_retraction_orthogonalNormalBall`: `g(v) ↦ g(v₀)` is an equivariant retraction
  `G(V_ε) → G(v₀)` for small `ε` (Corollary II.5.3).

## The argument

A continuous homomorphism of Lie groups is smooth (TauCeti's
`TauCeti.Lie.contMDiff_of_continuous_monoidHom`, for `ρ` with values in the units of
`End(ℝⁿ)`), so `f(g) = ρ(g) v₀` is smooth. Along a one-parameter subgroup, `f(exp tX)` has
derivative `ρ(exp tX) df(X)`; hence `df(X) = 0` exactly when `exp tX ∈ H` for all `t`, that is,
when `X` lies in the Lie algebra `𝔥` of `H`, and since `‖f(exp tX)‖` is constant, `df(X)` is
orthogonal to `v₀`. For a complement `q` of `𝔥`, the map `(m, w) ↦ ρ(exp m) w` on `q × V` has
the differential `(m, w) ↦ df(m) + w` at `(0, v₀)`, an isomorphism `q × V ≅ ℝⁿ`, and the inverse
function theorem makes it a homeomorphism near `(0, v₀)`. TauCeti's product chart
`(m, p) ↦ exp m exp p` of `q × 𝔥` shows that the cosets `exp(m) H` for small `m` form a
neighborhood `U` of `eH`, and `exp(m) H ↦ exp m` is the cross section. For the corollaries, the
compact set `G - σ(U)H` moves `v₀` by a definite distance, as in the book; this gives the
conditions of `isSlice_iff` (Theorem II.4.4), and the corollaries follow from Theorem II.4.2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function Manifold TauCeti TauCeti.Lie

open scoped ContDiff Manifold

namespace TopComb

variable {n : ℕ} {G : Type*} [Group G]

section Basic

variable (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The representation as a homomorphism to the units of `End(ℝⁿ)`. -/
private def orthogonalUnits : G →* (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
  (Units.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toRingEquiv.toRingHom.toMonoidHom).comp
    (Unitary.toUnits.comp ρ)

variable [TopologicalSpace G]

private theorem continuous_orthogonalUnits [IsTopologicalGroup G] (hρ : Continuous ρ) :
    Continuous (orthogonalUnits ρ) := by
  refine Units.continuous_iff.mpr ⟨continuous_orthogonalOp ρ hρ, ?_⟩
  simp_rw [← map_inv]
  exact (continuous_orthogonalOp ρ hρ).comp continuous_inv

end Basic

section Lie

variable [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H G] [LieGroup I ∞ G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Automatic smoothness.** For a continuous orthogonal representation `ρ` of a Lie group,
`g ↦ ρ(g)` is smooth (TauCeti's `TauCeti.Lie.contMDiff_of_continuous_monoidHom`). -/
theorem contMDiff_orthogonalOp (hρ : Continuous ρ) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
      (orthogonalOp ρ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact Units.contMDiff_val.comp (contMDiff_of_continuous_monoidHom
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (orthogonalUnits ρ) (continuous_orthogonalUnits ρ hρ))

/-- **The tangent space of an orbit.** The tangent space at `v₀` of the orbit `G(v₀)` of an
orthogonal action: the range of the differential at `e` of `g ↦ ρ(g) v₀`. -/
def orthogonalOrbitTangent (v₀ : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (fun g : G => Matrix.toEuclideanLin (ρ g : Matrix (Fin n) (Fin n) ℝ) v₀) 1 :
      E →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap

/-- **The normal space of an orbit.** The orthogonal complement `V` of the tangent space at `v₀`
of the orbit `G(v₀)`; it contains `v₀` (`mem_orthogonalNormal_self`). -/
def orthogonalNormal (v₀ : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (orthogonalOrbitTangent I ρ v₀)ᗮ

/-- The set `V_ε` of the points of the normal space `V` at distance less than `ε` from `v₀`
(Bredon, *Introduction to Compact Transformation Groups*, Lemma II.5.1 (p. 84)). -/
def orthogonalNormalBall (v₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (orthogonalNormal I ρ v₀ : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball v₀ ε

section Aux

variable [T2Space G]

private theorem hasDerivAt_lieExp (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (Y : LeftInvariantDerivation I G) :
    HasDerivAt (fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun g : G => orthogonalOp ρ g v₀) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Y)) 0 := by
  have hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun g : G => orthogonalOp ρ g v₀) :=
    (contMDiff_orthogonalOp I ρ hρ).clm_apply contMDiff_const
  have h := HasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero
    (hf.mdifferentiableAt (x := 1) (by simp)).hasMFDerivAt
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint Y)
  simp_rw [← map_smul, ← lieExp_eq_mulInvariantExp] at h
  exact h

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G] in
private theorem orthogonalOp_inv_apply_self {v₀ : EuclideanSpace ℝ (Fin n)} {h : G}
    (hh : orthogonalOp ρ h v₀ = v₀) : orthogonalOp ρ h⁻¹ v₀ = v₀ := by
  conv_lhs => rw [← hh]
  rw [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
  rfl

/-- The differential at `e` of `g ↦ ρ(g) v₀`, on left-invariant derivations. -/
private def dOrbit (v₀ : EuclideanSpace ℝ (Fin n)) :
    LeftInvariantDerivation I G →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun g : G => orthogonalOp ρ g v₀) 1 :
      E →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap ∘ₗ
    ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearMap : LeftInvariantDerivation I G →ₗ[ℝ] E)

private theorem range_dOrbit (v₀ : EuclideanSpace ℝ (Fin n)) :
    LinearMap.range (dOrbit I ρ v₀) = orthogonalOrbitTangent I ρ v₀ :=
  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

private theorem hasDerivAt_dOrbit (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (Y : LeftInvariantDerivation I G) :
    HasDerivAt (fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀) (dOrbit I ρ v₀ Y) 0 :=
  hasDerivAt_lieExp I ρ hρ v₀ Y

private theorem hasDerivAt_dOrbit_of_eq (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (Y : LeftInvariantDerivation I G) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀)
      (orthogonalOp ρ (lieExp (t₀ • Y)) (dOrbit I ρ v₀ Y)) t₀ := by
  have h1 : (fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀) = fun t =>
      orthogonalOp ρ (lieExp (t₀ • Y)) (orthogonalOp ρ (lieExp ((t - t₀) • Y)) v₀) := by
    funext t
    rw [← orthogonalOp_mul_apply, ← lieExp_add_smul, add_sub_cancel]
  have h2 : HasDerivAt (fun t : ℝ => orthogonalOp ρ (lieExp ((t - t₀) • Y)) v₀)
      (dOrbit I ρ v₀ Y) t₀ :=
    HasDerivAt.comp_sub_const (f := fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀) t₀ t₀
      (by rw [sub_self]; exact hasDerivAt_dOrbit I ρ hρ v₀ Y)
  rw [h1]
  exact (orthogonalOp ρ (lieExp (t₀ • Y))).hasFDerivAt.comp_hasDerivAt t₀ h2

private theorem dOrbit_eq_zero_iff (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (Y : LeftInvariantDerivation I G) :
    dOrbit I ρ v₀ Y = 0 ↔ ∀ t : ℝ, orthogonalOp ρ (lieExp (t • Y)) v₀ = v₀ := by
  constructor
  · intro hY t
    have hd := hasDerivAt_dOrbit_of_eq I ρ hρ v₀ Y
    have hc := is_const_of_deriv_eq_zero (f := fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀)
      (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv, hY, map_zero]) t 0
    simp only [zero_smul, lieExp_zero, orthogonalOp_one] at hc
    exact hc
  · intro hY
    have h0 : (fun t : ℝ => orthogonalOp ρ (lieExp (t • Y)) v₀) = fun _ => v₀ := funext hY
    have := hasDerivAt_dOrbit I ρ hρ v₀ Y
    rw [h0] at this
    exact this.unique (hasDerivAt_const 0 v₀)

open scoped RealInnerProductSpace in
private theorem inner_dOrbit (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (Y : LeftInvariantDerivation I G) : ⟪dOrbit I ρ v₀ Y, v₀⟫ = 0 := by
  have hd := hasDerivAt_dOrbit I ρ hρ v₀ Y
  have hi := HasDerivAt.inner ℝ hd hd
  have hconst : (fun t : ℝ => ⟪orthogonalOp ρ (lieExp (t • Y)) v₀,
      orthogonalOp ρ (lieExp (t • Y)) v₀⟫) = fun _ => ⟪v₀, v₀⟫ := by
    funext t
    exact ContinuousLinearMap.inner_map_map_of_mem_unitary (orthogonalOp_mem_unitary ρ _) _ _
  rw [hconst] at hi
  have h := hi.unique (hasDerivAt_const 0 _)
  simp only [zero_smul, lieExp_zero, orthogonalOp_one, one_apply_eq_self,
    real_inner_comm v₀] at h
  rw [real_inner_comm]
  linarith

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] in
private theorem orthogonalOrbitTangent_eq (v₀ : EuclideanSpace ℝ (Fin n)) :
    orthogonalOrbitTangent I ρ v₀ = LinearMap.range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun g : G => orthogonalOp ρ g v₀) 1 : E →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap :=
  rfl

private theorem mem_orthogonalNormal_self_aux (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    v₀ ∈ orthogonalNormal I ρ v₀ := by
  rw [orthogonalNormal, Submodule.mem_orthogonal, ← range_dOrbit I ρ v₀]
  rintro _ ⟨Y, rfl⟩
  exact inner_dOrbit I ρ hρ v₀ Y

omit [T2Space G] in
private theorem orthogonalOp_mem_orthogonalOrbitTangent (hρ : Continuous ρ)
    (v₀ : EuclideanSpace ℝ (Fin n)) {h : G} (hh : orthogonalOp ρ h v₀ = v₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ orthogonalOrbitTangent I ρ v₀) :
    orthogonalOp ρ h x ∈ orthogonalOrbitTangent I ρ v₀ := by
  rw [orthogonalOrbitTangent_eq] at hx ⊢
  obtain ⟨X, rfl⟩ := hx
  set f : G → EuclideanSpace ℝ (Fin n) := fun g => orthogonalOp ρ g v₀ with hf
  have hfs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f :=
    (contMDiff_orthogonalOp I ρ hρ).clm_apply contMDiff_const
  set c : G → G := fun g => h * g * h⁻¹ with hc
  have hcs : ContMDiff I I ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hfc : f ∘ c = orthogonalOp ρ h ∘ f := funext fun g => by
    simp only [comp_apply, hf, hc, orthogonalOp_mul_apply, orthogonalOp_inv_apply_self ρ hh]
  have hc1 : c 1 = 1 := by simp [hc]
  have hdf : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f (c 1)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f 1) := by
    rw [hc1]
    exact (hfs.mdifferentiableAt (x := 1) (by simp)).hasMFDerivAt
  have h1 := hdf.comp 1 (hcs.mdifferentiableAt (x := 1) (by simp)).hasMFDerivAt
  have h2 := (orthogonalOp ρ h).hasMFDerivAt.comp 1
    (hfs.mdifferentiableAt (x := 1) (by simp)).hasMFDerivAt
  rw [hfc] at h1
  have h3 := congrArg (fun L => L X) (h2.mfderiv.symm.trans h1.mfderiv)
  refine ⟨mfderiv I I c 1 X, ?_⟩
  exact h3.symm

private theorem exists_core (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ U : Set (G ⧸ stabilizer G v₀), IsOpen U ∧ ((1 : G) : G ⧸ stabilizer G v₀) ∈ U ∧
      ∃ σ : U → G, Continuous σ ∧ (∀ u, (σ u : G ⧸ stabilizer G v₀) = u) ∧ (1 : G) ∈ range σ ∧
        ∃ δ > 0, ∀ ε ≤ δ, IsOpenEmbedding (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
          (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) := by
  let _ := orthogonalMulAction ρ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K := stabilizer G v₀ with hKdef
  have hfc : Continuous fun g : G => orthogonalOp ρ g v₀ :=
    (continuous_orthogonalOp ρ hρ).clm_apply continuous_const
  have hK : IsClosed (K : Set G) := isClosed_eq hfc continuous_const
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  set 𝔥 := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule with h𝔥def
  have h𝔥 : ∀ Y, Y ∈ 𝔥 ↔ dOrbit I ρ v₀ Y = 0 := fun Y => by
    rw [dOrbit_eq_zero_iff I ρ hρ]
    exact mem_lieSubalgebraOfSubgroup hK
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl 𝔥
  set V := orthogonalNormal I ρ v₀ with hVdef
  have hv₀ : v₀ ∈ V := mem_orthogonalNormal_self_aux I ρ hρ v₀
  set A : q → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun m => orthogonalOp ρ (lieExp (m : LeftInvariantDerivation I G)) with hAdef
  have hA : ContDiff ℝ ∞ A := by
    rw [← contMDiff_iff_contDiff]
    exact (contMDiff_orthogonalOp I ρ hρ).comp (contMDiff_lieExp.comp q.subtypeL.contMDiff)
  have hA0 : A 0 = 1 := by simp only [hAdef, Submodule.coe_zero, lieExp_zero, orthogonalOp_one]
  have hAd : HasFDerivAt A (fderiv ℝ A 0) 0 :=
    (hA.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hAv : ∀ m : q, fderiv ℝ A 0 m v₀ = dOrbit I ρ v₀ m := by
    intro m
    have hl : HasDerivAt (fun t : ℝ => t • m) m 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const m
    have hAd' : HasFDerivAt A (fderiv ℝ A 0) ((fun t : ℝ => t • m) 0) := by
      change HasFDerivAt A (fderiv ℝ A 0) ((0 : ℝ) • m)
      rw [zero_smul]
      exact hAd
    have h0 : HasDerivAt (A ∘ fun t : ℝ => t • m) (fderiv ℝ A 0 m) 0 :=
      hAd'.comp_hasDerivAt (0 : ℝ) hl
    have h1 : HasDerivAt (fun t : ℝ => (A ∘ fun t : ℝ => t • m) t v₀)
        (fderiv ℝ A 0 m v₀) 0 := by
      have := h0.clm_apply (hasDerivAt_const (0 : ℝ) v₀)
      rwa [map_zero, add_zero] at this
    exact h1.unique (hasDerivAt_dOrbit I ρ hρ v₀ (m : LeftInvariantDerivation I G))
  -- The map `F(m, w) = ρ(exp m) w` on `q × V` and its differential at `(0, v₀)`.
  set F : q × V → EuclideanSpace ℝ (Fin n) := fun p => A p.1 (p.2 : EuclideanSpace ℝ (Fin n))
    with hFdef
  have hF : ContDiff ℝ ∞ F :=
    (hA.comp contDiff_fst).clm_apply (V.subtypeL.contDiff.comp contDiff_snd)
  set a : q × V := (0, ⟨v₀, hv₀⟩) with hadef
  set Dq : q →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap ((dOrbit I ρ v₀).comp q.subtype) with hDqdef
  set L : q × V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    V.subtypeL.comp (ContinuousLinearMap.snd ℝ q V) + Dq.comp (ContinuousLinearMap.fst ℝ q V)
    with hLdef
  have hLapply : ∀ p : q × V, L p = (p.2 : EuclideanSpace ℝ (Fin n)) + dOrbit I ρ v₀ p.1 :=
    fun p => by rw [hLdef, add_apply]; rfl
  have hFL : HasFDerivAt F L a := by
    have hc : HasFDerivAt (fun p : q × V => A p.1) ((fderiv ℝ A 0).comp
        (ContinuousLinearMap.fst ℝ q V)) a :=
      HasFDerivAt.comp (g := A) a (hAd : HasFDerivAt A (fderiv ℝ A 0) a.1) hasFDerivAt_fst
    have hu : HasFDerivAt (fun p : q × V => (p.2 : EuclideanSpace ℝ (Fin n)))
        (V.subtypeL.comp (ContinuousLinearMap.snd ℝ q V)) a :=
      V.subtypeL.hasFDerivAt.comp a hasFDerivAt_snd
    refine (hc.clm_apply hu).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    rw [hLapply]
    change A 0 (p.2 : EuclideanSpace ℝ (Fin n)) + fderiv ℝ A 0 p.1 v₀ = _
    rw [hA0, hAv]
    rfl
  have hDT : ∀ Y, dOrbit I ρ v₀ Y ∈ orthogonalOrbitTangent I ρ v₀ := fun Y => by
    rw [← range_dOrbit I ρ v₀]
    exact LinearMap.mem_range_self _ Y
  have hLinj : Injective L := by
    refine fun p p' hpp => sub_eq_zero.mp ((?_ : ∀ p : q × V, L p = 0 → p = 0) (p - p')
      (by rw [L.map_sub, hpp, sub_self]))
    rintro ⟨m, w⟩ h
    rw [hLapply] at h
    have hwT : (w : EuclideanSpace ℝ (Fin n)) ∈ orthogonalOrbitTangent I ρ v₀ := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (hDT _)
    have hw : (w : EuclideanSpace ℝ (Fin n)) = 0 :=
      Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ hwT w.2
    rw [hw, zero_add] at h
    have hm : (m : LeftInvariantDerivation I G) = 0 :=
      Submodule.disjoint_def.mp hq.disjoint _ ((h𝔥 _).mpr h) m.2
    exact Prod.ext (Subtype.ext hm) (Subtype.ext hw)
  have hLsurj : Surjective L := by
    intro x
    obtain ⟨y, hy, z, hz, rfl⟩ := (orthogonalOrbitTangent I ρ v₀).exists_add_mem_mem_orthogonal x
    rw [← range_dOrbit I ρ v₀] at hy
    obtain ⟨Y, rfl⟩ := hy
    have hY : Y ∈ 𝔥 ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩ := Submodule.mem_sup.mp hY
    refine ⟨(⟨Y₂, hY₂⟩, ⟨z, hz⟩), ?_⟩
    rw [hLapply, map_add, (h𝔥 Y₁).mp hY₁, zero_add, add_comm]
  set Le : (q × V) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv with hLedef
  have hLe : (Le : q × V →L[ℝ] EuclideanSpace ℝ (Fin n)) = L := ContinuousLinearMap.ext fun _ => rfl
  set Φ := (hF.contDiffAt (x := a)).toOpenPartialHomeomorph F (f' := Le) (by rw [hLe]; exact hFL)
    (by simp) with hΦdef
  have ha : a ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hΦF : ∀ p, Φ p = F p := fun p => rfl
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Φ.open_source a ha
  have hsrc : ∀ (m : q) (w : V), ‖m‖ < δ → dist (w : EuclideanSpace ℝ (Fin n)) v₀ < δ →
      (m, w) ∈ Φ.source := fun m w hm hw => by
    refine hδsub ?_
    rw [Metric.mem_ball, hadef, Prod.dist_eq, max_lt_iff, dist_zero_right, Subtype.dist_eq]
    exact ⟨hm, hw⟩
  have hKF : ∀ m : q, ‖m‖ < δ →
      Φ.symm (orthogonalOp ρ (lieExp (m : LeftInvariantDerivation I G)) v₀) = (m, ⟨v₀, hv₀⟩) := by
    intro m hm
    have h1 := Φ.left_inv (hsrc m ⟨v₀, hv₀⟩ hm (by rw [dist_self]; exact hδ))
    rw [hΦF] at h1
    exact h1
  -- The product chart `(m, p) ↦ exp m exp p` of `q × 𝔥` and a neighborhood `U` of `eH`.
  have hloc := Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl (I := I) (G := G)
    q 𝔥 hq.symm
  set M₀ : Set q := Metric.ball 0 δ with hM₀def
  set W : Set G := hloc.localInverse.source ∩ hloc.localInverse ⁻¹' (M₀ ×ˢ univ) with hWdef
  have hW : IsOpen W := hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
    hloc.localInverse_open_source (Metric.isOpen_ball.prod isOpen_univ)
  have h1W : (1 : G) ∈ W := by
    have h1 := hloc.localInverse_mem_source
    have h2 := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rw [Submodule.lieExpMulLieExp_zero] at h1 h2
    refine ⟨h1, ?_⟩
    rw [mem_preimage, h2]
    exact ⟨Metric.mem_ball_self hδ, mem_univ _⟩
  set U : Set (G ⧸ K) := (QuotientGroup.mk : G → G ⧸ K) '' W with hUdef
  have hUo : IsOpen U := QuotientGroup.isOpenMap_coe W hW
  have hU1 : ((1 : G) : G ⧸ K) ∈ U := ⟨1, h1W, rfl⟩
  have hUM₀ : ∀ u ∈ U, ∃ m ∈ M₀, ((lieExp (m : LeftInvariantDerivation I G) : G) : G ⧸ K) = u := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hloc.localInverse y).1, hy.2.1, ?_⟩
    conv_rhs => rw [← hloc.localInverse_right_inv hy.1, Submodule.lieExpMulLieExp_apply]
    exact (QuotientGroup.mk_mul_of_mem _
      (lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK (hloc.localInverse y).2.2)).symm
  have hexpc : Continuous fun m : q => lieExp (m : LeftInvariantDerivation I G) :=
    contMDiff_lieExp.continuous.comp continuous_subtype_val
  set M : Set q :=
    M₀ ∩ (fun m : q => ((lieExp (m : LeftInvariantDerivation I G) : G) : G ⧸ K)) ⁻¹' U with hMdef
  have hMo : IsOpen M :=
    Metric.isOpen_ball.inter (hUo.preimage (QuotientGroup.continuous_mk.comp hexpc))
  have hMδ : ∀ m ∈ M, ‖m‖ < δ := fun m hm => mem_ball_zero_iff.mp hm.1
  have hUmem : ∀ u ∈ U, ∃ m ∈ M, ((lieExp (m : LeftInvariantDerivation I G) : G) : G ⧸ K) = u :=
    fun u hu => by
      obtain ⟨m, hm, rfl⟩ := hUM₀ u hu
      exact ⟨m, ⟨hm, hu⟩, rfl⟩
  -- The orbit map `G ⧸ H → ℝⁿ` and the cross section.
  set θ : G ⧸ K → EuclideanSpace ℝ (Fin n) := fun u =>
    ((orbitEquivQuotientStabilizer G v₀).symm u : EuclideanSpace ℝ (Fin n)) with hθdef
  have hθmk : ∀ g : G, θ (g : G ⧸ K) = orthogonalOp ρ g v₀ := fun g => by
    rw [hθdef]
    dsimp only
    rw [orbitEquivQuotientStabilizer_symm_apply]
    rfl
  have hθc : Continuous θ := (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 (by
    have : θ ∘ QuotientGroup.mk = fun g : G => orthogonalOp ρ g v₀ := funext hθmk
    rw [this]
    exact hfc)
  have htarget : ∀ m : q, ‖m‖ < δ →
      orthogonalOp ρ (lieExp (m : LeftInvariantDerivation I G)) v₀ ∈ Φ.target := fun m hm => by
    have := Φ.map_source (hsrc m ⟨v₀, hv₀⟩ hm (by rw [dist_self]; exact hδ))
    rw [hΦF] at this
    exact this
  set σ : U → G := fun u => lieExp (((Φ.symm (θ u)).1 : q) : LeftInvariantDerivation I G)
    with hσdef
  have hσexp : ∀ m ∈ M, ∀ hu : ((lieExp (m : LeftInvariantDerivation I G) : G) : G ⧸ K) ∈ U,
      σ ⟨_, hu⟩ = lieExp (m : LeftInvariantDerivation I G) := by
    intro m hm hu
    rw [hσdef]
    dsimp only
    rw [hθmk, hKF m (hMδ m hm)]
  have hσ' : ∀ u : U, ∃ m ∈ M, σ u = lieExp (m : LeftInvariantDerivation I G) ∧
      ((lieExp (m : LeftInvariantDerivation I G) : G) : G ⧸ K) = u := by
    rintro ⟨u, hu⟩
    obtain ⟨m, hm, rfl⟩ := hUmem u hu
    exact ⟨m, hm, hσexp m hm hu, rfl⟩
  have hsymmc : ContinuousOn
      (fun x => lieExp (((Φ.symm x).1 : q) : LeftInvariantDerivation I G)) Φ.target :=
    (hexpc.comp continuous_fst).comp_continuousOn Φ.continuousOn_symm
  have hσc : Continuous σ := hsymmc.comp_continuous (hθc.comp continuous_subtype_val) fun u => by
    obtain ⟨m, hm, -, hmu⟩ := hσ' u
    rw [← hmu, hθmk]
    exact htarget m (hMδ m hm)
  have hσπ : ∀ u : U, (σ u : G ⧸ K) = u := fun u => by
    obtain ⟨m, -, h1, h2⟩ := hσ' u
    rw [h1, h2]
  have hrange : ∀ g : G, g ∈ range σ ↔ ∃ m ∈ M, lieExp (m : LeftInvariantDerivation I G) = g := by
    intro g
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨m, hm, h1, -⟩ := hσ' u
      exact ⟨m, hm, h1.symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨_, hm.2⟩, hσexp m hm hm.2⟩
  have h0M : (0 : q) ∈ M := by
    refine ⟨Metric.mem_ball_self hδ, ?_⟩
    rw [mem_preimage, Submodule.coe_zero, lieExp_zero]
    exact hU1
  have h1σ : (1 : G) ∈ range σ := (hrange 1).mpr ⟨0, h0M, by rw [Submodule.coe_zero, lieExp_zero]⟩
  refine ⟨U, hUo, hU1, σ, hσc, hσπ, h1σ, δ, hδ, fun ε hε => ?_⟩
  set S : Set (q × V) := M ×ˢ {w : V | dist (w : EuclideanSpace ℝ (Fin n)) v₀ < ε} with hSdef
  have hSo : IsOpen S :=
    hMo.prod (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
  have hSsrc : S ⊆ Φ.source := fun p hp => hsrc p.1 p.2 (hMδ _ hp.1) (lt_of_lt_of_le hp.2 hε)
  have hmg : ∀ g ∈ range σ, (Φ.symm (orthogonalOp ρ g v₀)).1 ∈ M ∧
      lieExp (((Φ.symm (orthogonalOp ρ g v₀)).1 : q) : LeftInvariantDerivation I G) = g := by
    intro g hg
    obtain ⟨m, hm, rfl⟩ := (hrange g).mp hg
    rw [hKF m (hMδ m hm)]
    exact ⟨hm, rfl⟩
  have hc1 : Continuous fun g : range σ => (Φ.symm (orthogonalOp ρ g v₀)).1 :=
    (continuous_fst.comp_continuousOn Φ.continuousOn_symm).comp_continuous
      (hfc.comp continuous_subtype_val) fun g => by
        obtain ⟨m, hm, hmg⟩ := (hrange g).mp g.2
        rw [← hmg]
        exact htarget m (hMδ m hm)
  let e : range σ × orthogonalNormalBall I ρ v₀ ε ≃ₜ S :=
    { toFun := fun p => ⟨((Φ.symm (orthogonalOp ρ p.1 v₀)).1, ⟨p.2, p.2.2.1⟩),
        (hmg p.1 p.1.2).1, p.2.2.2⟩
      invFun := fun s => (⟨lieExp ((s.1.1 : q) : LeftInvariantDerivation I G),
        (hrange _).mpr ⟨s.1.1, s.2.1, rfl⟩⟩, ⟨s.1.2, s.1.2.2, s.2.2⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (hmg p.1 p.1.2).2) rfl
      right_inv := fun s => Subtype.ext (Prod.ext (by
        change (Φ.symm (orthogonalOp ρ (lieExp ((s.1.1 : q) : LeftInvariantDerivation I G))
          v₀)).1 = s.1.1
        rw [hKF _ (hMδ _ s.2.1)]) rfl)
      continuous_toFun := ((hc1.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
      continuous_invFun := ((hexpc.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        _).prodMk ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  have hP : (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
      (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) =
      Φ.source.domRestrict Φ ∘ inclusion hSsrc ∘ e := by
    funext p
    change orthogonalOp ρ p.1 p.2 =
      orthogonalOp ρ (lieExp (((Φ.symm (orthogonalOp ρ p.1 v₀)).1 : q) :
        LeftInvariantDerivation I G)) p.2
    rw [(hmg p.1 p.1.2).2]
  rw [hP]
  exact Φ.isOpenEmbedding_restrict.comp ((IsOpenEmbedding.inclusion hSsrc
    (hSo.preimage continuous_subtype_val)).comp e.isOpenEmbedding)

end Aux

/-- **The normal space passes through the origin.** The point `v₀` is orthogonal to the tangent
space of its orbit, so the normal space at `v₀`, a vector subspace, contains `v₀` (Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.5.1 (p. 84)). -/
theorem mem_orthogonalNormal_self (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    v₀ ∈ orthogonalNormal I ρ v₀ :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  mem_orthogonalNormal_self_aux I ρ hρ v₀

open scoped RealInnerProductSpace in
/-- **The isotropy group preserves the normal space.** An element of the isotropy group `G_{v₀}`
maps the normal space at `v₀` into itself. -/
theorem smul_mem_orthogonalNormal (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∀ h ∈ stabilizer G v₀, ∀ w ∈ orthogonalNormal I ρ v₀, h • w ∈ orthogonalNormal I ρ v₀ := by
  intro h hh w hw
  have hh' : orthogonalOp ρ h v₀ = v₀ := hh
  rw [orthogonalNormal, Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  have hu' := orthogonalOp_mem_orthogonalOrbitTangent I ρ hρ v₀
    (orthogonalOp_inv_apply_self ρ hh') hu
  have hcancel : orthogonalOp ρ h (orthogonalOp ρ h⁻¹ u) = u := by
    rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]
    rfl
  rw [orthogonalMulAction_smul, ← hcancel,
    ContinuousLinearMap.inner_map_map_of_mem_unitary (orthogonalOp_mem_unitary ρ h)]
  exact hw _ hu'

/-- The isotropy group `G_{v₀}` maps `V_ε` into itself. -/
theorem smul_orthogonalNormalBall_subset (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n))
    (ε : ℝ) :
    letI := orthogonalMulAction ρ
    ((stabilizer G v₀ : Subgroup G) : Set G) • orthogonalNormalBall I ρ v₀ ε ⊆
      orthogonalNormalBall I ρ v₀ ε := by
  let _ := orthogonalMulAction ρ
  rintro _ ⟨h, hh, w, hw, rfl⟩
  refine ⟨smul_mem_orthogonalNormal I ρ hρ v₀ h hh w hw.1, ?_⟩
  rw [Metric.mem_ball, ← show h • v₀ = v₀ from hh, dist_orthogonalMulAction_smul]
  exact hw.2

/-- **Local cross sections and the normal space.** Let `G` act orthogonally on `ℝⁿ` and let `v₀`
have isotropy group `H`, with normal space `V` at `v₀`. There are an open neighborhood `U` of `eH`
in `G/H`, a local cross section `σ : U → G` and `ε > 0` such that the restriction of the action
`G × ℝⁿ → ℝⁿ` to `σ(U) × V_ε` is a homeomorphism onto an open neighborhood of `v₀` (Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.5.1 (p. 84)). -/
theorem exists_localCrossSection_isOpenEmbedding (hρ : Continuous ρ)
    (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ U : Set (G ⧸ stabilizer G v₀), IsOpen U ∧ ((1 : G) : G ⧸ stabilizer G v₀) ∈ U ∧
      ∃ σ : U → G, Continuous σ ∧ (∀ u, (σ u : G ⧸ stabilizer G v₀) = u) ∧
        ∃ ε > 0, IsOpenEmbedding (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
          (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) ∧
          v₀ ∈ range (fun p : range σ × orthogonalNormalBall I ρ v₀ ε =>
            (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orthogonalMulAction ρ
  obtain ⟨U, hU, hU1, σ, hσ, hσπ, h1σ, δ, hδ, hemb⟩ := exists_core I ρ hρ v₀
  refine ⟨U, hU, hU1, σ, hσ, hσπ, δ, hδ, hemb δ le_rfl,
    ⟨(⟨1, h1σ⟩, ⟨v₀, mem_orthogonalNormal_self I ρ hρ v₀, Metric.mem_ball_self hδ⟩), ?_⟩⟩
  exact one_smul G v₀

/-- **Normal balls are slices.** For an orthogonal action of a compact Lie group on `ℝⁿ`, `V_ε`
is a slice at `v₀` for all sufficiently small `ε > 0` (the proof of Corollary II.5.2 of Bredon,
*Introduction to Compact Transformation Groups*, p. 85, with Theorem II.4.4). -/
theorem exists_isSlice_orthogonalNormalBall [CompactSpace G] (hρ : Continuous ρ)
    (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → IsSlice G v₀ (orthogonalNormalBall I ρ v₀ ε) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orthogonalMulAction ρ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨U, hU, hU1, σ, hσ, hσπ, h1σ, δ, hδ, hemb⟩ := exists_core I ρ hρ v₀
  set V := orthogonalNormalBall I ρ v₀ with hVdef
  have hv₀ : ∀ ε > 0, v₀ ∈ V ε := fun ε hε =>
    ⟨mem_orthogonalNormal_self I ρ hρ v₀, Metric.mem_ball_self hε⟩
  have hmono : ∀ ε ε', ε ≤ ε' → V ε ⊆ V ε' := fun ε ε' h w hw =>
    ⟨hw.1, Metric.ball_subset_ball h hw.2⟩
  have hinv : ∀ ε, ∀ h ∈ stabilizer G v₀, ∀ w ∈ V ε, h • w ∈ V ε := fun ε h hh w hw =>
    smul_orthogonalNormalBall_subset I ρ hρ v₀ ε (smul_mem_smul hh hw)
  -- the cross section moves no point of `V_δ` into `V_δ` except by the identity
  have hσ1 : ∀ g ∈ range σ, ∀ w ∈ V δ, ∀ w' ∈ V δ, g • w = w' → g = 1 := by
    intro g hg w hw w' hw' hgw
    have := (hemb δ le_rfl).injective (a₁ := (⟨g, hg⟩, ⟨w, hw⟩)) (a₂ := (⟨1, h1σ⟩, ⟨w', hw'⟩))
      (by simpa using hgw)
    exact congrArg Subtype.val (congrArg Prod.fst this)
  -- the compact set `G - σ(U)H` moves `v₀` a definite distance
  set C : Set G := (QuotientGroup.mk ⁻¹' U)ᶜ with hCdef
  have hC : IsCompact C := (hU.preimage QuotientGroup.continuous_mk).isClosed_compl.isCompact
  have hfc : Continuous fun g : G => g • v₀ := continuous_id.smul continuous_const
  have hCv : v₀ ∉ (fun g : G => g • v₀) '' C := by
    rintro ⟨g, hg, hgv⟩
    apply hg
    rw [mem_preimage, show ((g : G ⧸ stabilizer G v₀)) = ((1 : G) : G ⧸ stabilizer G v₀) from
      QuotientGroup.eq.mpr (by simpa using hgv)]
    exact hU1
  obtain ⟨c, hc, hcC⟩ := Metric.isOpen_iff.mp (hC.image hfc).isClosed.isOpen_compl v₀ hCv
  set ε₁ := min δ (c / 2) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hδ (half_pos hc)
  have key : ∀ ε ≤ ε₁, ∀ (g : G), ∀ s ∈ V ε, g • s ∈ V ε → g ∈ stabilizer G v₀ := by
    intro ε hε g s hs hgs
    by_cases hg : (g : G ⧸ stabilizer G v₀) ∈ U
    · set u : U := ⟨_, hg⟩
      have hmem : (σ u)⁻¹ * g ∈ stabilizer G v₀ := QuotientGroup.eq.mp (hσπ u)
      have hδε : ε ≤ δ := hε.trans (min_le_left _ _)
      have h1 := hσ1 (σ u) ⟨u, rfl⟩ (((σ u)⁻¹ * g) • s)
        (hmono ε δ hδε (hinv ε _ hmem s hs)) (g • s) (hmono ε δ hδε hgs)
        (by rw [smul_smul, mul_inv_cancel_left])
      rwa [h1, inv_one, one_mul] at hmem
    · exfalso
      apply hcC _ ⟨g, hg, rfl⟩
      rw [Metric.mem_ball]
      calc dist (g • v₀) v₀ ≤ dist (g • v₀) (g • s) + dist (g • s) v₀ := dist_triangle _ _ _
        _ = dist s v₀ + dist (g • s) v₀ := by
          rw [dist_orthogonalMulAction_smul, dist_comm]
        _ < ε + ε := add_lt_add hs.2 hgs.2
        _ ≤ c := by linarith [hε.trans (min_le_right δ (c / 2))]
  refine ⟨ε₁ / 2, half_pos hε₁, fun ε hε hεε => ?_⟩
  have hεε₁ : ε ≤ ε₁ := hεε.trans (half_le_self hε₁.le)
  refine (isSlice_iff (hv₀ ε hε)).mpr ⟨?_, ?_, hinv ε, key ε hεε₁⟩
  · intro y hy hyc
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
    have hcl : closure (V ε) ⊆ (orthogonalNormal I ρ v₀ : Set _) ∩ Metric.closedBall v₀ ε :=
      closure_minimal (inter_subset_inter_right _ Metric.ball_subset_closedBall)
        ((Submodule.isClosed_of_finiteDimensional _).inter Metric.isClosed_closedBall)
    have hy₁ : y ∈ V ε₁ := ⟨(hcl hyc).1, lt_of_le_of_lt (hcl hyc).2
      (hεε.trans_lt (half_lt_self hε₁))⟩
    have hgH : g ∈ stabilizer G v₀ := by
      have := key ε₁ le_rfl g⁻¹ y hy₁ (hmono ε ε₁ hεε₁ hg)
      simpa using Subgroup.inv_mem _ this
    refine ⟨(hcl hyc).1, ?_⟩
    rw [Metric.mem_ball, ← smul_inv_smul g y, ← show g • v₀ = v₀ from hgH,
      dist_orthogonalMulAction_smul]
    exact hg.2
  · have hR := (hemb ε (hεε₁.trans (min_le_left _ _))).isOpen_range
    have heq : (univ : Set G) • V ε = (univ : Set G) • range (fun p : range σ × V ε =>
        (p.1 : G) • (p.2 : EuclideanSpace ℝ (Fin n))) := by
      refine Subset.antisymm (smul_subset_smul_left fun w hw =>
        ⟨(⟨1, h1σ⟩, ⟨w, hw⟩), one_smul G w⟩) ?_
      rintro _ ⟨g, -, _, ⟨p, rfl⟩, rfl⟩
      exact ⟨g * p.1, mem_univ _, p.2, p.2.2, mul_smul _ _ _⟩
    rw [heq]
    exact hR.smul_left

/-- **The tube of normal balls.** For an orthogonal action of a compact Lie group on `ℝⁿ` and all
sufficiently small `ε > 0`, the map `G ×_H V_ε → ℝⁿ`, `[g, v] ↦ g(v)`, is a homeomorphism onto the
open neighborhood `G(V_ε)` of `G(v₀)` (Bredon, *Introduction to Compact Transformation Groups*,
Corollary II.5.2 (p. 85)). -/
theorem exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall [CompactSpace G]
    (hρ : Continuous ρ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsOpenEmbedding (TwistedProduct.twistedSMul (subMulActionOfSMulSubset (stabilizer G v₀)
        (orthogonalNormalBall I ρ v₀ ε) (smul_orthogonalNormalBall_subset I ρ hρ v₀ ε))) ∧
      range (TwistedProduct.twistedSMul (subMulActionOfSMulSubset (stabilizer G v₀)
        (orthogonalNormalBall I ρ v₀ ε) (smul_orthogonalNormalBall_subset I ρ hρ v₀ ε))) =
        (univ : Set G) • orthogonalNormalBall I ρ v₀ ε ∧
      IsOpen ((univ : Set G) • orthogonalNormalBall I ρ v₀ ε) ∧
      orbit G v₀ ⊆ (univ : Set G) • orthogonalNormalBall I ρ v₀ ε := by
  let _ := orthogonalMulAction ρ
  obtain ⟨ε₀, hε₀, h⟩ := exists_isSlice_orthogonalNormalBall I ρ hρ v₀
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨-, hS, ht⟩ := h ε hε hεε
  have hrange := TwistedProduct.range_twistedSMul (subMulActionOfSMulSubset (stabilizer G v₀)
    (orthogonalNormalBall I ρ v₀ ε) (smul_orthogonalNormalBall_subset I ρ hρ v₀ ε))
  refine ⟨ht.isOpenEmbedding, hrange, ?_, ht.subset_range.trans hrange.subset⟩
  have hopen := ht.isOpenEmbedding.isOpen_range
  rw [hrange] at hopen
  exact hopen

/-- **The retraction onto an orbit.** For an orthogonal action of a compact Lie group on `ℝⁿ` and
all sufficiently small `ε > 0`, `g(v) ↦ g(v₀)` (`v ∈ V_ε`) is a well-defined equivariant
retraction `G(V_ε) → G(v₀)` (Bredon, *Introduction to Compact Transformation Groups*, Corollary
II.5.3 (p. 86)). -/
theorem exists_retraction_orthogonalNormalBall [CompactSpace G] (hρ : Continuous ρ)
    (v₀ : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ r : C(saturation G (orthogonalNormalBall I ρ v₀ ε), orbit G v₀),
        (∀ (g : G) (y : saturation G (orthogonalNormalBall I ρ v₀ ε)), r (g • y) = g • r y) ∧
        (∀ (y : saturation G (orthogonalNormalBall I ρ v₀ ε)) (g : G)
          (w : EuclideanSpace ℝ (Fin n)), w ∈ orthogonalNormalBall I ρ v₀ ε →
            (y : EuclideanSpace ℝ (Fin n)) = g • w → (r y : EuclideanSpace ℝ (Fin n)) = g • v₀) ∧
        ∀ (y : saturation G (orthogonalNormalBall I ρ v₀ ε))
          (hy : (y : EuclideanSpace ℝ (Fin n)) ∈ orbit G v₀), r y = ⟨y, hy⟩ := by
  let _ := orthogonalMulAction ρ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨ε₀, hε₀, h⟩ := exists_isSlice_orthogonalNormalBall I ρ hρ v₀
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨r, hequi, horbit, hfib⟩ := (h ε hε hεε).exists_retraction
  refine ⟨r, hequi, fun y g w hw hy => ?_, horbit⟩
  have hy' : y = g • (⟨w, subset_saturation _ hw⟩ : saturation G (orthogonalNormalBall I ρ v₀ ε)) :=
    Subtype.ext hy
  rw [hy', hequi, (hfib _).mpr hw]
  rfl

end Lie

end TopComb
