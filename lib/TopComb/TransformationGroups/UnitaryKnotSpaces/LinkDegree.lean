module

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TopComb.Homotopy.Sphere
public import TopComb.TransformationGroups.UnitaryKnotSpaces.HomologyEquivalence
public import TopComb.TransformationGroups.UnitaryKnotSpaces.Local

/-!
# The degree of a map to the sphere on a homology equivalence

Let `S^d` be the unit sphere of `E = ℝ ⊕ K`, `K = ℂ` or `ℍ`, and let `ℓ : S^d → Y` be an integral
homology equivalence to a space of CW type. By Hopf's theorem the maps `γ : Y → S^d` are classified
up to homotopy by the degree of `γ ∘ ℓ` (`TopComb.UnitaryKnot.homotopic_iff_linkDegree`), and every
integer is a degree (`TopComb.UnitaryKnot.exists_comp_link_homotopic`). A map with a right
inverse up to homotopy has the degree `±1` (`TopComb.UnitaryKnot.isUnit_linkDegree`), and the
self-maps of `S^d` of degree `±1` are homotopic to linear isometries
(`TopComb.UnitaryKnot.exists_homotopic_isometrySphere`).
-/

@[expose] public section

noncomputable section

open Set Metric Function Topology Module TauCeti

namespace TopComb.UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K]

variable (K) in
theorem finite_scalars : Module.Finite ℝ K := Module.finite_of_finrank_pos
  (two_pos.trans_le (UnitaryScalars.two_le (K := K)))

attribute [local instance] finite_scalars

variable (K) in
theorem two_lt_finrank_eSpace : 2 < finrank ℝ (ESpace K) := by
  rw [finrank_eSpace]
  exact Nat.lt_succ_of_le UnitaryScalars.two_le

variable (K) in
/-- The unit sphere of `ℝ ⊕ K` is simply connected. -/
theorem simplyConnectedSpace_eSphere : SimplyConnectedSpace (ESphere K) :=
  simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank]
    exact_mod_cast two_lt_finrank_eSpace K) 0 zero_le_one

/-! ### Linear isometries of `ℝ ⊕ K` -/

/-- **The degree of a linear isometry** is the sign of its determinant. -/
theorem sphereDegree_isometrySphere (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K) :
    (isometrySphere ρ).sphereDegree =
      SignType.sign (LinearMap.det (ρ.toLinearEquiv : ESpace K →ₗ[ℝ] ESpace K)) := by
  obtain ⟨φ⟩ := UnitaryScalars.isometry (K := K)
  let Φ : ESpace K ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ K))) :=
    .withLpProdCongr 2 (.refl ℝ ℝ) φ
  let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ K))) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ K))) := (Φ.symm.trans ρ).trans Φ
  let s : ESphere K ≃ₜ sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ K)))) 1 :=
    { toFun := fun x => ⟨Φ x, by simp⟩
      invFun := fun x => ⟨Φ.symm x, by simp⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 := ContinuousMap.sphereDegree_unitSphereMap u.toLinearIsometry
  have h2 := (isometrySphere ρ).sphereDegree_conj_homeomorph s
  rw [← h2]
  refine (congrArg ContinuousMap.sphereDegree ?_).trans (h1.trans ?_)
  · exact ContinuousMap.ext fun x => Subtype.ext (u.toLinearIsometry.coe_unitSphereMap_apply x).symm
  · have h3 := LinearMap.det_conj (ρ.toLinearEquiv : ESpace K →ₗ[ℝ] ESpace K) Φ.toLinearEquiv
    rw [← h3]
    rfl

/-- The linear isometry `(t, w) ↦ (a t, b w)` of `ℝ ⊕ K`. -/
def prodIsometry (a : ℝ ≃ₗᵢ[ℝ] ℝ) (b : K ≃ₗᵢ[ℝ] K) : ESpace K ≃ₗᵢ[ℝ] ESpace K :=
  .withLpProdCongr 2 a b

theorem sphereDegree_prodIsometry (a : ℝ ≃ₗᵢ[ℝ] ℝ) (b : K ≃ₗᵢ[ℝ] K) :
    (isometrySphere (prodIsometry a b)).sphereDegree =
      SignType.sign (LinearMap.det (a.toLinearEquiv : ℝ →ₗ[ℝ] ℝ) *
        LinearMap.det (b.toLinearEquiv : K →ₗ[ℝ] K)) := by
  rw [sphereDegree_isometrySphere, ← LinearMap.det_prodMap,
    ← LinearMap.det_conj _ (WithLp.linearEquiv 2 ℝ (ℝ × K))]
  rfl

variable (K) in
/-- **The reflection** `(t, w) ↦ (-t, w)` of `ℝ ⊕ K`. -/
def reflectE : ESpace K ≃ₗᵢ[ℝ] ESpace K := prodIsometry (.neg ℝ) (.refl ℝ K)

variable (K) in
theorem sphereDegree_reflectE : (isometrySphere (reflectE K)).sphereDegree = -1 := by
  have h : LinearMap.det ((LinearIsometryEquiv.neg ℝ (E := ℝ)).toLinearEquiv : ℝ →ₗ[ℝ] ℝ) = -1 := by
    have : ((LinearIsometryEquiv.neg ℝ (E := ℝ)).toLinearEquiv : ℝ →ₗ[ℝ] ℝ) =
        (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x => by simp
    rw [this, LinearMap.det_smul]
    simp
  have h' : LinearMap.det ((LinearIsometryEquiv.refl ℝ K).toLinearEquiv : K →ₗ[ℝ] K) = 1 :=
    LinearMap.det_id
  rw [reflectE, sphereDegree_prodIsometry, h, h']
  simp

/-- **Self-maps of `S^d` of degree `±1` are homotopic to linear isometries**. -/
theorem exists_homotopic_isometrySphere {g : C(ESphere K, ESphere K)} (hg : IsUnit g.sphereDegree) :
    ∃ ρ, g.Homotopic (isometrySphere ρ) := by
  have h2 := (two_lt_finrank_eSpace K).le
  have h1 : isometrySphere (.refl ℝ (ESpace K)) = .id _ := rfl
  obtain h | h := Int.isUnit_iff.1 hg
  · exact ⟨.refl ℝ _, (ContinuousMap.homotopic_iff_sphereDegree_eq h2).2 (by
      rw [h, h1, ContinuousMap.sphereDegree_id])⟩
  · exact ⟨reflectE K, (ContinuousMap.homotopic_iff_sphereDegree_eq h2).2 (by
      rw [h, sphereDegree_reflectE])⟩

/-! ### The degree on a homology equivalence -/

variable {Y : Type} [TopologicalSpace Y] {ℓ : C(ESphere K, Y)}

variable (K) in
/-- `H_d(S^d; ℤ) ≅ ℤ`. -/
theorem nonempty_homology_eSphere_equiv {m : ℕ} (hm : finrank ℝ (ESpace K) = m + 2) :
    Nonempty
    (((singularChains ℤ).obj (TopCat.of (ESphere K))).homology (m + 1) ≃ₗ[ℤ] ℤ) := by
  let L : ESpace K ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    .ofFinrankEq (by rw [hm, finrank_euclideanSpace_fin])
  let R := ModuleCat.of ℤ ℤ
  let e₁ := LinearEquiv.ofBijective _
    ((unitSphereHomeomorph L).toHomotopyEquiv.bijective_singularHomologyMap ℤ (m + 1))
  let e₂ := ((reducedSingularHomologySuccIso R m).app (TopCat.of
    (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))).symm ≪≫
      reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin (m + 1 + 1)) ℝ)
  exact ⟨e₁.trans e₂.toLinearEquiv⟩

/-- **A map with a right inverse up to homotopy has degree `±1`.** -/
theorem isUnit_linkDegree (hℓ : IntHomologyEquivalence ℓ) {γ : C(Y, ESphere K)}
    {φ : C(ESphere K, Y)} (h : (γ.comp φ).Homotopic (.id _)) :
    IsUnit (γ.comp ℓ).sphereDegree := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ (ESpace K) = m + 2 :=
    ⟨finrank ℝ (ESpace K) - 2, by have := two_lt_finrank_eSpace K; lia⟩
  obtain ⟨Q⟩ := nonempty_homology_eSphere_equiv K hm
  have h1 : ∀ x, γ.singularHomologyMap ℤ (m + 1) (φ.singularHomologyMap ℤ (m + 1) x) = x :=
    fun x => by
      rw [← ContinuousMap.singularHomologyMap_comp,
        ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (m + 1) h,
        ContinuousMap.singularHomologyMap_id]
  have hd := (γ.comp ℓ).singularHomologyMap_eq_sphereDegree_smul hm
  obtain ⟨y, hy⟩ := (hℓ (m + 1)).2 (φ.singularHomologyMap ℤ (m + 1) (Q.symm 1))
  have h2 : (γ.comp ℓ).sphereDegree • y = Q.symm 1 := by
    rw [← h1 (Q.symm 1), ← hy, ← ContinuousMap.singularHomologyMap_comp, hd]
    rfl
  have h3 := congrArg Q h2
  rw [map_zsmul, Q.apply_symm_apply, smul_eq_mul] at h3
  exact IsUnit.of_mul_eq_one _ h3

section Classification

variable [CWType Y]

/-- **Maps to the sphere are classified by the degree on a homology equivalence.** -/
theorem homotopic_iff_linkDegree (hℓ : IntHomologyEquivalence ℓ) {γ γ' : C(Y, ESphere K)} :
    γ.Homotopic γ' ↔ (γ.comp ℓ).sphereDegree = (γ'.comp ℓ).sphereDegree := by
  have := simplyConnectedSpace_eSphere K
  rw [← ContinuousMap.homotopic_iff_sphereDegree_eq (two_lt_finrank_eSpace K).le]
  exact ⟨fun h => h.comp (.refl ℓ), hℓ.bijective_comp.2 γ γ'⟩

/-- **Every self-map of the sphere is the restriction of a map of `Y`**, up to homotopy. -/
theorem exists_comp_link_homotopic (hℓ : IntHomologyEquivalence ℓ) (g : C(ESphere K, ESphere K)) :
    ∃ γ : C(Y, ESphere K), (γ.comp ℓ).Homotopic g :=
  have := simplyConnectedSpace_eSphere K
  hℓ.bijective_comp.1 g

end Classification

end TopComb.UnitaryKnot
