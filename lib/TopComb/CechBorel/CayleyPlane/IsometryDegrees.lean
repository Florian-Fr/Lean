module

public import TopComb.Cech.DoubleCoverLinear
public import TopComb.CechBorel.CayleyPlane.HopfSpaceRing

/-!
# Linear isometries and the top group of the unit disk

Let `V` be a real inner product space of dimension `n ≥ 1` with unit disk `D`, and `R` a commutative
ring. A linear isometry `φ` of `V` acts on `Ȟⁿ(D, ∂D; R)` by its determinant `±1`
(`TopComb.KTheory.exists_relPull_eq_det_smul`): it is a product of reflections, and a reflection
exchanges two half spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Metric Module OnePoint TopComb.Cech
open scoped RealInnerProductSpace

namespace TopComb.KTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Type} [CommRing R] {n : ℕ}

/-- The map of the unit disk given by a linear isometry. -/
def isometryDisk (φ : V ≃ₗᵢ[ℝ] V) (b : UnitDisk V) : UnitDisk V :=
  ⟨φ b, mem_closedBall_zero_iff.2 (by
    rw [φ.norm_map]
    exact norm_le_one_of_unitDisk b)⟩

omit [FiniteDimensional ℝ V] in
theorem continuous_isometryDisk (φ : V ≃ₗᵢ[ℝ] V) : Continuous (isometryDisk φ) :=
  (φ.continuous.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ V] in
theorem isometryDisk_boundary (φ : V ≃ₗᵢ[ℝ] V) :
    unitDiskBoundary V ⊆ isometryDisk φ ⁻¹' unitDiskBoundary V := fun b hb =>
  (φ.norm_map (b : V)).trans hb

/-- A reflection in a hyperplane acts on `Ȟⁿ(D, ∂D; R)`, `n = dim V`, as the multiplication
by `-1`. -/
theorem relPull_reflection (hV : finrank ℝ V = n) {v : V} (hv : v ≠ 0)
    (e : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n) :
    relPull R (continuous_isometryDisk (ℝ ∙ v)ᗮ.reflection)
      (isometryDisk_boundary (ℝ ∙ v)ᗮ.reflection) n e = -e := by
  let M := Smith.fieldCoeff.{0, 0} R
  let r := (ℝ ∙ v)ᗮ.reflection
  let ρ : V ≃ₜ V := r.toHomeomorph
  have hr : ∀ w, ⟪v, r w⟫ = -⟪v, w⟫ := fun w => by
    rw [← r.inner_map_map, (ℝ ∙ v)ᗮ.reflection_reflection,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left]
  have hcv : Continuous fun y : V => ⟪v, y⟫ := continuous_const.inner continuous_id
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  have : SecondCountableTopology V := secondCountable_of_proper
  have hY : IsLocallyEuclidean n V := isLocallyEuclidean_iff.2 fun x =>
    hV ▸ isLocallyEuclideanAt_of_chartedSpace (E := V) x
  -- the reflection acts by `-1` on `Ȟⁿ(S^V, ∞)`
  have key : ∀ y : RelCohomology R (OnePoint V) {∞} n,
      relPull R ρ.onePointCongr.continuous (singleton_infty_subset_preimage_onePointCongr ρ) n y =
        -y := cohomologyMap_onePointCongr_eq_neg M hY ρ
      (P := {y | 0 < ⟪v, y⟫}) (N := {y | ⟪v, y⟫ < 0})
      (isOpen_lt continuous_const hcv) (isOpen_lt hcv continuous_const)
      (disjoint_left.2 fun p (h1 : 0 < _) (h2 : _ < 0) => lt_asymm h1 h2)
      ⟨v, hvv⟩ ⟨-v, by rw [mem_ofPred_eq, inner_neg_right]; linarith⟩
      (fun y (hy : 0 < ⟪v, r y⟫) => by
        rw [hr] at hy
        rw [mem_ofPred_eq]
        linarith)
      (fun y (hy : ⟪v, r y⟫ < 0) => by
        rw [hr] at hy
        rw [mem_ofPred_eq]
        linarith)
      fun y hP hN => Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2
          (le_antisymm (not_lt.1 hP) (not_lt.1 hN)))
  have hρ : onePointBallCompl (0 : V) 1 ⊆ ρ.onePointCongr ⁻¹' onePointBallCompl (0 : V) 1 := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact hx
    | coe c =>
      refine coe_mem_onePointBallCompl.2 ?_
      have h := coe_mem_onePointBallCompl.1 hx
      rw [sub_zero] at h ⊢
      exact h.trans (r.norm_map c).ge
  obtain ⟨z, rfl⟩ := (bijective_relPull_coe (R := R) (V := V) n).2 e
  have h1 : relPull R ρ.onePointCongr.continuous hρ n z = -z := by
    have hb : Function.Bijective (relForget (R := R)
        (singleton_infty_subset_onePointBallCompl (0 : V) 1) n) := by
      have h := bijective_restrictMap_onePointBallCompl M (0 : V) one_pos n
      have e : relForget (R := R) (singleton_infty_subset_onePointBallCompl (0 : V) 1) n =
          (cohomologyMapOfSubset PUnit.{1} .rel
            (singleton_infty_subset_onePointBallCompl (0 : V) 1) M n).hom :=
        congrArg ModuleCat.Hom.hom (cohomologyMap_id_eq_cohomologyMapOfSubset _ n _ _)
      rw [e]
      exact h
    refine hb.1 ?_
    rw [map_neg, ← key]
    have hi := singleton_infty_subset_preimage_onePointCongr ρ
    exact (relPull_relPull (A := {∞}) continuous_id ρ.onePointCongr.continuous
      ρ.onePointCongr.continuous (fun _ => rfl) (singleton_infty_subset_onePointBallCompl _ _) hρ
      (fun x hx => hρ (singleton_infty_subset_onePointBallCompl _ _ hx)) z).trans
      (relPull_relPull (A := {∞}) ρ.onePointCongr.continuous continuous_id
        ρ.onePointCongr.continuous (fun _ => rfl) hi
        (singleton_infty_subset_onePointBallCompl _ _) _ z).symm
  rw [← map_neg, ← h1]
  have hc : Continuous fun b : UnitDisk V => ((r b : V) : OnePoint V) :=
    OnePoint.continuous_coe.comp (r.continuous.comp continuous_subtype_val)
  have hc' : unitDiskBoundary V ⊆ (fun b : UnitDisk V => ((r b : V) : OnePoint V)) ⁻¹'
      onePointBallCompl (0 : V) 1 := fun b hb =>
    coe_boundary_subset (isometryDisk_boundary r hb)
  exact (relPull_relPull (continuous_isometryDisk r) _ hc (fun _ => rfl)
    (isometryDisk_boundary r) _ hc' z).trans
      (relPull_relPull _ ρ.onePointCongr.continuous hc (fun _ => rfl) _ hρ hc' z).symm

/-- **Linear isometries act on the top group of the disk by the determinant**: for a linear
isometry `φ` of `V`, `dim V = n`, there is an integer `a` with `a = det φ` such that `φ` acts on
`Ȟⁿ(D, ∂D; R)` as the multiplication by `a`, for every commutative ring `R`. -/
theorem exists_relPull_eq_det_smul (hV : finrank ℝ V = n) (φ : V ≃ₗᵢ[ℝ] V) :
    ∃ a : ℤ, (a : ℝ) = LinearMap.det (φ.toLinearEquiv : V →ₗ[ℝ] V) ∧
      ∀ e : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n,
        relPull R (continuous_isometryDisk φ) (isometryDisk_boundary φ) n e = (a : R) • e := by
  obtain ⟨l, -, rfl⟩ := φ.reflections_generate_dim
  induction l with
  | nil =>
    refine ⟨1, ?_, fun e => ?_⟩
    · rw [Int.cast_one]
      exact (LinearMap.det_id (M := V) (A := ℝ)).symm
    · rw [Int.cast_one, one_smul]
      exact relPull_eq_self _ (fun _ => rfl) _ e
  | cons v l ih =>
    obtain ⟨a, ha, haΦ⟩ := ih
    rw [List.map_cons, List.prod_cons]
    set ψ := (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    have hdet : ∀ φ₁ φ₂ : V ≃ₗᵢ[ℝ] V,
        LinearMap.det ((φ₁ * φ₂).toLinearEquiv : V →ₗ[ℝ] V) =
          LinearMap.det (φ₁.toLinearEquiv : V →ₗ[ℝ] V) *
            LinearMap.det (φ₂.toLinearEquiv : V →ₗ[ℝ] V) := fun φ₁ φ₂ => by
      rw [← LinearMap.det_comp]
      rfl
    obtain rfl | hv := eq_or_ne v 0
    · have hr : (ℝ ∙ (0 : V))ᗮ.reflection = 1 := by
        ext w
        exact Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [hr, one_mul]
      exact ⟨a, ha, haΦ⟩
    · refine ⟨a * (-1), ?_, fun e => ?_⟩
      · rw [hdet, ← ha, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton hv]
        push_cast
        ring
      · refine (relPull_relPull (continuous_isometryDisk ψ)
          (continuous_isometryDisk (ℝ ∙ v)ᗮ.reflection) (continuous_isometryDisk _)
          (fun _ => rfl) (isometryDisk_boundary ψ) (isometryDisk_boundary _) _ e).symm.trans ?_
        rw [relPull_reflection hV hv, haΦ, smul_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
          mul_neg_one, neg_smul]

end TopComb.KTheory
