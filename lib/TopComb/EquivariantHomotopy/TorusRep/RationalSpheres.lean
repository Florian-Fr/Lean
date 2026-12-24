module

public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.SmithGysinRank
public import TopComb.Cech.ManifoldTopDegree
public import TopComb.Cech.Homotopy
public import TopComb.EquivariantHomotopy.HomotopySpheres

/-!
# Homotopy spheres are rational Čech cohomology spheres

A compact Hausdorff space of the homotopy type of the sphere `Sⁿ`, `n ≥ 0`, is a rational Čech
cohomology `n`-sphere. For `n ≥ 1` the argument is that of `TopComb.Cech.UnitSpheres` for `𝔽_p`.
-/

@[expose] public section

noncomputable section

open Set Topology Module CategoryTheory Limits OnePoint

namespace TopComb.TorusRep

open Cech

universe u

/-- **The rational Čech cohomology of a point in degree `0`** has rank at most `1`. -/
theorem rankENat_cohomology_point_le_rat :
    rankENat ℚ
      (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} ℚ) 0) ≤ 1 := by
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} ℚ) 0)
  refine le_of_eq_of_le (rankENat_congr (asIso (colimit.ι (cohomologyDiagram PUnit.{1}
    PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} ℚ) 0)
      pointCovering)).toLinearEquiv).symm ?_
  rw [cohomologyDiagram_obj, Smith.relCohomology]
  simp only [Smith.rankENat_cohomology_eq]
  have := subsingleton_vertex_point pointCovering.{u}
  have hcell : Subsingleton (Smith.RelCell pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) 0) := ⟨fun c d => by
    refine Smith.RelCell.cell_injective (AbstractSimplicialComplex.RealizationCell.ext ?_)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.cell.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp d.cell.2
    rw [ha, hb, Subsingleton.elim a b]⟩
  set C := Smith.relChainComplex pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅)
    ℚ
  rw [rankENat_congr C.isoHomologyι₀.toLinearEquiv]
  have hsurj : Function.Surjective (C.pOpcycles 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine (OrderHomClass.mono Cardinal.toENat
    (LinearMap.rank_le_of_surjective _ hsurj)).trans ?_
  change Cardinal.toENat (Module.rank ℚ (Smith.RelCell pointCovering.{u}.nerve
    (pointCovering.{u}.subnerve .rel ∅) 0 →₀ ℚ)) ≤ 1
  rw [rank_finsupp_self, Cardinal.toENat_le_one, Cardinal.lift_le_one_iff,
    Cardinal.le_one_iff_subsingleton]
  exact hcell

/-- The rational Čech cohomology of a one-point subspace has rank `1` in degree `0`. -/
theorem rankENat_cohomology_singleton_rat {X : Type u} [TopologicalSpace X] (x₀ : X) :
    rankENat ℚ (cohomology PUnit.{1} ↥({x₀} : Set X) ∅ (Smith.fieldCoeff.{0, u} ℚ) 0) = 1 := by
  have : Unique ↥({x₀} : Set X) := Set.uniqueSingleton x₀
  have h := bijective_pointCohomologyMap (Y := ↥({x₀} : Set X)) (Smith.fieldCoeff.{0, u} ℚ) 0
  rw [← rankENat_congr (LinearEquiv.ofBijective _ h)]
  exact le_antisymm rankENat_cohomology_point_le_rat.{u}
    (one_le_rankENat_cohomology_point_field.{u} ℚ)

/-- **The sphere `V⁺` is a rational Čech cohomology `n`-sphere** for `dim V = n`. -/
theorem isRatCohomologySphere_onePoint {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (h : finrank ℝ V = n) :
    IsRatCohomologySphere (OnePoint V) n := by
  have htop : rankENat ℚ (cohomology PUnit.{1} (OnePoint V) {∞} (Smith.fieldCoeff.{0, u} ℚ) n) =
      1 := by
    rw [rankENat_congr (onePointSphereEquiv _ h)]
    simp [rankENat]
  have hother {i : ℕ} (hi : i ≠ n) : rankENat ℚ
      (cohomology PUnit.{1} (OnePoint V) {∞} (Smith.fieldCoeff.{0, u} ℚ) i) = 0 := by
    have := subsingleton_cohomology_onePoint (Smith.fieldCoeff.{0, u} ℚ) h hi
    rw [rankENat_eq_zero]
  intro i
  rcases i with _ | i
  · rw [rankENat_eq_add_of_shortExact (injective_restrictMap_zero _ (empty_subset _))
      (exact_closedPair₁ ({∞} : Set (OnePoint V)) _ 0 isClosed_singleton)
      (surjective_cohomologyRestriction_singleton _ (∞ : OnePoint V) 0),
      rankENat_cohomology_singleton_rat]
    by_cases hn : 0 = n
    · subst hn
      rw [htop]
      norm_num
    · rw [hother hn]
      simp [hn]
  · rw [← rankENat_congr (LinearEquiv.ofBijective _
      (bijective_restrictMap_singleton (Smith.fieldCoeff.{0, u} ℚ) (∞ : OnePoint V) i))]
    by_cases hi : i + 1 = n
    · subst hi
      rw [htop]
      simp
    · rw [hother hi]
      simp [hi]

/-- **The unit sphere** of a real inner product space of dimension `n + 1` is a rational Čech
cohomology `n`-sphere. -/
theorem isRatCohomologySphere_sphere {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) :
    IsRatCohomologySphere (Metric.sphere (0 : E) 1) n := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  exact (isRatCohomologySphere_onePoint
    (Submodule.finrank_orthogonal_span_singleton hv0)).of_homeomorph
      (onePointHyperplaneHomeoUnitSphere hv)

/-- **Homotopy spheres.** A compact Hausdorff space of the homotopy type of `Sⁿ` is a rational Čech
cohomology `n`-sphere. -/
theorem isRatCohomologySphere_of_hasIndex {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {n : ℕ} (hX : HomotopySphere.HasIndex X (n + 1)) :
    IsRatCohomologySphere X n := by
  obtain ⟨e⟩ := hX
  let E := EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))
  let ι : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] E :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let c : HomotopySphere.Model (n + 1) ≃ₜ Metric.sphere (0 : E) 1 :=
    { toFun := fun x => ⟨ι x.1, mem_sphere_zero_iff_norm.mpr
        ((ι.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.2))⟩
      invFun := fun x => ⟨ι.symm x.1, mem_sphere_zero_iff_norm.mpr
        ((ι.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.2))⟩
      left_inv := fun x => Subtype.ext (ι.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (ι.apply_symm_apply _)
      continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hE : finrank ℝ E = n + 1 := by
    rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]
  intro i
  rw [← isRatCohomologySphere_sphere hE i]
  exact rankENat_congr (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{0, u} ℚ) i
    (e.trans c.toHomotopyEquiv)).toLinearEquiv.symm

end TopComb.TorusRep
