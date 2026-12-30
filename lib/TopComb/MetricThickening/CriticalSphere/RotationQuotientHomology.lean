module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.Geometry.Manifold.ModelTransport.Finrank
public import TauCeti.Topology.Grassmannian.SphereBundle.Basic

public section

/-!
# Homology above the dimension of the simplex rotation quotient

The local trivializations of the bundle `SO(m) → SO(m+1) → Sᵐ` give charts on
`SO(n+1)` of dimension `(n+1).choose 2`. The quotient by the finite subgroup
of simplex rotations inherits charts from the quotient covering. The homology
shift in Remark 5.6 then gives vanishing above the shifted manifold dimension.

Over the rationals, the covering transfer identifies the quotient homology
with the homology of the rotation group. Every deck transformation is a
right translation in the path-connected rotation group.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory Limits Matrix Metric Module Set TauCeti
open TopComb TopComb.Discontinuity

namespace TopComb.CriticalSphere

open RegularFrame

private abbrev RotationModel (n : ℕ) := EuclideanSpace ℝ (Fin ((n + 1).choose 2))

private theorem finite_simplexRotationGroup (n : ℕ) :
    (simplexRotationGroup n : Set (Rotation n)).Finite :=
  Set.finite_range (alternatingRotation n)

@[instance_reducible]
private def rotationChartedSpace (n : ℕ) :
    ChartedSpace (RotationModel n) (Rotation n) := by
  induction n with
  | zero =>
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    letI : Subsingleton (Rotation 0) := ⟨fun a b => by
      apply Subtype.ext
      ext i j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      calc
        a.val i i = a.val.det := (Matrix.det_eq_elem_of_subsingleton a.val i).symm
        _ = 1 := a.2.2
        _ = b.val.det := b.2.2.symm
        _ = b.val i i := Matrix.det_eq_elem_of_subsingleton b.val i⟩
    letI : Unique (RotationModel 0) := by
      change Unique (EuclideanSpace ℝ (Fin 0))
      exact uniqueOfSubsingleton 0
    exact ChartedSpace.ofDiscreteTopology
  | succ n ih =>
    let B := sphere (0 : EuclideanSpace ℝ (Fin (1 + (n + 1)))) 1
    let EB := EuclideanSpace ℝ (Fin (n + 1))
    letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
    letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + (n + 1)))) = (n + 1) + 1) :=
      ⟨by simp [Nat.add_comm]⟩
    letI : ChartedSpace EB B := inferInstanceAs
      (ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (sphere (0 : EuclideanSpace ℝ (Fin (1 + (n + 1)))) 1))
    letI : ChartedSpace (RotationModel n) (Rotation n) := ih
    let p : specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ → B :=
      specialOrthogonalSphereMap (n + 1)
    have hchart (a : specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) :
        ∃ c : OpenPartialHomeomorph (specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ)
            (EB × RotationModel n), a ∈ c.source := by
      obtain ⟨e, he⟩ := exists_trivialization_specialOrthogonalSphereMap (p a)
      have ha : a ∈ e.source := e.mem_source.mpr (by
        rw [he]
        exact ne_neg_of_mem_unit_sphere ℝ (p a))
      refine ⟨e.toOpenPartialHomeomorph.trans
        ((chartAt EB (e a).1).prod (chartAt (RotationModel n) (e a).2)), ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ha, mem_chart_source EB _, mem_chart_source (RotationModel n) _⟩
    choose c hc using hchart
    letI : ChartedSpace (EB × RotationModel n)
        (specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) :=
      ⟨range c, c, hc, fun a => ⟨a, rfl⟩⟩
    have hdim : finrank ℝ (EB × RotationModel n) = finrank ℝ (RotationModel (n + 1)) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin, EB, RotationModel]
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    have := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EB × RotationModel n)
      (E' := RotationModel (n + 1)) (specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) hdim
    rwa [Nat.add_comm 1 (n + 1)] at this

/-- Charts on the simplex rotation quotient, obtained from its finite covering by `SO(n+1)`. -/
@[instance_reducible]
def rotationQuotientChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin ((n + 1).choose 2))) (SimplexRotationQuotient n) := by
  letI : ChartedSpace (RotationModel n) (Rotation n) := rotationChartedSpace n
  let h := (simplexRotationGroup n).isQuotientCoveringMap (finite_simplexRotationGroup n).isDiscrete
  exact h.isCoveringMap.isLocalHomeomorph.chartedSpace h.surjective

/-- The integral homology of the simplex rotation quotient vanishes above the dimension of
`SO(n+1)`. -/
theorem isZero_rotationQuotientHomology_of_dim_lt (n j : ℕ) (hj : (n + 1).choose 2 < j) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology j) := by
  let : ChartedSpace (RotationModel n) (SimplexRotationQuotient n) :=
    rotationQuotientChartedSpace n
  let : T2Space (SimplexRotationQuotient n) := (simplexModuliHomeomorph n).symm.t2Space
  exact isZero_singularHomology_of_lt (E := RotationModel n) (ModuleCat.of ℤ ℤ)
    (by simp [RotationModel]) hj

/-- The integral homology of the geodesic critical thickening vanishes above the dimension
of the rotation quotient plus the suspension shift of Remark 5.6. -/
theorem isZero_criticalGeodesicSphereHomology_of_dim_lt (n j : ℕ)
    (hj : (n + 1).choose 2 + (n + 1) < j) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k + (n + 1)) + 1 := ⟨j - (n + 1) - 1, by omega⟩
  exact (isZero_rotationQuotientHomology_of_dim_lt n (k + 1) (by omega)).of_iso
    (criticalGeodesicSphereHomologySuccIso n k)

/-- The integral homology of the chordal critical thickening vanishes above the dimension
of the rotation quotient plus the suspension shift of Remark 5.6. -/
theorem isZero_criticalChordalSphereHomology_of_dim_lt (n j : ℕ)
    (hj : (n + 1).choose 2 + (n + 1) < j) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k + (n + 1)) + 1 := ⟨j - (n + 1) - 1, by omega⟩
  exact (isZero_rotationQuotientHomology_of_dim_lt n (k + 1) (by omega)).of_iso
    (criticalChordalSphereHomologySuccIso n k)

/-- The quotient projection induces an isomorphism on rational singular homology in
every degree. -/
def rotationQuotientRationalHomologyIso (n j : ℕ) :
    ((singularChains ℚ).obj (TopCat.of (Rotation n))).homology j ≅
      ((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology j := by
  classical
  let K := Rotation n
  let G := (simplexRotationGroup n).op
  letI : Finite (simplexRotationGroup n) := Set.finite_coe_iff.mpr (finite_simplexRotationGroup n)
  letI : Finite G := Finite.of_equiv _ (simplexRotationGroup n).equivOp
  letI : Fintype G := Fintype.ofFinite G
  let d := Fintype.card G
  let R := ModuleCat.of ℚ ℚ
  let Q := SimplexRotationQuotient n
  let p : TopCat.of K ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  let hG : IsQuotientCoveringMap p G :=
    (simplexRotationGroup n).isQuotientCoveringMap (finite_simplexRotationGroup n).isDiscrete
  let f := SSet.homologyMap (TopCat.toSSet.map p) R j
  let transfer := hG.isCoveringMap.singularTransfer (p := p) hG.finite_fiber R
  let t := HomologicalComplex.homologyMap transfer j
  have htf : t ≫ f = d • 𝟙 _ :=
    hG.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hG.finite_fiber R
      (fun b => by
        obtain ⟨a, ha⟩ := hG.surjective b
        rw [Nat.card_congr (hG.fiberEquivGroup ⟨a, ha⟩), Nat.card_eq_fintype_card]) j
  let act (g : G) : TopCat.of K ⟶ TopCat.of K :=
    TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩
  have hact (g : G) : SSet.homologyMap (TopCat.toSSet.map (act g)) R j = 𝟙 _ := by
    let γ : Path (MulOpposite.unop (g : Kᵐᵒᵖ)) (1 : K) :=
      PathConnectedSpace.somePath _ _
    let H : TopCat.Homotopy (act g) (𝟙 (TopCat.of K)) :=
      { toFun := fun z => z.2 * γ z.1
        continuous_toFun := continuous_snd.mul (γ.continuous.comp continuous_fst)
        map_zero_left := fun x => by
          change x * γ 0 = x * MulOpposite.unop (g : Kᵐᵒᵖ)
          rw [γ.source]
        map_one_left := fun x => by
          change x * γ 1 = x
          rw [γ.target, mul_one] }
    have h := H.congr_homologyMap_singularChainComplexFunctor R j
    rw [singularChainComplexFunctor_obj_map, singularChainComplexFunctor_obj_map] at h
    change SSet.homologyMap (TopCat.toSSet.map (act g)) R j =
      SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of K))) R j at h
    rw [TopCat.toSSet.map_id, SSet.homologyMap_id] at h
    exact h
  have hft : f ≫ t = d • 𝟙 _ := by
    change HomologicalComplex.homologyMap _ j ≫ HomologicalComplex.homologyMap _ j = _
    rw [← HomologicalComplex.homologyMap_comp, hG.chainComplexMap_comp_singularTransfer R]
    change (HomologicalComplex.homologyFunctor _ _ j).map (∑ g : G,
      SSet.chainComplexMap (TopCat.toSSet.map (act g)) R) = _
    rw [Functor.map_sum]
    change (∑ g : G, SSet.homologyMap (TopCat.toSSet.map (act g)) R j) = _
    simp only [hact, Finset.sum_const, Finset.card_univ, d]
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul (V : ModuleCat ℚ) : IsIso (d • 𝟙 V) := by
    apply CategoryTheory.Linear.isIso_of_smul_eq_id (c := (d : ℚ)⁻¹)
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hd, one_smul]
  letI := hmul ((TopCat.toSSet.obj (TopCat.of K)).homology R j)
  letI := hmul ((TopCat.toSSet.obj (TopCat.of Q)).homology R j)
  letI : Mono f := mono_of_mono_fac hft
  letI : Epi f := epi_of_epi_fac htf
  letI : IsIso f := isIso_of_mono_of_epi f
  exact @asIso _ _ _ _ f ‹IsIso f›

end TopComb.CriticalSphere
