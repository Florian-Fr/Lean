module

public import TopComb.MetricThickening.CriticalSphere.Theorem54General
public import TopComb.MetricThickening.CriticalSphere.TetrahedralFirstHomology
public import TauCeti.RepresentationTheory.SU2.Adjoint

public section

/-!
# The tetrahedral rotation quotient in Remark 5.6

The generators of the binary tetrahedral group preserve the tetrahedron with
vertices `(±1, ±1, ±1) / √3` having an even number of minus signs. The
double cover `SU(2) → SO(3)` identifies its image with the full rotational
stabilizer of that tetrahedron. Passing to coset spaces identifies the binary
tetrahedral space form with the rotation quotient in Theorem 5.4 for `n = 2`.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory Matrix Quaternion Real TauCeti TauCeti.SU2
open TopComb TopComb.Discontinuity
open scoped Classical ContinuousMap Matrix RealInnerProductSpace

namespace TopComb.CriticalSphere

open RegularFrame

private def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private def unscaledVertex (i : Fin 4) : SphereAmbient 2 := WithLp.toLp 2 (signs i)

private theorem inner_unscaledVertex (i j : Fin 4) :
    ⟪unscaledVertex i, unscaledVertex j⟫ = if i = j then 3 else -1 := by
  simp only [unscaledVertex, EuclideanSpace.inner_toLp_toLp]
  fin_cases i <;> fin_cases j <;>
    norm_num [signs, dotProduct,
      Fin.sum_univ_three]

private def scale : ℝ := (Real.sqrt 3)⁻¹

private theorem scale_sq : scale ^ 2 = 1 / 3 := by
  rw [scale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]

private def ambientVertex (i : Fin 4) : SphereAmbient 2 := scale • unscaledVertex i

private theorem inner_ambientVertex (i j : Fin 4) :
    ⟪ambientVertex i, ambientVertex j⟫ = if i = j then 1 else -1 / 3 := by
  rw [ambientVertex, ambientVertex, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← pow_two, scale_sq, inner_unscaledVertex]
  split_ifs <;> norm_num

private def vertex (i : Fin 4) : AngSphere (SphereAmbient 2) :=
  AngSphere.ofSphere ⟨ambientVertex i, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hi := inner_ambientVertex i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hi.trans (one_pow 2).symm)⟩

private theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  by_contra hn
  have he : ambientVertex i = ambientVertex j :=
    congrArg (fun x : AngSphere (SphereAmbient 2) => (x : SphereAmbient 2)) h
  have hij := inner_ambientVertex i j
  rw [ite_eq_right hn, ← he, inner_ambientVertex, ite_eq_left rfl] at hij
  norm_num at hij

private theorem vertices_regular : IsRegularSphereSimplex (Finset.univ.image vertex) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ vertex_injective]
    simp [SphereAmbient]
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg vertex h)
    change ⟪ambientVertex i, ambientVertex j⟫ = _
    simpa [SphereAmbient, hij] using inner_ambientVertex i j

private def tetrahedronLaw : zeroMeanLaws (SphereAmbient 2) :=
  regularUniformLawOfFace (by simp [SphereAmbient]) _ (by
    refine ⟨Finset.univ_nonempty.image _, ?_⟩
    intro x hx y hy
    by_cases h : x = y
    · rw [h, dist_self]
      exact arccos_nonneg _
    rw [AngSphere.dist_eq_arccos, vertices_regular.2 x hx y hy h]
    rfl) vertices_regular

private theorem support_tetrahedronLaw :
    tetrahedronLaw.1.1.weights.support = Finset.univ.image vertex :=
  support_regularUniformLawOfFace _ _ _ _

private theorem mulVec_toSO3 (g : SU2) (x : Fin 3 → ℝ) :
    (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      pauliCoord ((g : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star
        (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [coe_toSO3, pauliRotation_mulVec]
  rfl

private theorem mulVec_rotation_i (i : Fin 4) :
    (toSO3 (binaryDihedralRotation 2) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ signs i =
      signs (![3, 2, 1, 0] i) := by
  rw [mulVec_toSO3, coe_binaryDihedralRotation_eq_toComplexMatrix]
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [signs, Quaternion.toComplexMatrix_apply, pauliCoord_apply, pauli_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

private theorem mulVec_rotation_j (i : Fin 4) :
    (toSO3 (weylElement⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ signs i =
      signs (![2, 3, 0, 1] i) := by
  rw [mulVec_toSO3, coe_weylElement_inv_eq_toComplexMatrix]
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [signs, Quaternion.toComplexMatrix_apply, pauliCoord_apply, pauli_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

private theorem mulVec_rotation_omega (i : Fin 4) :
    (toSO3 binaryTetrahedralOmega : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ signs i =
      signs (![0, 2, 3, 1] i) := by
  rw [mulVec_toSO3, coe_binaryTetrahedralOmega]
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [signs, Quaternion.toComplexMatrix_apply, pauliCoord_apply, pauli_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

private theorem rotates_tetrahedron (g : Rotation 2)
    (h : ∀ i : Fin 4, ∃ j, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ signs i = signs j) :
    rotateLaw g tetrahedronLaw = tetrahedronLaw := by
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, support_tetrahedronLaw]
  let s := Finset.univ.image vertex
  change s.image (rotatePoint g) = s
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj⟩ := h i
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    apply AngSphere.ext
    rw [coe_rotatePoint]
    change ambientVertex j = Matrix.toEuclideanLin g.1 (ambientVertex i)
    rw [ambientVertex, ambientVertex, map_smul]
    congr 1
    change WithLp.toLp 2 (signs j) = WithLp.toLp 2 (g.1 *ᵥ signs i)
    rw [hj]
  · rw [Finset.card_image_of_injective _ (show Function.Injective (rotatePoint g) from
      (AngSphere.isometry_map (rotationIsometry g)).injective)]

private abbrev binaryGroup := binaryTetrahedralSubgroup

private def centralMinusOne : binaryGroup :=
  binaryTetrahedralCoordsEquiv ⟨![-2, 0, 0, 0],
    mem_binaryTetrahedralCoords_iff.mpr (by norm_num [Fin.sum_univ_four])⟩

private theorem coe_centralMinusOne :
    ((centralMinusOne : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [centralMinusOne, coe_binaryTetrahedralCoordsEquiv_apply,
    Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

private theorem ker_toSO3_le_binaryGroup : toSO3.ker ≤ binaryGroup := by
  intro x hx
  rcases (toSO3_eq_one_iff x).mp hx with he | he
  · have he' : x = 1 := Subtype.ext he
    exact he' ▸ binaryGroup.one_mem
  · have he' : x = (centralMinusOne : SU2) := Subtype.ext (he.trans coe_centralMinusOne.symm)
    exact he' ▸ centralMinusOne.2

private theorem card_binaryGroup_image :
    Nat.card (binaryGroup.map toSO3) = 12 := by
  let f := toSO3.comp binaryGroup.subtype
  let m : f.ker := ⟨centralMinusOne,
    (toSO3_eq_one_iff _).mpr (Or.inr coe_centralMinusOne)⟩
  have hm : (1 : f.ker) ≠ m := by
    intro he
    have he' := congrArg (fun a : f.ker => (((a : binaryGroup) : SU2) :
      Matrix (Fin 2) (Fin 2) ℂ)) he
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((centralMinusOne : SU2) : Matrix (Fin 2) (Fin 2) ℂ) at he'
    rw [coe_centralMinusOne] at he'
    have he'' := congrFun (congrFun he' (0 : Fin 2)) (0 : Fin 2)
    norm_num at he''
  have hk : Nat.card f.ker = 2 := Nat.card_eq_two_iff.mpr
    ⟨1, m, hm, Set.eq_univ_of_forall (fun a => by
      rcases (toSO3_eq_one_iff _).mp (show toSO3 (a.1 : SU2) = 1 from a.2) with he | he
      · have he' : a = 1 := Subtype.ext (Subtype.ext (Subtype.ext he))
        simp [he']
      · have he' : a = m := Subtype.ext (Subtype.ext
          (Subtype.ext (he.trans coe_centralMinusOne.symm)))
        simp [he'])⟩
  have hh := Subgroup.card_ker_mul_card_range f
  rw [hk, natCard_binaryTetrahedralSubgroup] at hh
  have he : f.range = binaryGroup.map toSO3 := by
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t.1, t.2, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩
  rw [he] at hh
  omega

private abbrev conjugateRotationGroup (a : Rotation 2) :=
  (simplexRotationGroup 2).map (MulAut.conj a).toMonoidHom

private theorem mem_conjugateRotationGroup_iff {a : Rotation 2}
    (ha : rotateLaw a (referenceUniformLaw 2) = tetrahedronLaw) (g : Rotation 2) :
    g ∈ conjugateRotationGroup a ↔ rotateLaw g tetrahedronLaw = tetrahedronLaw := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := (mem_simplexRotationGroup_iff k).mp hk
    change rotateLaw (a * k * a⁻¹) tetrahedronLaw = tetrahedronLaw
    rw [← ha, rotateLaw_mul (a * k) a⁻¹, ← rotateLaw_mul a⁻¹ a,
      inv_mul_cancel, rotateLaw_one, rotateLaw_mul a k, h]
  · intro hg
    refine ⟨a⁻¹ * g * a, (mem_simplexRotationGroup_iff _).mpr ?_, ?_⟩
    · have h := congrArg (rotateLaw a⁻¹) hg
      rwa [← ha, ← rotateLaw_mul, ← rotateLaw_mul, ← rotateLaw_mul, inv_mul_cancel,
        rotateLaw_one] at h
    · simp [MulAut.conj_apply, mul_assoc]

private theorem binaryGroup_image_eq {a : Rotation 2}
    (ha : rotateLaw a (referenceUniformLaw 2) = tetrahedronLaw) :
    binaryGroup.map toSO3 = conjugateRotationGroup a := by
  let f := alternatingRotation 2
  have hfin : Finite (simplexRotationGroup 2) :=
    Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Finite (conjugateRotationGroup a) := Finite.of_surjective
    (fun g : simplexRotationGroup 2 => (⟨MulAut.conj a g, ⟨g, g.2, rfl⟩⟩ :
      conjugateRotationGroup a))
    (fun ⟨_, g, hg, he⟩ => ⟨⟨g, hg⟩, Subtype.ext he⟩)
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    change binaryTetrahedralSubgroup ≤ Subgroup.comap toSO3 (conjugateRotationGroup a)
    rw [binaryTetrahedralSubgroup_eq_closure,
      Subgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(mem_conjugateRotationGroup_iff ha _).mpr
        (rotates_tetrahedron _ fun i => ⟨_, mulVec_rotation_i i⟩),
      (mem_conjugateRotationGroup_iff ha _).mpr
        (rotates_tetrahedron _ fun i => ⟨_, mulVec_rotation_j i⟩),
      (mem_conjugateRotationGroup_iff ha _).mpr
        (rotates_tetrahedron _ fun i => ⟨_, mulVec_rotation_omega i⟩)⟩
  · rw [card_binaryGroup_image, conjugateRotationGroup,
      Subgroup.card_map_of_injective (MulAut.conj a).injective]
    have he : Nat.card (simplexRotationGroup 2) = Nat.card (alternatingGroup (Fin 4)) :=
      Nat.card_congr (Equiv.ofBijective f.rangeRestrict
        ⟨fun _ _ h => alternatingRotation_injective 2 (congrArg Subtype.val h),
          f.rangeRestrict_surjective⟩).symm
    rw [he, nat_card_alternatingGroup]
    norm_num [Nat.factorial]

private theorem tetrahedralOrbit_eq_iff (a : Rotation 2)
    (ha : rotateLaw a (referenceUniformLaw 2) = tetrahedronLaw) (g h : SU2) :
    rotateLaw (toSO3 g) tetrahedronLaw = rotateLaw (toSO3 h) tetrahedronLaw ↔
      g⁻¹ * h ∈ binaryGroup := by
  have hstab : rotateLaw (toSO3 (g⁻¹ * h)) tetrahedronLaw = tetrahedronLaw ↔
      g⁻¹ * h ∈ binaryGroup := by
    rw [← mem_conjugateRotationGroup_iff ha, ← binaryGroup_image_eq ha,
      ← Subgroup.mem_comap, Subgroup.comap_map_eq_self ker_toSO3_le_binaryGroup]
  rw [← hstab, map_mul, map_inv]
  constructor
  · intro he
    rw [rotateLaw_mul, ← he, ← rotateLaw_mul, inv_mul_cancel, rotateLaw_one]
  · intro he
    have hh := congrArg (rotateLaw (toSO3 g)) he
    rw [← rotateLaw_mul, mul_inv_cancel_left] at hh
    exact hh.symm

/-- The space form of the binary tetrahedral group is homeomorphic to the rotation quotient
in Theorem 5.4 for `n = 2`. -/
def tetrahedralSpaceHomeomorph : BinaryTetrahedralSpace ≃ₜ SimplexRotationQuotient 2 := by
  let a := (rotateLaw_reference_surjective 2 tetrahedronLaw).choose
  have ha : rotateLaw a (referenceUniformLaw 2) = tetrahedronLaw :=
    (rotateLaw_reference_surjective 2 tetrahedronLaw).choose_spec
  let f : BinaryTetrahedralSpace → zeroMeanLaws (SphereAmbient 2) :=
    Quotient.lift (fun g : SU2 => rotateLaw (toSO3 g) tetrahedronLaw)
      (fun g h hh => (tetrahedralOrbit_eq_iff a ha g h).mpr (QuotientGroup.leftRel_apply.mp hh))
  have hb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y fun g h hh => ?_
      exact QuotientGroup.eq.mpr ((tetrahedralOrbit_eq_iff a ha g h).mp hh)
    · intro μ
      obtain ⟨b, hb⟩ := rotateLaw_reference_surjective 2 μ
      obtain ⟨g, hg⟩ := toSO3_surjective (b * a⁻¹)
      refine ⟨QuotientGroup.mk g, ?_⟩
      change rotateLaw (toSO3 g) tetrahedronLaw = μ
      rwa [hg, ← ha, ← rotateLaw_mul, inv_mul_cancel_right]
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((continuous_rotateLaw_fixed tetrahedronLaw).comp continuous_toSO3)
  letI : CompactSpace BinaryTetrahedralSpace :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel binaryGroup)))
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf).trans
    (simplexModuliHomeomorph 2).symm

/-- The paper's tetrahedral rotation quotient has first integral homology `ℤ/3`. -/
def tetrahedralRotationQuotientFirstHomologyAddEquiv :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 2))).homology 1 ≃+ ZMod 3 := by
  let F := singularChains ℤ ⋙ HomologicalComplex.homologyFunctor
    (ModuleCat ℤ) (ComplexShape.down ℕ) 1
  exact ((F.mapIso (TopCat.isoOfHomeo tetrahedralSpaceHomeomorph.symm)).toLinearEquiv.toAddEquiv).trans
    binaryTetrahedralFirstHomologyAddEquiv

/-- The geodesic critical thickening of the two-sphere is the join with the binary tetrahedral
spherical space form, up to homotopy. -/
def criticalGeodesicTwoSphereBinaryTetrahedralJoin :
    ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3))) ≃ₕ
      QuotientJoin (Examples.Sphere 2) BinaryTetrahedralSpace := by
  convert (theorem_5_4_geodesic 2).trans
    (QuotientJoin.congr (Homeomorph.refl _) tetrahedralSpaceHomeomorph.symm).toHomotopyEquiv
    using 2 <;> norm_num

/-- The chordal critical thickening of the two-sphere is the join with the binary tetrahedral
spherical space form, up to homotopy. -/
def criticalChordalTwoSphereBinaryTetrahedralJoin :
    ComplexThickening (vietorisRipsLe (Examples.Sphere 2) (√(8 / 3))) ≃ₕ
      QuotientJoin (Examples.Sphere 2) BinaryTetrahedralSpace := by
  convert (theorem_5_4_chordal 2).trans
    (QuotientJoin.congr (Homeomorph.refl _) tetrahedralSpaceHomeomorph.symm).toHomotopyEquiv
    using 2 <;> norm_num

end TopComb.CriticalSphere
