module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientHomology
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HomotopyGroup
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace

public section

/-!
# Second homology of the simplex rotation quotient

The sphere bundles of the rotation groups reduce their second homotopy
group to the case of `SO(3)`. The simply connected Spin covering then has
vanishing second homology by Hurewicz. The Spin and simplex quotient
transfers show that `(n + 2)!` annihilates the second integral homology.
Over the rationals, the Spin transfer and the rational comparison for the
simplex quotient give vanishing in degree two.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Matrix Metric Module TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace

namespace TopComb.CriticalSphere

open RegularFrame

private theorem subsingleton_rotationHomotopyGroupTwo (n : ℕ) (hn : 2 ≤ n)
    (x : Rotation n) : Subsingleton (HomotopyGroup (Fin 2) (Rotation n) x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 1
    · subst n
      exact subsingleton_homotopyGroup_specialOrthogonalGroup_three
        (by simp : Nat.card (Fin 2) = 2) x
    have hn' : 2 ≤ n := by omega
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
    have h' : ∀ a : specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ,
        Subsingleton (HomotopyGroup (Fin 2) (specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) a) :=
      fun a => subsingleton_homotopyGroup_of_exists_trivialization
        (fun b => by
          obtain ⟨e, he⟩ := exists_trivialization_specialOrthogonalSphereMap b
          exact ⟨e, he ▸ ne_neg_of_mem_unit_sphere ℝ b⟩) a
        (subsingleton_homotopyGroup_sphere_of_lt
          (E := EuclideanSpace ℝ (Fin (1 + (n + 1))))
          (n := n + 1) (by simp [Nat.add_comm])
          (by simpa using show 2 < n + 1 by omega) _) (ih hn')
    rw [Nat.add_comm 1 (n + 1)] at h'
    exact h' x

private theorem nsmul_id_singularHomology_eq_zero_of_covering {R : Type} [Ring R]
    {A B : TopCat.{0}} {p : A ⟶ B} (hp : IsCoveringMap p) {d : ℕ}
    (hfin : ∀ b : B, Finite (p ⁻¹' {b})) (hcard : ∀ b : B, Nat.card (p ⁻¹' {b}) = d)
    (m k : ℕ) (hz : m • 𝟙 (((singularChains R).obj A).homology k) = 0) :
    (m * d) • 𝟙 (((singularChains R).obj B).homology k) = 0 := by
  let M := ModuleCat.of R R
  change m • 𝟙 ((TopCat.toSSet.obj A).homology M k) = 0 at hz
  let t := HomologicalComplex.homologyMap (hp.singularTransfer hfin M) k
  let f := SSet.homologyMap (TopCat.toSSet.map p) M k
  have htf : t ≫ f = d • 𝟙 _ :=
    hp.homologyMap_singularTransfer_comp_homologyMap hfin M hcard k
  have ht : m • t = 0 := calc
    m • t = t ≫ (m • 𝟙 _) := by rw [Preadditive.comp_nsmul, Category.comp_id]
    _ = 0 := by rw [hz, comp_zero]
  change (m * d) • 𝟙 ((TopCat.toSSet.obj B).homology M k) = 0
  rw [Nat.mul_comm, mul_nsmul, ← htf, ← Preadditive.nsmul_comp, ht, zero_comp]

private theorem nsmul_id_eq_zero_of_iso {R : Type} [Ring R] {X Y : ModuleCat R}
    (e : X ≅ Y) (m : ℕ) (h : m • 𝟙 X = 0) : m • 𝟙 Y = 0 := by
  apply (cancel_mono e.inv).mp
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
  simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero] using congrArg (e.inv ≫ ·) h

/-- The Spin cover of the rotation group is two-connected in dimensions at least three. -/
theorem isTwoConnected_rotationSpin (n : ℕ) (hn : 2 ≤ n) :
    IsNConnected 2 (realCliffordSpinGroupZero (n + 1)) := by
  let G := realCliffordSpinGroupZero (n + 1)
  let B := QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
  have hB : Subsingleton (HomotopyGroup (Fin 2) B 1) := by
    have h := (HomotopyGroup.homeomorphEquiv (N := Fin 2) e.toHomeomorph
      (1 : Rotation n)).subsingleton_congr.mp (subsingleton_rotationHomotopyGroupTwo n hn 1)
    rw [show e.toHomeomorph (1 : Rotation n) = (1 : B) from e.map_one] at h
    exact h
  have hG : Subsingleton (HomotopyGroup (Fin 2) G 1) :=
    (realCliffordSpinProjectionZeroHomotopyGroupMulEquiv (N := Fin 2) (n + 1)).subsingleton
  let : SimplyConnectedSpace G := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  rw [isNConnected_iff]
  refine ⟨inferInstance, fun k hk x => ?_⟩
  interval_cases k
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mp inferInstance
  · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  · exact subsingleton_homotopyGroup_of_pathConnectedSpace hG

private theorem two_nsmul_id_rotationSecondHomology_eq_zero (R : Type) [Ring R]
    (n : ℕ) (hn : 2 ≤ n) :
    2 • 𝟙 (((singularChains R).obj (TopCat.of (Rotation n))).homology 2) = 0 := by
  let G := realCliffordSpinGroupZero (n + 1)
  let B := QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
  have hz : IsZero (((singularChains R).obj (TopCat.of G)).homology 2) :=
    (isTwoConnected_rotationSpin n hn).isZero_singularHomology R (by decide) le_rfl
  let p : TopCat.of G ⟶ TopCat.of B :=
    TopCat.ofHom (realCliffordSpinProjectionZero (n + 1) : C(G, B))
  have hp : IsCoveringMap p := isCoveringMap_realCliffordSpinProjectionZero _
  have hcard (b : B) : Nat.card (p ⁻¹' {b}) = 2 := by
    change Nat.card (realCliffordSpinProjectionZero (n + 1) ⁻¹' {b}) = 2
    rw [coe_realCliffordSpinProjectionZero]
    exact card_fiber_realCliffordSpinDoubleCoverZero_rightHom _ b
  let hfin (b : B) : Finite (p ⁻¹' {b} : Set G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard b]; decide)
  have h := nsmul_id_singularHomology_eq_zero_of_covering (R := R) hp hfin hcard 1 2
    (by simpa using hz.eq_of_tgt (𝟙 _) 0)
  rw [one_mul] at h
  exact nsmul_id_eq_zero_of_iso
    (e.toHomeomorph.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) 2).symm 2 h

private theorem isZero_rotationSecondRationalHomology (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (Rotation n))).homology 2) := by
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg ((2 : ℚ)⁻¹ • ·) (two_nsmul_id_rotationSecondHomology_eq_zero ℚ n hn)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_zero] at h
  norm_num at h
  exact h

/-- The order of the binary simplex rotation group annihilates the second integral homology. -/
theorem factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    (n + 2).factorial •
      𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  let K := Rotation n
  let G := (simplexRotationGroup n).op
  let Q := SimplexRotationQuotient n
  let p : TopCat.of K ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hg : (simplexRotationGroup n : Set K).Finite := Set.finite_range (alternatingRotation n)
  let : Finite (simplexRotationGroup n) := Set.finite_coe_iff.mpr hg
  let : Finite G := Finite.of_equiv _ (simplexRotationGroup n).equivOp
  let hG : IsQuotientCoveringMap p G := (simplexRotationGroup n).isQuotientCoveringMap hg.isDiscrete
  have hcard : 2 * Nat.card G = (n + 2).factorial := by
    let a := alternatingRotation n
    let e : alternatingGroup (Vertices n) ≃ simplexRotationGroup n :=
      Equiv.ofBijective a.rangeRestrict
        ⟨fun _ _ h => alternatingRotation_injective n (congrArg Subtype.val h),
          a.rangeRestrict_surjective⟩
    rw [Nat.card_congr ((simplexRotationGroup n).equivOp.symm.trans e.symm),
      two_mul_nat_card_alternatingGroup, Nat.card_perm]
    simp [Vertices]
  rw [← hcard]
  exact nsmul_id_singularHomology_eq_zero_of_covering hG.isCoveringMap hG.finite_fiber
    (fun b => by
      obtain ⟨a, ha⟩ := hG.surjective b
      exact Nat.card_congr (hG.fiberEquivGroup ⟨a, ha⟩)) 2 2
    (two_nsmul_id_rotationSecondHomology_eq_zero ℤ n hn)

/-- Multiplication by `(n + 2)!` is zero on the geodesic thickening's integral `H_(n+3)`. -/
theorem factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero
    (n : ℕ) (hn : 2 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 3)) = 0 := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact nsmul_id_eq_zero_of_iso (criticalGeodesicSphereHomologySuccIso n 1).symm _
    (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn)

/-- Multiplication by `(n + 2)!` is zero on the chordal thickening's integral `H_(n+3)`. -/
theorem factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero
    (n : ℕ) (hn : 2 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 3)) = 0 := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact nsmul_id_eq_zero_of_iso (criticalChordalSphereHomologySuccIso n 1).symm _
    (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn)

/-- The second rational homology of the simplex rotation quotient vanishes. -/
theorem isZero_rotationQuotientSecondRationalHomology (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) :=
  (isZero_rotationSecondRationalHomology n hn).of_iso (rotationQuotientRationalHomologyIso n 2).symm

private def rationalHomologyIsoOfIntegralIso {X Y : TopCat.{0}} {i j : ℕ}
    (e : ((singularChains ℤ).obj X).homology i ≅ ((singularChains ℤ).obj Y).homology j) :
    ((singularChains ℚ).obj X).homology i ≅ ((singularChains ℚ).obj Y).homology j := by
  let f := Int.castRingHom ℚ
  let unlift (Z : TopCat.{0}) (k : ℕ) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app Z)
  exact ((TopCat.toSSet.obj X).homologyExtendScalarsIso f i).symm ≪≫
    (ModuleCat.extendScalars f).mapIso (unlift X i ≪≫ e ≪≫ (unlift Y j).symm) ≪≫
    (TopCat.toSSet.obj Y).homologyExtendScalarsIso f j

/-- The geodesic critical thickening has vanishing rational homology in degree `n + 3`. -/
theorem isZero_criticalGeodesicSphereRationalHomology_add_three (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 3)) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact (isZero_rotationQuotientSecondRationalHomology n hn).of_iso
    (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 1))

/-- The chordal critical thickening has vanishing rational homology in degree `n + 3`. -/
theorem isZero_criticalChordalSphereRationalHomology_add_three (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 3)) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact (isZero_rotationQuotientSecondRationalHomology n hn).of_iso
    (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 1))

end TopComb.CriticalSphere
