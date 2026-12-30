module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientCodimensionTwo
import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

public section

/-!
# Rational homology of the simplex rotation quotient for the four-sphere

The orbit bundle of compact `Spin(5)` bounds the degrees in which the rational
homology can be supported. Transfer gives the same bound for the simplex
rotation quotient, and joining with the four-sphere shifts the positive degrees.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped MonoidalCategory

namespace TopComb.CriticalSphere

open RegularFrame

/-- The homology of compact `Spin(5)` over a field is supported only in the
degrees allowed by the Mayer–Vietoris sequence of its orbit bundle. -/
theorem isZero_spinFive_fieldHomology_of_notMem (k : Type) [Field k] (j : ℕ)
    (hj : j ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)) :
    IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology j) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  by_cases h₁ : j = 1
  · subst j
    let G := realCliffordSpinGroupZero 5
    let : SimplyConnectedSpace G := simplyConnectedSpace_realCliffordSpinGroupZero _ (by decide)
    have hc : IsNConnected 1 G := by
      rw [isNConnected_iff]
      refine ⟨inferInstance, fun i hi x => ?_⟩
      interval_cases i
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mp inferInstance
      · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact hc.isZero_singularHomology k (by decide) le_rfl
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1
  exact isZero_spinFieldHomology_sphereStep k 3 b
    (isZero_spinFour_fieldHomology k (by omega) (by omega) (by omega))
    (fun _ _ _ _ => isZero_spinFour_fieldHomology k (by omega) (by omega) (by omega))

/-- The simplex rotation quotient for `n = 4` has rational homology only in
degrees zero, three, four, six, seven, and ten. -/
theorem isZero_rotationQuotientFourRationalHomology_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology j) :=
  (isZero_spinFive_fieldHomology_of_notMem ℚ j hj).of_iso
    (spinRationalHomologyIsoRotation 4 j (by decide) ≪≫ rotationQuotientRationalHomologyIso 4 j).symm

/-- The positive-degree rational homology of the critical geodesic thickening
of the four-sphere is supported in degrees eight, nine, eleven, twelve, and fifteen. -/
theorem isZero_criticalGeodesicFourSphereRationalHomology_of_notMem (j : ℕ) (hj : 0 < j)
    (hmem : j ∉ ({8, 9, 11, 12, 15} : Finset ℕ)) :
    IsZero (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 4))
        (Real.arccos (-1 / ((4 : ℝ) + 1))))))).homology j) := by
  by_cases hj' : 6 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj'
    refine (isZero_rotationQuotientFourRationalHomology_of_notMem (b + 1) ?_).of_iso
      (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 4 b))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem ⊢
    omega
  · have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 4)
    exact hc.isZero_singularHomology ℚ hj (by omega)

/-- The positive-degree rational homology of the critical chordal thickening
of the four-sphere is supported in degrees eight, nine, eleven, twelve, and fifteen. -/
theorem isZero_criticalChordalFourSphereRationalHomology_of_notMem (j : ℕ) (hj : 0 < j)
    (hmem : j ∉ ({8, 9, 11, 12, 15} : Finset ℕ)) :
    IsZero (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 4)
        (Real.sqrt (2 + 2 / ((4 : ℝ) + 1))))))).homology j) := by
  exact (isZero_criticalGeodesicFourSphereRationalHomology_of_notMem j hj hmem).of_iso
    (((theorem_5_4_chordal 4).trans (theorem_5_4_geodesic 4).symm).singularHomologyIso
      (ModuleCat.of ℚ ℚ) j)

/-- Singular homology over a field with coefficients in that field. -/
abbrev fieldHomology (k : Type) [Field k] (X : TopCat.{0}) (j : ℕ) : ModuleCat.{0} k :=
  ((singularHomologyFunctor (ModuleCat.{0} k) j).obj (ModuleCat.of k k)).obj X

/-- The field Künneth formula for the finite-dimensional homology of a product. -/
theorem finite_finrank_fieldHomology_prod (k : Type) [Field k] (X Y : TopCat.{0})
    [∀ j, Module.Finite k (fieldHomology k X j)] [∀ j, Module.Finite k (fieldHomology k Y j)]
    (j : ℕ) :
    Module.Finite k (fieldHomology k (X ⊗ Y) j) ∧
      Module.finrank k (fieldHomology k (X ⊗ Y) j) =
        ∑ p ∈ Finset.antidiagonal j,
          Module.finrank k (fieldHomology k X p.1) * Module.finrank k (fieldHomology k Y p.2) := by
  let R := 𝟙_ (ModuleCat.{0} k)
  let : Module.Projective k R := by change Module.Projective k k; infer_instance
  let (p : ℕ) : Module.Free k (fieldHomology k X p) := Module.Free.of_divisionRing k _
  let (p : ℕ) : Module.Free k (fieldHomology k Y p) := Module.Free.of_divisionRing k _
  let e := (((singularHomologyFunctor _ j).mapIso (λ_ R)).app (X ⊗ Y)).toLinearEquiv
  let := TopCat.finite_singularHomology_tensor X Y R R j
  refine ⟨Module.Finite.equiv e, ?_⟩
  exact e.finrank_eq.symm.trans (TopCat.finrank_singularHomology_tensor X Y R R j)

private theorem finrank_fieldHomology_threeSphere (k : Type) [Field k] (j : ℕ) :
    Module.finrank k (fieldHomology k (TopCat.sphere.{0} 3) j) =
      (if j = 3 then 1 else 0) + if j = 0 then 1 else 0 := by
  rw [ModuleCat.finrank_singularHomology_sphere, Module.finrank_self]

private theorem finrank_add_eq_of_exact_four {k : Type} [Field k]
    {A B C D : ModuleCat k} [Module.Finite k B] [Module.Finite k C]
    {δ : A →ₗ[k] B} {f : B →ₗ[k] C} {g : C →ₗ[k] D}
    (hδf : Function.Exact δ f) (hfg : Function.Exact f g)
    (hδ : Function.Injective δ) (hg : Function.Surjective g) :
    Module.finrank k A + Module.finrank k C = Module.finrank k B + Module.finrank k D := by
  have hA := f.finrank_range_add_finrank_ker
  rw [hδf.linearMap_ker_eq, LinearMap.finrank_range_of_inj hδ] at hA
  have hB := g.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq, LinearMap.range_eq_top.mpr hg, finrank_top] at hB
  omega

private theorem spinFive_finrank_mayerVietoris (k : Type) [Field k] (j : ℕ)
    (hj : j = 3 ∨ j = 6) :
    Module.finrank k (fieldHomology k (TopCat.of (realCliffordSpinGroupZero 5)) (j + 1)) +
      2 * (if j = 3 then 2 else 1) =
        3 + Module.finrank k (fieldHomology k (TopCat.of (realCliffordSpinGroupZero 5)) j) := by
  let K := TopCat.of (realCliffordSpinGroupZero 5)
  let S := TopCat.sphere.{0} 3
  let P := S ⊗ S
  let R := ModuleCat.of k k
  obtain ⟨U, V, hU, hV, hUV, ⟨eu⟩, ⟨ev⟩, ⟨euv⟩⟩ := exists_spinOrbitHomotopyCover 3
  let e := spinFourSphereHomeomorph.toHomotopyEquiv
  let eU := eu.trans e
  let eV := ev.trans e
  let eI := euv.trans ((ContinuousMap.HomotopyEquiv.refl S).prodCongr e)
  let (q : ℕ) : Module.Finite k (fieldHomology k S q) := ModuleCat.finite_singularHomology_sphere R 3 q
  let (q : ℕ) : Module.Finite k (fieldHomology k P q) :=
    (finite_finrank_fieldHomology_prod k S S q).1
  let f (q : ℕ) := (if q = 3 then 1 else 0) + if q = 0 then 1 else 0
  have hS (q : ℕ) : Module.finrank k (fieldHomology k S q) = f q :=
    finrank_fieldHomology_threeSphere k q
  have hP (q : ℕ) : Module.finrank k (fieldHomology k P q) =
      ∑ p ∈ Finset.antidiagonal q, f p.1 * f p.2 := by
    rw [(finite_finrank_fieldHomology_prod k S S q).2]
    simp_rw [hS]
  have hI (q : ℕ) : Module.finrank k (fieldHomology k (S ⊗ P) q) =
      ∑ p ∈ Finset.antidiagonal q,
        f p.1 * ∑ r ∈ Finset.antidiagonal p.2, f r.1 * f r.2 := by
    rw [(finite_finrank_fieldHomology_prod k S P q).2]
    simp_rw [hS, hP]
  have hPj : Module.finrank k (fieldHomology k P j) = if j = 3 then 2 else 1 := by
    rcases hj with rfl | rfl <;> rw [hP] <;> decide
  have hIj : Module.finrank k (fieldHomology k (S ⊗ P) j) = 3 := by
    rcases hj with rfl | rfl <;> rw [hI] <;> decide
  have hPzero : IsZero (fieldHomology k P (j + 1)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Module.finrank_zero_iff (R := k)).mp
    rcases hj with rfl | rfl <;> rw [hP] <;> decide
  have hIzero : IsZero (fieldHomology k (S ⊗ P) (j - 1)) := by
    let := (finite_finrank_fieldHomology_prod k S P (j - 1)).1
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Module.finrank_zero_iff (R := k)).mp
    rcases hj with rfl | rfl <;> rw [hI] <;> decide
  have hBzero : IsZero (fieldHomology k (TopCat.of U) (j + 1) ⊞
      fieldHomology k (TopCat.of V) (j + 1)) :=
    (biprod_isZero_iff _ _).mpr
      ⟨hPzero.of_iso (eU.singularHomologyIso R _), hPzero.of_iso (eV.singularHomologyIso R _)⟩
  have hj₁ : j - 1 + 1 = j := by omega
  have h₁ := TopCat.mayerVietoris_exact₃ (X := K) R hU hV hUV (j + 1) j rfl
  have h₂ := TopCat.mayerVietoris_exact₁ (X := K) R hU hV hUV (j + 1) j rfl
  have h₃ := TopCat.mayerVietoris_exact₂ (X := K) R hU hV hUV j
  have h₄ := TopCat.mayerVietoris_exact₃ (X := K) R hU hV hUV j (j - 1) hj₁
  have hzero := hIzero.of_iso (eI.singularHomologyIso R (j - 1))
  have hδ := (ModuleCat.mono_iff_injective _).mp
    (h₁.mono_g (hBzero.eq_of_src _ _))
  have hg := (ModuleCat.epi_iff_surjective _).mp (h₄.epi_f (hzero.eq_of_tgt _ _))
  have hδf := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂
  have hfg := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₃
  let I := (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set K))).homology R j
  let A := (TopCat.toSSet.obj (TopCat.of U)).homology R j
  let C := (TopCat.toSSet.obj (TopCat.of V)).homology R j
  let B : ModuleCat k := A ⊞ C
  let eIj : I ≅ fieldHomology k (S ⊗ P) j := eI.singularHomologyIso R j
  let eUj : A ≅ fieldHomology k P j := eU.singularHomologyIso R j
  let eVj : C ≅ fieldHomology k P j := eV.singularHomologyIso R j
  let hI₂ : Module.Finite k (fieldHomology k (S ⊗ P) j) :=
    (finite_finrank_fieldHomology_prod k S P j).1
  let hI₃ : Module.Finite k I := Module.Finite.equiv eIj.toLinearEquiv.symm
  let hU₂ : Module.Finite k A := Module.Finite.equiv eUj.toLinearEquiv.symm
  let hV₂ : Module.Finite k C := Module.Finite.equiv eVj.toLinearEquiv.symm
  let hB₂ : Module.Finite k B :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd A C).toLinearEquiv.symm
  have hdim := @finrank_add_eq_of_exact_four k _ _ I B _ hI₃ hB₂ _ _ _ hδf hfg hδ hg
  change Module.finrank k (fieldHomology k K (j + 1)) + Module.finrank k B =
    Module.finrank k I + Module.finrank k (fieldHomology k K j) at hdim
  change Module.finrank k (fieldHomology k K (j + 1)) + Module.finrank k ↑(A ⊞ C) =
    Module.finrank k I + Module.finrank k (fieldHomology k K j) at hdim
  rw [ModuleCat.finrank_biprod, eUj.toLinearEquiv.finrank_eq, eVj.toLinearEquiv.finrank_eq, hPj,
    eIj.toLinearEquiv.finrank_eq, hIj] at hdim
  change Module.finrank k (fieldHomology k K (j + 1)) + 2 * (if j = 3 then 2 else 1) =
    3 + Module.finrank k (fieldHomology k K j)
  omega

/-- For the simplex rotation quotient for the four-sphere, the third rational
Betti number exceeds the fourth by one. -/
theorem finrank_rotationQuotientFourRationalHomology_three_eq :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 3) =
      Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 4)
        + 1 := by
  have h := spinFive_finrank_mayerVietoris ℚ 3 (Or.inl rfl)
  let e (j : ℕ) : fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) j ≅
      ((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology j :=
    spinRationalHomologyIsoRotation 4 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 4 j
  change Module.finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) 4) + 4 =
    3 + Module.finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) 3) at h
  rw [(e 3).toLinearEquiv.finrank_eq, (e 4).toLinearEquiv.finrank_eq] at h
  omega

/-- For the simplex rotation quotient for the four-sphere, the seventh rational
Betti number exceeds the sixth by one. -/
theorem finrank_rotationQuotientFourRationalHomology_seven_eq :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 7) =
      Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 6)
        + 1 := by
  have h := spinFive_finrank_mayerVietoris ℚ 6 (Or.inr rfl)
  let e (j : ℕ) : fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) j ≅
      ((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology j :=
    spinRationalHomologyIsoRotation 4 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 4 j
  change Module.finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) 7) + 2 =
    3 + Module.finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 5)) 6) at h
  rw [(e 6).toLinearEquiv.finrank_eq, (e 7).toLinearEquiv.finrank_eq] at h
  omega

/-- Homology below degree `n` agrees for the adjacent compact spin groups
`Spin(n + 1)` and `Spin(n + 2)`. -/
theorem nonempty_spinHomology_succIso (R : Type) [Ring R] (n j : ℕ) (hj : j < n) :
    Nonempty (((singularChains R).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology j ≅
      ((singularChains R).obj (TopCat.of (realCliffordSpinGroupZero (n + 2)))).homology j) := by
  let G := realCliffordSpinGroupZero (n + 2)
  let B := realCliffordUnitLevel (n + 2)
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let b := realCliffordSpinLastUnit (n + 1)
  let p : C(G, B) := realCliffordSpinOrbitMap (n + 2) b
  let P : TopCat.of G ⟶ TopCat.of B := TopCat.ofHom p
  have hp : TauCeti.TopCat.serreFibrations P :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (isFiberBundle_realCliffordSpinOrbitMap (n + 1))
  obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap (n + 1) b
  let h := realCliffordUnitLevelHomeomorphSphere (n + 2)
  have hc (q : ℕ) (hq : q ≤ n) : Subsingleton (HomotopyGroup (Fin q) B b) := by
    have hdim : Module.finrank ℝ E = (n + 1) + 1 := by simp [E]
    have := subsingleton_homotopyGroup_sphere_of_lt hdim
      (N := Fin q) (by simpa using show q < n + 1 by omega) (h b)
    exact (HomotopyGroup.homeomorphEquiv h b).subsingleton
  let H := (singularHomologyFunctor (ModuleCat.{0} R) j).obj (ModuleCat.of R R)
  have hi : IsIso (H.map (P.fiberι b)) :=
    TauCeti.TopCat.isIso_singularHomologyMap_fiberι R hp hc hj
  let F := (e.preimageSingletonHomeomorph he).symm.toHomotopyEquiv
  exact ⟨F.singularHomologyIso (ModuleCat.of R R) j ≪≫ @asIso _ _ _ _ (H.map (P.fiberι b)) hi⟩

/-- In degree three the rational homology of the simplex rotation quotients
stabilizes once the sphere dimension is at least four. -/
theorem nonempty_rotationQuotientRationalHomology_threeIso (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 3 ≅
      ((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 3) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨Iso.refl _⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := nonempty_spinHomology_succIso ℚ n 3 (by omega)
    let g (i : ℕ) (hi : 2 ≤ i) := spinRationalHomologyIsoRotation i 3 hi ≪≫
      rotationQuotientRationalHomologyIso i 3
    exact ⟨e ≪≫ (g n (by omega)).symm ≪≫ f ≪≫ g (n + 1) (by omega)⟩

/-- In every sphere dimension at least four the simplex rotation quotient
has a nonzero degree-three rational homology group. -/
theorem finrank_rotationQuotientRationalHomology_three_pos (n : ℕ) (hn : 4 ≤ n) :
      0 < Module.finrank ℚ
      (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 3) := by
  obtain ⟨e⟩ := nonempty_rotationQuotientRationalHomology_threeIso n hn
  rw [← e.toLinearEquiv.finrank_eq, finrank_rotationQuotientFourRationalHomology_three_eq]
  omega

/-- The critical geodesic thickening has a nonzero rational homology group in
degree `n + 4` for every `n ≥ 4`. -/
theorem finrank_criticalGeodesicSphereRationalHomology_add_four_pos (n : ℕ) (hn : 4 ≤ n) :
    0 < Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 4)) := by
  rw [show n + 4 = 2 + (n + 1) + 1 by omega]
  rw [(rationalHomologyIsoOfIntegralIso
    (criticalGeodesicSphereHomologySuccIso n 2)).toLinearEquiv.finrank_eq]
  exact finrank_rotationQuotientRationalHomology_three_pos n hn

/-- The critical chordal thickening has a nonzero rational homology group in
degree `n + 4` for every `n ≥ 4`. -/
theorem finrank_criticalChordalSphereRationalHomology_add_four_pos (n : ℕ) (hn : 4 ≤ n) :
    0 < Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 4)) := by
  rw [show n + 4 = 2 + (n + 1) + 1 by omega]
  rw [(rationalHomologyIsoOfIntegralIso
    (criticalChordalSphereHomologySuccIso n 2)).toLinearEquiv.finrank_eq]
  exact finrank_rotationQuotientRationalHomology_three_pos n hn

section EvenCup

open MonoidalCategory

private abbrev Rat := 𝟙_ (ModuleCat.{0} ℚ)

/-- Rational singular cohomology with coefficients in the field of rationals. -/
abbrev ratCoh (X : TopCat.{0}) (j : ℕ) : ModuleCat ℚ :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) j

/-- Pullback in rational singular cohomology. -/
abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (j : ℕ) :
    ratCoh Y j →ₗ[ℚ] ratCoh X j :=
  (TopCat.singularCohomologyMap f j).hom

/-- The rational singular cup product. -/
abbrev cup (X : TopCat.{0}) {p q j : ℕ} (h : p + q = j) :
    ratCoh X p →ₗ[ℚ] ratCoh X q →ₗ[ℚ] ratCoh X j :=
  X.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q j h

/-- Rational cup products commute with pullback. -/
theorem cup_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {p q j : ℕ}
    (h : p + q = j) (a : ratCoh Y p) (b : ratCoh Y q) :
    pull f j (cup Y h a b) = cup X h (pull f p a) (pull f q b) :=
  (TopCat.singularCup_naturality f ℚ (λ_ Rat).inv (λ_ Rat).hom p q j h a b).symm

private theorem cup_assoc (X : TopCat.{0}) {p q r t u j : ℕ}
    (h₁ : p + q = t) (h₂ : t + r = j) (h₃ : q + r = u) (h₄ : p + u = j)
    (a : ratCoh X p) (b : ratCoh X q) (c : ratCoh X r) :
    cup X h₂ (cup X h₁ a b) c = cup X h₄ a (cup X h₃ b c) :=
  X.singularCup_assoc_unit ℚ h₁ h₂ h₃ h₄ a b c

private theorem cup_comm_even (X : TopCat.{0}) {p q j : ℕ}
    (h : p + q = j) (h' : q + p = j) (he : Even (p * q))
    (a : ratCoh X p) (b : ratCoh X q) :
    cup X h a b = cup X h' b a := by
  have hc := X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
    (by simp [unitors_inv_equal]) h a b
  simpa only [he.neg_one_pow, one_smul] using hc.symm

private theorem cup_square_odd (X : TopCat.{0}) {p j : ℕ} (h : p + p = j) (hp : Odd p)
    (a : ratCoh X p) : cup X h a a = 0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  exact X.singularCup_self_eq_zero_of_odd ℚ (u := (λ_ Rat).inv)
    (by simp [unitors_inv_equal]) (μ := (λ_ Rat).hom) (by simp [unitors_inv_equal]) hp h a

private theorem cup_proj_ne_zero {X : TopCat.{0}} {p j : ℕ} (h : p + p = j)
    (a : ratCoh X p) (ha : a ≠ 0) :
    cup (X ⊗ X) h (pull (CartesianMonoidalCategory.fst X X) p a)
      (pull (CartesianMonoidalCategory.snd X X) p a) ≠ 0 := by
  have hf : X.singularCohomologyDualEquiv p a ≠ 0 := fun hf =>
    ha ((X.singularCohomologyDualEquiv p).injective (hf.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ : ∃ x, X.singularCohomologyDualEquiv p a x ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  obtain ⟨z, hz⟩ := X.exists_singularKronecker_singularCup_fst_snd_eq_mul X h a a x x
  have hx' : X.singularKronecker ℚ p a x ≠ 0 := by
    simpa only [TopCat.singularCohomologyDualEquiv_apply] using hx
  change (X ⊗ X).singularKronecker ℚ j
      (cup (X ⊗ X) h (pull (CartesianMonoidalCategory.fst X X) p a)
        (pull (CartesianMonoidalCategory.snd X X) p a)) z =
    X.singularKronecker ℚ p a x * X.singularKronecker ℚ p a x at hz
  intro hz'
  rw [hz', map_zero] at hz
  let v : ℚ := X.singularKronecker ℚ p a x
  change 0 = v * v at hz
  exact (mul_ne_zero (show v ≠ 0 from hx') (show v ≠ 0 from hx')) hz.symm

private theorem ratCoh_subsingleton_iff (X : TopCat.{0}) (j : ℕ) :
    Subsingleton (ratCoh X j) ↔ Subsingleton (fieldHomology ℚ X j) := by
  have e := X.singularCohomologyDualEquiv (k := ℚ) j
  refine e.toEquiv.subsingleton_congr.trans ⟨fun h => ?_, fun h => inferInstance⟩
  exact (Basis.eval_injective (Module.Free.chooseBasis ℚ (fieldHomology ℚ X j))).subsingleton

/-- Pullback along the first projection of a square. -/
abbrev leftPull (X : TopCat.{0}) (j : ℕ) :=
  pull (CartesianMonoidalCategory.fst X X) j

/-- Pullback along the second projection of a square. -/
abbrev rightPull (X : TopCat.{0}) (j : ℕ) :=
  pull (CartesianMonoidalCategory.snd X X) j

/-- Inclusion in the first factor, with the second factor fixed at `e`. -/
@[expose] def leftInclusion (X : TopCat.{0}) (e : X) : X ⟶ X ⊗ X :=
  CartesianMonoidalCategory.lift (𝟙 X) (TopCat.ofHom (ContinuousMap.const X e))

/-- Inclusion in the second factor, with the first factor fixed at `e`. -/
@[expose] def rightInclusion (X : TopCat.{0}) (e : X) : X ⟶ X ⊗ X :=
  CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const X e)) (𝟙 X)

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℕ)
    (a : ratCoh Z j) : pull f j (pull g j a) = pull (f ≫ g) j a :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (R := Rat) (M := Rat) (k := ℚ) f g j) a).symm

private theorem pull_id (X : TopCat.{0}) (j : ℕ) (a : ratCoh X j) :
    pull (𝟙 X) j a = a :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id
    (R := Rat) (M := Rat) (k := ℚ) X j) a

private theorem pull_const (X Y : TopCat.{0}) (e : Y) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh Y j) :
    pull (TopCat.ofHom (ContinuousMap.const X e)) j a = 0 := by
  have h := TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    (R := Rat) (M := Rat) (k := ℚ) (f := TopCat.ofHom (ContinuousMap.const X e))
    ⟨e, ⟨ContinuousMap.Homotopy.refl _⟩⟩ hj
  exact ConcreteCategory.congr_hom h a

private theorem pull_left_left (X : TopCat.{0}) (e : X) (j : ℕ) (a : ratCoh X j) :
    pull (leftInclusion X e) j (leftPull X j a) = a := by
  rw [pull_comp, leftInclusion, CartesianMonoidalCategory.lift_fst, pull_id]

private theorem pull_right_right (X : TopCat.{0}) (e : X) (j : ℕ) (a : ratCoh X j) :
    pull (rightInclusion X e) j (rightPull X j a) = a := by
  rw [pull_comp, rightInclusion, CartesianMonoidalCategory.lift_snd, pull_id]

private theorem pull_left_right (X : TopCat.{0}) (e : X) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh X j) :
    pull (leftInclusion X e) j (rightPull X j a) = 0 := by
  rw [pull_comp, leftInclusion, CartesianMonoidalCategory.lift_snd, pull_const X X e hj]

private theorem pull_right_left (X : TopCat.{0}) (e : X) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh X j) :
    pull (rightInclusion X e) j (leftPull X j a) = 0 := by
  rw [pull_comp, rightInclusion, CartesianMonoidalCategory.lift_fst, pull_const X X e hj]

/-- Pullback along a unital multiplication splits into the two projection classes
and a class vanishing on both factor inclusions when the dimensions agree. -/
theorem exists_pull_mul_decomposition {X : TopCat.{0}} (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {j : ℕ} (hj : j ≠ 0) [Module.Finite ℚ (ratCoh (X ⊗ X) j)]
    (W : Submodule ℚ (ratCoh (X ⊗ X) j))
    (hW₁ : ∀ w ∈ W, pull (leftInclusion X e) j w = 0)
    (hW₂ : ∀ w ∈ W, pull (rightInclusion X e) j w = 0)
    (hdim : finrank ℚ (ratCoh (X ⊗ X) j) ≤
      finrank ℚ (ratCoh X j) + finrank ℚ (ratCoh X j) + finrank ℚ W)
    (a : ratCoh X j) :
    ∃ w ∈ W, pull m j a = leftPull X j a + rightPull X j a + w := by
  let L := (LinearMap.coprod (leftPull X j) (rightPull X j)).coprod W.subtype
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨⟨x, y⟩, w⟩ h
    change leftPull X j x + rightPull X j y + (w : ratCoh (X ⊗ X) j) = 0 at h
    have hx := congrArg (pull (leftInclusion X e) j) h
    have hy := congrArg (pull (rightInclusion X e) j) h
    simp only [map_add, pull_left_left, pull_left_right X e hj, map_zero, hW₁ _ w.2,
      add_zero] at hx
    simp only [map_add, pull_right_right, pull_right_left X e hj, map_zero, hW₂ _ w.2,
      zero_add, add_zero] at hy
    subst x y
    simp only [map_zero, add_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  let : Module.Finite ℚ (ratCoh X j) := Module.Finite.of_injective (leftPull X j)
    fun x y h => by simpa only [pull_left_left] using congrArg (pull (leftInclusion X e) j) h
  let : Module.Finite ℚ W := Module.Finite.of_injective W.subtype Subtype.val_injective
  have hrank := LinearMap.finrank_range_of_inj hinj
  have hrange : finrank ℚ (LinearMap.range L) = finrank ℚ (ratCoh (X ⊗ X) j) := by
    apply le_antisymm (Submodule.finrank_le _)
    simpa only [hrank, finrank_prod] using hdim
  have hsurj := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange)
  obtain ⟨⟨⟨x, y⟩, w⟩, h⟩ := hsurj (pull m j a)
  change leftPull X j x + rightPull X j y + (w : ratCoh (X ⊗ X) j) = pull m j a at h
  have hx := congrArg (pull (leftInclusion X e) j) h
  have hy := congrArg (pull (rightInclusion X e) j) h
  simp only [map_add, pull_left_left, pull_left_right X e hj, hW₁ _ w.2, add_zero,
    pull_comp (leftInclusion X e) m, hm₁, pull_id] at hx
  simp only [map_add, pull_right_right, pull_right_left X e hj, hW₂ _ w.2, zero_add, add_zero,
    pull_comp (rightInclusion X e) m, hm₂, pull_id] at hy
  exact ⟨w, w.2, by simpa only [hx, hy] using h.symm⟩

private theorem ratCoh_subsingleton_of_even_cup_square {X : TopCat.{0}} (e : X)
    (m : X ⊗ X ⟶ X) (hm₁ : leftInclusion X e ≫ m = 𝟙 X)
    (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {j : ℕ} (hj : j ≠ 0) (he : Even j) [Module.Finite ℚ (ratCoh (X ⊗ X) j)]
    (hs : Subsingleton (ratCoh X (j + j))) (W : Submodule ℚ (ratCoh (X ⊗ X) j))
    (hW₁ : ∀ w ∈ W, pull (leftInclusion X e) j w = 0)
    (hW₂ : ∀ w ∈ W, pull (rightInclusion X e) j w = 0)
    (hdim : finrank ℚ (ratCoh (X ⊗ X) j) ≤
      finrank ℚ (ratCoh X j) + finrank ℚ (ratCoh X j) + finrank ℚ W)
    (hWcup : ∀ (a : ratCoh X j) (w : ratCoh (X ⊗ X) j), w ∈ W →
      cup (X ⊗ X) rfl (leftPull X j a) w = 0 ∧
      cup (X ⊗ X) rfl (rightPull X j a) w = 0 ∧ cup (X ⊗ X) rfl w w = 0) :
    Subsingleton (ratCoh X j) := by
  apply (subsingleton_iff_forall_eq 0).2
  intro a
  by_contra ha
  obtain ⟨w, hw, hm⟩ := exists_pull_mul_decomposition e m hm₁ hm₂ hj W hW₁ hW₂ hdim a
  obtain ⟨hlw, hrw, hww⟩ := hWcup a w hw
  let L := leftPull X j a
  let R := rightPull X j a
  let μ := cup (X ⊗ X) (show j + j = j + j from rfl)
  have hsq : cup X (show j + j = j + j from rfl) a a = 0 := hs.elim _ _
  have hnil : μ (L + R + w) (L + R + w) = 0 := by
    change pull m j a = L + R + w at hm
    rw [← hm, ← cup_natural, hsq, map_zero]
  have hL : μ L L = 0 := by
    change cup (X ⊗ X) rfl (leftPull X j a) (leftPull X j a) = 0
    rw [← cup_natural, hsq, map_zero]
  have hR : μ R R = 0 := by
    change cup (X ⊗ X) rfl (rightPull X j a) (rightPull X j a) = 0
    rw [← cup_natural, hsq, map_zero]
  have hcomm (x y : ratCoh (X ⊗ X) j) : μ x y = μ y x :=
    cup_comm_even _ rfl rfl (he.mul_right _) x y
  change μ L w = 0 at hlw
  change μ R w = 0 at hrw
  change μ w w = 0 at hww
  have hwL := (hcomm w L).trans hlw
  have hwR := (hcomm w R).trans hrw
  have hRL := hcomm R L
  have htwo : (2 : ℚ) • μ L R = 0 := by
    simpa only [map_add, LinearMap.add_apply, hL, hR, hlw, hrw, hww, hwL, hwR, hRL,
      zero_add, add_zero, two_smul] using hnil
  exact cup_proj_ne_zero rfl a ha ((smul_eq_zero.mp htwo).resolve_left (by decide))

private abbrev SpinFive := TopCat.of (realCliffordSpinGroupZero 5)

private theorem finrank_spinFiveHomology_zero :
    finrank ℚ (fieldHomology ℚ SpinFive 0) = 1 := by
  let : SimplyConnectedSpace SpinFive := simplyConnectedSpace_realCliffordSpinGroupZero _ (by decide)
  exact (asIso (SpinFive.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

private theorem finite_spinFiveHomology (j : ℕ) : Module.Finite ℚ (fieldHomology ℚ SpinFive j) := by
  by_cases hj : j = 0
  · subst j
    exact Module.finite_of_finrank_pos (finrank_spinFiveHomology_zero.symm ▸ Nat.one_pos)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  obtain ⟨U, V, hU, hV, hUV, ⟨eu⟩, ⟨ev⟩, ⟨euv⟩⟩ := exists_spinOrbitHomotopyCover 3
  let S := TopCat.sphere.{0} 3
  let P := S ⊗ S
  let e := spinFourSphereHomeomorph.toHomotopyEquiv
  let eU := eu.trans e
  let eV := ev.trans e
  let eI := euv.trans ((ContinuousMap.HomotopyEquiv.refl S).prodCongr e)
  let (i : ℕ) : Module.Finite ℚ (fieldHomology ℚ S i) :=
    ModuleCat.finite_singularHomology_sphere Rat 3 i
  let (i : ℕ) : Module.Finite ℚ (fieldHomology ℚ P i) :=
    (finite_finrank_fieldHomology_prod ℚ S S i).1
  let A := (TopCat.toSSet.obj (TopCat.of U)).homology Rat (q + 1)
  let B := (TopCat.toSSet.obj (TopCat.of V)).homology Rat (q + 1)
  let I := (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set SpinFive))).homology Rat q
  let eu' : A ≅ fieldHomology ℚ P (q + 1) := eU.singularHomologyIso Rat (q + 1)
  let ev' : B ≅ fieldHomology ℚ P (q + 1) := eV.singularHomologyIso Rat (q + 1)
  let ei' : I ≅ fieldHomology ℚ (S ⊗ P) q := eI.singularHomologyIso Rat q
  let : Module.Finite ℚ A := Module.Finite.equiv eu'.toLinearEquiv.symm
  let : Module.Finite ℚ B := Module.Finite.equiv ev'.toLinearEquiv.symm
  let : Module.Finite ℚ (fieldHomology ℚ (S ⊗ P) q) :=
    (finite_finrank_fieldHomology_prod ℚ S P q).1
  let hI : Module.Finite ℚ I := Module.Finite.equiv ei'.toLinearEquiv.symm
  let hB : Module.Finite ℚ ↑(A ⊞ B) :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd A B).toLinearEquiv.symm
  have hx := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (TopCat.mayerVietoris_exact₃ (X := SpinFive) Rat hU hV hUV (q + 1) q rfl)
  exact @finiteDimensional_of_exact ℚ (A ⊞ B : ModuleCat ℚ)
    (fieldHomology ℚ SpinFive (q + 1)) I _ _ _ _ _ _ _ _ _ hx hB hI

private theorem ratCoh_spinFive_subsingleton_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)) : Subsingleton (ratCoh SpinFive j) :=
  (ratCoh_subsingleton_iff SpinFive j).2
    (ModuleCat.isZero_iff_subsingleton.mp (isZero_spinFive_fieldHomology_of_notMem ℚ j hj))

private def spinFiveMul : SpinFive ⊗ SpinFive ⟶ SpinFive :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

private theorem spinFiveMul_left :
    leftInclusion SpinFive 1 ≫ spinFiveMul = 𝟙 SpinFive := by
  ext x
  exact congrArg Subtype.val (mul_one x)

private theorem spinFiveMul_right :
    rightInclusion SpinFive 1 ≫ spinFiveMul = 𝟙 SpinFive := by
  ext x
  exact congrArg Subtype.val (one_mul x)

private theorem finrank_spinFiveHomology_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)) : finrank ℚ (fieldHomology ℚ SpinFive j) = 0 :=
  ModuleCat.finrank_eq_zero_of_isZero (isZero_spinFive_fieldHomology_of_notMem ℚ j hj)

private theorem ratCoh_spinFive_four_subsingleton : Subsingleton (ratCoh SpinFive 4) := by
  let (j : ℕ) : Module.Finite ℚ (fieldHomology ℚ SpinFive j) := finite_spinFiveHomology j
  let : Module.Finite ℚ (ratCoh (SpinFive ⊗ SpinFive) 4) :=
    ((SpinFive ⊗ SpinFive).finite_singularCohomology_iff 4).2
      (finite_finrank_fieldHomology_prod ℚ SpinFive SpinFive 4).1
  apply ratCoh_subsingleton_of_even_cup_square (X := SpinFive) 1 spinFiveMul spinFiveMul_left
    spinFiveMul_right (j := 4) (by decide) (by decide)
    (ratCoh_spinFive_subsingleton_of_notMem 8 (by decide)) ⊥
  · intro w hw
    rw [(Submodule.mem_bot ℚ).mp hw, map_zero]
  · intro w hw
    rw [(Submodule.mem_bot ℚ).mp hw, map_zero]
  · have hX : finrank ℚ (ratCoh SpinFive 4) = finrank ℚ (fieldHomology ℚ SpinFive 4) :=
      TopCat.finrank_singularCohomology SpinFive 4
    have hP : finrank ℚ (ratCoh (SpinFive ⊗ SpinFive) 4) =
        finrank ℚ (fieldHomology ℚ (SpinFive ⊗ SpinFive) 4) :=
      TopCat.finrank_singularCohomology (SpinFive ⊗ SpinFive) 4
    rw [finrank_bot, add_zero, hP, hX, (finite_finrank_fieldHomology_prod ℚ SpinFive SpinFive 4).2,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, finrank_spinFiveHomology_zero,
      finrank_spinFiveHomology_of_notMem 1 (by decide), finrank_spinFiveHomology_of_notMem 2 (by decide)]
  · intro a w hw
    rw [(Submodule.mem_bot ℚ).mp hw]
    simp

/-- The compact group `Spin(5)` has zero degree-four rational homology. -/
theorem isZero_spinFiveRationalHomology_four :
    IsZero (((singularChains ℚ).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology 4) :=
  ModuleCat.isZero_iff_subsingleton.mpr ((ratCoh_subsingleton_iff SpinFive 4).1
    ratCoh_spinFive_four_subsingleton)

/-- The four-dimensional simplex rotation quotient has zero degree-four rational homology. -/
theorem isZero_rotationQuotientFourRationalHomology_four :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 4) :=
  isZero_spinFiveRationalHomology_four.of_iso
    (spinRationalHomologyIsoRotation 4 4 (by decide) ≪≫ rotationQuotientRationalHomologyIso 4 4).symm

/-- The third rational Betti number of the four-dimensional simplex rotation quotient is one. -/
theorem finrank_rotationQuotientFourRationalHomology_three :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 3) = 1 := by
  rw [finrank_rotationQuotientFourRationalHomology_three_eq,
    ModuleCat.finrank_eq_zero_of_isZero isZero_rotationQuotientFourRationalHomology_four, zero_add]

private theorem ratCoh_spinFive_six_subsingleton : Subsingleton (ratCoh SpinFive 6) := by
  let X := SpinFive
  let (j : ℕ) : Module.Finite ℚ (fieldHomology ℚ X j) := finite_spinFiveHomology j
  let : Module.Finite ℚ (ratCoh (X ⊗ X) 6) :=
    ((X ⊗ X).finite_singularCohomology_iff 6).2 (finite_finrank_fieldHomology_prod ℚ X X 6).1
  let e := spinRationalHomologyIsoRotation 4 3 (by decide) ≪≫ rotationQuotientRationalHomologyIso 4 3
  have h₃ : finrank ℚ (fieldHomology ℚ X 3) = 1 :=
    e.toLinearEquiv.finrank_eq.trans finrank_rotationQuotientFourRationalHomology_three
  have hc₃ : finrank ℚ (ratCoh X 3) = 1 := (X.finrank_singularCohomology 3).trans h₃
  let : Nontrivial (ratCoh X 3) := Module.nontrivial_of_finrank_pos (hc₃.symm ▸ Nat.one_pos)
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh X 3)
  let l := leftPull X 3 a
  let r := rightPull X 3 a
  let z := cup (X ⊗ X) (show 3 + 3 = 6 by decide) l r
  let W : Submodule ℚ (ratCoh (X ⊗ X) 6) := ℚ ∙ z
  have hz : z ≠ 0 := cup_proj_ne_zero (by decide : 3 + 3 = 6) a ha
  have hodd (x : ratCoh (X ⊗ X) 3) : cup (X ⊗ X) (show 3 + 3 = 6 by decide) x x = 0 :=
    cup_square_odd _ rfl (by decide) x
  have h₉ := ratCoh_spinFive_subsingleton_of_notMem 9 (by decide)
  apply ratCoh_subsingleton_of_even_cup_square (X := X) 1 spinFiveMul spinFiveMul_left
    spinFiveMul_right (j := 6) (by decide) (by decide)
    (ratCoh_spinFive_subsingleton_of_notMem 12 (by decide)) W
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change pull (leftInclusion X 1) 6 (c • cup (X ⊗ X) rfl (leftPull X 3 a) (rightPull X 3 a)) = 0
    rw [map_smul, cup_natural, pull_left_right X 1 (by decide : 3 ≠ 0), map_zero, smul_zero]
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change pull (rightInclusion X 1) 6 (c • cup (X ⊗ X) rfl (leftPull X 3 a) (rightPull X 3 a)) = 0
    rw [map_smul, cup_natural, pull_right_left X 1 (by decide : 3 ≠ 0), map_zero,
      LinearMap.zero_apply, smul_zero]
  · have hX : finrank ℚ (ratCoh X 6) = finrank ℚ (fieldHomology ℚ X 6) :=
      TopCat.finrank_singularCohomology X 6
    have hP : finrank ℚ (ratCoh (X ⊗ X) 6) = finrank ℚ (fieldHomology ℚ (X ⊗ X) 6) :=
      TopCat.finrank_singularCohomology (X ⊗ X) 6
    rw [show finrank ℚ W = 1 from finrank_span_singleton hz, hP, hX,
      (finite_finrank_fieldHomology_prod ℚ X X 6).2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hz₀ : finrank ℚ (fieldHomology ℚ X 0) = 1 := finrank_spinFiveHomology_zero
    have hz₁ : finrank ℚ (fieldHomology ℚ X 1) = 0 := finrank_spinFiveHomology_of_notMem 1 (by decide)
    have hz₂ : finrank ℚ (fieldHomology ℚ X 2) = 0 := finrank_spinFiveHomology_of_notMem 2 (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, hz₀, hz₁, hz₂, h₃,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
    omega
  · intro b w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    let P := X ⊗ X
    have hba : cup X (show 6 + 3 = 9 by decide) b a = 0 := h₉.elim _ _
    have hl : cup P (show 6 + 3 = 9 by decide) (leftPull X 6 b) l = 0 := by
      change cup P _ (leftPull X 6 b) (leftPull X 3 a) = 0
      rw [← cup_natural, hba, map_zero]
    have hr : cup P (show 6 + 3 = 9 by decide) (rightPull X 6 b) r = 0 := by
      change cup P _ (rightPull X 6 b) (rightPull X 3 a) = 0
      rw [← cup_natural, hba, map_zero]
    have hlz : cup P (show 6 + 6 = 12 by decide) (leftPull X 6 b) z = 0 := by
      change cup P _ (leftPull X 6 b) (cup P rfl l r) = 0
      rw [← cup_assoc P (show 6 + 3 = 9 by decide) (by decide) rfl (by decide), hl,
        map_zero, LinearMap.zero_apply]
    have hrz : cup P (show 6 + 6 = 12 by decide) (rightPull X 6 b) z = 0 := by
      change cup P _ (rightPull X 6 b) (cup P rfl l r) = 0
      rw [← cup_assoc P (show 6 + 3 = 9 by decide) (by decide) rfl (by decide),
        cup_comm_even P (show 6 + 3 = 9 by decide) (by decide) (by decide : Even (6 * 3)),
        cup_assoc P (show 3 + 6 = 9 by decide) (by decide) (show 6 + 3 = 9 by decide)
          (by decide), hr, map_zero]
    have hzr : cup P (show 6 + 3 = 9 by decide) z r = 0 := by
      change cup P _ (cup P rfl l r) r = 0
      rw [cup_assoc P rfl (by decide) rfl (by decide), hodd r, map_zero]
    have hzz : cup P (show 6 + 6 = 12 by decide) z z = 0 := by
      nth_rw 1 [show z = cup P rfl l r from rfl]
      rw [cup_assoc P rfl (by decide) (show 3 + 6 = 9 by decide) (by decide),
        cup_comm_even P (show 3 + 6 = 9 by decide) (by decide) (by decide : Even (3 * 6)),
        hzr, map_zero]
    change cup P (show 6 + 6 = 12 by decide) (leftPull X 6 b) (c • z) = 0 ∧
      cup P (show 6 + 6 = 12 by decide) (rightPull X 6 b) (c • z) = 0 ∧
      cup P (show 6 + 6 = 12 by decide) (c • z) (c • z) = 0
    simp only [map_smul, LinearMap.smul_apply, hlz, hrz, hzz, smul_zero, and_self]

/-- The compact group `Spin(5)` has zero degree-six rational homology. -/
theorem isZero_spinFiveRationalHomology_six :
    IsZero (((singularChains ℚ).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology 6) :=
  ModuleCat.isZero_iff_subsingleton.mpr ((ratCoh_subsingleton_iff SpinFive 6).1
    ratCoh_spinFive_six_subsingleton)

/-- The four-dimensional simplex rotation quotient has zero degree-six rational homology. -/
theorem isZero_rotationQuotientFourRationalHomology_six :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 6) :=
  isZero_spinFiveRationalHomology_six.of_iso
    (spinRationalHomologyIsoRotation 4 6 (by decide) ≪≫ rotationQuotientRationalHomologyIso 4 6).symm

/-- The seventh rational Betti number of the four-dimensional simplex rotation quotient is one. -/
theorem finrank_rotationQuotientFourRationalHomology_seven :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 7) = 1 := by
  rw [finrank_rotationQuotientFourRationalHomology_seven_eq,
    ModuleCat.finrank_eq_zero_of_isZero isZero_rotationQuotientFourRationalHomology_six, zero_add]

end EvenCup

private theorem finrank_rotationQuotientFourRationalHomology_zero :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 0) = 1 := by
  let e := spinRationalHomologyIsoRotation 4 0 (by decide) ≪≫ rotationQuotientRationalHomologyIso 4 0
  exact e.toLinearEquiv.finrank_eq.symm.trans finrank_spinFiveHomology_zero

private theorem finrank_rotationQuotientFourRationalHomology_ten :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 10) = 1 := by
  let pt := TopCat.of PUnit.{1}
  let : PathConnectedSpace pt := by change PathConnectedSpace PUnit; infer_instance
  let f := (rotationQuotientTopHomologyLinearEquiv 4).toModuleIso ≪≫
    (asIso (pt.singularHomology₀ε (ModuleCat.of ℤ ℤ))).symm
  let e₀ : fieldHomology ℚ pt 0 ≅ Rat := asIso (pt.singularHomology₀ε Rat)
  let e := rationalHomologyIsoOfIntegralIso f ≪≫ e₀
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- The rational Betti numbers of the four-dimensional simplex rotation quotient are one
in degrees zero, three, seven, and ten, and zero in every other degree. -/
theorem finrank_rotationQuotientFourRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 4))).homology j) =
      if j ∈ ({0, 3, 7, 10} : Finset ℕ) then 1 else 0 := by
  by_cases hj : j ∈ ({0, 3, 7, 10} : Finset ℕ)
  · rw [ite_eq_left hj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact finrank_rotationQuotientFourRationalHomology_zero
    · exact finrank_rotationQuotientFourRationalHomology_three
    · exact finrank_rotationQuotientFourRationalHomology_seven
    · exact finrank_rotationQuotientFourRationalHomology_ten
  · rw [ite_eq_right hj]
    apply ModuleCat.finrank_eq_zero_of_isZero
    by_cases h₄ : j = 4
    · subst j
      exact isZero_rotationQuotientFourRationalHomology_four
    by_cases h₆ : j = 6
    · subst j
      exact isZero_rotationQuotientFourRationalHomology_six
    exact isZero_rotationQuotientFourRationalHomology_of_notMem j (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
      omega)

/-- The degree-three rational Betti number of the simplex rotation quotient is one
whenever the sphere dimension is at least four. -/
theorem finrank_rotationQuotientRationalHomology_three (n : ℕ) (hn : 4 ≤ n) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 3) = 1 := by
  obtain ⟨e⟩ := nonempty_rotationQuotientRationalHomology_threeIso n hn
  exact e.toLinearEquiv.finrank_eq.symm.trans finrank_rotationQuotientFourRationalHomology_three

/-- The critical geodesic thickening of the four-sphere has rational Betti number one in
degrees zero, eight, twelve, and fifteen, and zero in every other degree. -/
theorem finrank_criticalGeodesicFourSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 4))
        (Real.arccos (-1 / ((4 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 8, 12, 15} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 4))
      (Real.arccos (-1 / ((4 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 4).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self ℚ)
  by_cases hj₆ : 6 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₆
    have hmem : b + 1 ∈ ({0, 3, 7, 10} : Finset ℕ) ↔
        b + 6 ∈ ({0, 8, 12, 15} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc
      _ = _ := (rationalHomologyIsoOfIntegralIso
        (criticalGeodesicSphereHomologySuccIso 4 b)).toLinearEquiv.finrank_eq
      _ = _ := by
        rw [finrank_rotationQuotientFourRationalHomology]
        by_cases hm : b + 1 ∈ ({0, 3, 7, 10} : Finset ℕ)
        · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mpr h))]
  · rw [ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)]
    exact ModuleCat.finrank_eq_zero_of_isZero
      (isZero_criticalGeodesicFourSphereRationalHomology_of_notMem j (by omega) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega))

/-- The critical chordal thickening of the four-sphere has rational Betti number one in
degrees zero, eight, twelve, and fifteen, and zero in every other degree. -/
theorem finrank_criticalChordalFourSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 4)
        (Real.sqrt (2 + 2 / ((4 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 8, 12, 15} : Finset ℕ) then 1 else 0 :=
  (((theorem_5_4_chordal 4).trans (theorem_5_4_geodesic 4).symm).singularHomologyIso
    (ModuleCat.of ℚ ℚ) j).toLinearEquiv.finrank_eq.trans
      (finrank_criticalGeodesicFourSphereRationalHomology j)

end TopComb.CriticalSphere
