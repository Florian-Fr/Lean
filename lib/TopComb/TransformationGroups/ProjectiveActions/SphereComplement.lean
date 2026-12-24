module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Homotopy.Freudenthal.Meridian
public import TopComb.Cech.SingularComparisonNaturality
public import TopComb.TransformationGroups.ComplementaryDimensionSectionAcyclic

/-!
# Maps from the complement of a sphere in a sphere to a sphere

Let `X = Sⁿ - A` be the complement of an embedded sphere `A` of dimension `d - 1`, and `m = n - d`,
so that `X` has the integral homology of `Sᵐ`. If `f : X → Sᵐ`, `m ≥ 1`, is a map and
`i, j : Sᵐ → X` are maps such that the degrees of `f ∘ i` and `f ∘ j` are relatively prime, then the
image of `f_* : H_m(X; ℤ) ≅ ℤ → H_m(Sᵐ; ℤ) ≅ ℤ` contains two relatively prime multiples of a
generator. So `f_*` is an isomorphism.

* `TopComb.isIso_singularHomology_of_isCoprime_sphereDegree`: `f` induces isomorphisms in integral
  homology;
* `TopComb.isIso_cohomologyMap_of_isIso_singularHomology`: a map which is an isomorphism in integral
  homology is an isomorphism in Čech cohomology with coefficients in every abelian group, for spaces
  on which the Čech and the singular cohomology agree.
-/

@[expose] public section

noncomputable section

open Set Metric Module CategoryTheory Limits TauCeti AlgebraicTopology

namespace TopComb

section Homology

variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [Nontrivial W] {h : sphere (0 : E) 1 → sphere (0 : F) 1}

/-- The complement of a sphere of codimension at least `2` in a sphere is path connected. -/
theorem pathConnectedSpace_sphere_compl_range {m : ℕ} (hF : finrank ℝ F = m + 1 + finrank ℝ E + 1)
    (hc : Continuous h) (hi : Function.Injective h) [Nonempty ↥(range h)ᶜ] :
    PathConnectedSpace ↥(range h)ᶜ :=
  pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (K := ℤ)
    (X := TopCat.of ↥(range h)ᶜ) (isZero_reducedSingularHomologyFunctor_sphere_compl_range_sphere
      (ModuleCat.of ℤ ℤ) hF hc hi (by omega))

/-- A surjective homomorphism between groups isomorphic to `ℤ` is bijective. -/
theorem bijective_of_surjective_of_equiv_int {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (e : A ≃ₗ[ℤ] ℤ) (e' : B ≃ₗ[ℤ] ℤ) (f : A →ₗ[ℤ] B)
    (hf : Function.Surjective f) : Function.Bijective f := by
  let g : ℤ →ₗ[ℤ] ℤ := e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  have hg : Function.Surjective g := e'.surjective.comp (hf.comp e.symm.surjective)
  have hg' : Function.Injective g := OrzechProperty.injective_of_surjective_endomorphism g hg
  refine ⟨fun x y hxy => e.injective (hg' ?_), hf⟩
  change e' (f (e.symm (e x))) = e' (f (e.symm (e y)))
  rw [e.symm_apply_apply, e.symm_apply_apply, hxy]

/-- A homomorphism `f : A → B` with maps `i, j : B → A` such that `f ∘ i` and `f ∘ j` are the
multiplications by relatively prime integers is surjective. -/
theorem surjective_of_isCoprime {A B : Type*} [AddCommGroup A] [AddCommGroup B] {a b : ℤ}
    (hab : IsCoprime a b) (f : A →+ B) (i j : B →+ A) (hi : ∀ z, f (i z) = a • z)
    (hj : ∀ z, f (j z) = b • z) : Function.Surjective f := fun z => by
  obtain ⟨u, v, huv⟩ := hab
  exact ⟨u • i z + v • j z, by
    rw [map_add, map_zsmul, map_zsmul, hi, hj, smul_smul, smul_smul, ← add_smul, huv, one_smul]⟩

/-- A self-map of the unit sphere acts in top homology as the multiplication by its degree. -/
theorem singularHomologyFunctor_map_apply_of_sphereDegree {m : ℕ}
    (hW : finrank ℝ W = m + 2) (g : C(sphere (0 : W) 1, sphere (0 : W) 1))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : W) 1))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom g)).hom z = g.sphereDegree • z := by
  have h1 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom g)).hom = g.sphereDegree • LinearMap.id :=
    g.singularHomologyMap_eq_sphereDegree_smul hW
  rw [h1]
  simp

/-- **Homology isomorphisms by relatively prime degrees.** Let `X = Sⁿ - A` be the complement of an
embedded sphere `A` of dimension `d - 1`, `m = n - d ≥ 1`, and let `f : X → Sᵐ` and `i, j : Sᵐ → X`
be maps. If the degrees of `f ∘ i` and `f ∘ j` are relatively prime, then `f` induces isomorphisms
in integral homology. -/
theorem isIso_singularHomology_of_isCoprime_sphereDegree {m : ℕ}
    (hF : finrank ℝ F = m + 1 + finrank ℝ E + 1) (hc : Continuous h) (hi : Function.Injective h)
    (hW : finrank ℝ W = m + 2) (f : C(↥(range h)ᶜ, sphere (0 : W) 1))
    (i j : C(sphere (0 : W) 1, ↥(range h)ᶜ))
    (hij : IsCoprime (f.comp i).sphereDegree (f.comp j).sphereDegree) (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)) := by
  let R := ModuleCat.of ℤ ℤ
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : W) 1) :=
    (NormedSpace.sphere_nonempty (E := W) (x := 0).mpr zero_le_one).coe_sort
  have : Nonempty ↥(range h)ᶜ := ⟨i x₀⟩
  have hX := pathConnectedSpace_sphere_compl_range hF hc hi
  have hS : PathConnectedSpace (sphere (0 : W) 1) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, hW]
      exact_mod_cast (by omega : 1 < m + 2)) 0 zero_le_one)
  -- the reduced homology of the sphere
  have hEW : finrank ℝ W = finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (m + 2)))) :=
    hW.trans (finrank_euclideanSpace_ulift_fin.{0} (m + 2)).symm
  let sp (k : ℕ) := reducedSingularHomologySphereIsoOfFinrankEq R hEW k
  rcases q with - | k
  · exact Freudenthal.isIso_hmap_zero f
  by_cases hk : k = m
  · subst hk
    let eS : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj R).obj
        (TopCat.of (sphere (0 : W) 1)) ≃ₗ[ℤ] ℤ :=
      (((reducedSingularHomologySuccIso R k).app _).symm ≪≫ sp (k + 1) ≪≫
        reducedSingularHomologySphereIso R
          ((EuclideanSpace.basisFun (ULift.{0} (Fin (k + 2))) ℝ).reindex Equiv.ulift)).toLinearEquiv
    let eX : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj R).obj
        (TopCat.of ↥(range h)ᶜ) ≃ₗ[ℤ] ℤ :=
      (((reducedSingularHomologySuccIso R k).app _).symm ≪≫
        reducedSingularHomologySphereComplRangeSphereIso R hF hc hi).toLinearEquiv
    let Φ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
      (singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj R
    have hs : Function.Surjective (Φ.map (TopCat.ofHom f)).hom := by
      refine surjective_of_isCoprime hij (Φ.map (TopCat.ofHom f)).hom.toAddMonoidHom
        (Φ.map (TopCat.ofHom i)).hom.toAddMonoidHom
        (Φ.map (TopCat.ofHom j)).hom.toAddMonoidHom
        (fun z => ?_) (fun z => ?_)
      · refine Eq.trans ?_ (singularHomologyFunctor_map_apply_of_sphereDegree hW (f.comp i) z)
        exact (ConcreteCategory.comp_apply _ _ z).symm.trans (ConcreteCategory.congr_hom
          (Φ.map_comp _ _).symm z)
      · refine Eq.trans ?_ (singularHomologyFunctor_map_apply_of_sphereDegree hW (f.comp j) z)
        exact (ConcreteCategory.comp_apply _ _ z).symm.trans (ConcreteCategory.congr_hom
          (Φ.map_comp _ _).symm z)
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_of_surjective_of_equiv_int eX eS _ hs)
  · have h1 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj R).obj
        (TopCat.of ↥(range h)ᶜ)) :=
      (isZero_reducedSingularHomologyFunctor_sphere_compl_range_sphere R hF hc hi
        (i := k + 1) (by omega)).of_iso ((reducedSingularHomologySuccIso R k).app _).symm
    have h2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj R).obj
        (TopCat.of (sphere (0 : W) 1))) :=
      ((isZero_reducedSingularHomologyFunctor_sphere_of_ne R (n := m + 1) (k := k + 1) (by simp)
        (by omega)).of_iso (sp (k + 1))).of_iso ((reducedSingularHomologySuccIso R k).app _).symm
    exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩

end Homology

section Cohomology

open Cech

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homology isomorphism is an isomorphism in Čech cohomology**, for spaces on which the Čech
and the singular cohomology agree. -/
theorem isIso_cohomologyMap_of_isIso_singularHomology (f : C(X, Y)) (M : ModuleCat.{0} ℤ)
    (hX : ∀ q, IsIso (cechToSingular (TopCat.of X) ℤ M q))
    (hY : ∀ q, IsIso (cechToSingular (TopCat.of Y) ℤ M q))
    (h : ∀ q, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f))) (q : ℕ) :
    IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel M q f.continuous (fun _ _ => rfl)
      (empty_subset (f ⁻¹' ∅))) := by
  have h1 := cohomologyMap_comp_cechToSingular (TopCat.ofHom f) ℤ M q
  have h2 := isIso_singularMap_of_isIso_singularHomology (TopCat.ofHom f) h M q
  have := hX q
  have := hY q
  have h3 : IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel M q f.continuous (fun _ _ => rfl)
      (empty_subset (f ⁻¹' ∅)) ≫ cechToSingular (TopCat.of X) ℤ M q) := by
    refine (congrArg IsIso h1).mpr ?_
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (cechToSingular (TopCat.of X) ℤ M q)

end Cohomology

end TopComb
