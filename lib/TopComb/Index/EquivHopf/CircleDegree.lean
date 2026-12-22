module

public import TopComb.Index.BoundaryDegree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Winding
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Degree of circle maps

The connecting morphism of the punctured plane, followed by radial projection,
identifies the local degree of the cone with the homological degree of the boundary
map. Thus the homological degree of a circle map is its winding number. In particular
the power maps used in Example 2.3 of Kushkuley and Balanov have the indicated degrees
for either orientation of the circle.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti TopComb.BoundaryDegree
open Module

namespace TopComb.EquivHopf

variable (o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1)

private theorem degree_circle_eq_localDegree (oC : HomologicalOrientation ℂ ℂ 2)
    (u : C(Circle, Circle)) (F : C(ℂ, ℂ)) (hN : ∀ z, ‖F z‖ = ‖z‖)
    (hr : ∀ z : ({0}ᶜ : Set ℂ), F z = ‖(z : ℂ)‖ • (u (radial ℂ z) : ℂ)) :
    o.degree o finrank_euclideanSpace_fin u =
      oC.localDegree oC Complex.finrank_real_complex F 0 := by
  have h0 : F ⁻¹' {0} ⊆ ({0} : Set ℂ) := by
    intro z hz
    exact norm_eq_zero.mp ((hN z).symm.trans (norm_eq_zero.mpr hz))
  have hc : IsCompact (F ⁻¹' {0}) := (finite_singleton _ |>.subset h0).isCompact
  have hmaps : MapsTo F ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ hz h => hz (h0 h)
  let g : puncturedPair ℂ ⟶ puncturedPair ℂ := TopPair.ofSubsetMap (TopCat.ofHom F) hmaps
  have hA : TopPair.singularHomologyMap g Rℤ 2 (oC 0).val =
      oC.localDegree oC Complex.finrank_real_complex F 0 • (oC 0).val := by
    have hg : TopPair.singularHomologyMap g Rℤ 2 = localHomologyMap Rℤ F h0 2 :=
      (localHomologyMap_def Rℤ F h0 2).symm
    rw [hg, ← oC.fundamentalClassOn_singleton Complex.finrank_real_complex 0 isCompact_singleton,
      ← localHomologyRestriction_comp_localHomologyMap Rℤ F h0 (subset_refl _),
      ConcreteCategory.comp_apply, oC.localHomologyRestriction_fundamentalClassOn_of_subset
        Complex.finrank_real_complex isCompact_singleton hc h0,
      oC.fundamentalClassOn_singleton Complex.finrank_real_complex 0 isCompact_singleton]
    exact oC.localHomologyMap_fundamentalClassOn_preimage_singleton oC
      Complex.finrank_real_complex F hc
  have hsnd : TopPair.Hom.snd g ≫ TopCat.ofHom (radial ℂ) =
      TopCat.ofHom (radial ℂ) ≫ TopCat.ofHom u := by
    ext z
    change (radial ℂ (TopPair.Hom.snd g z) : ℂ) = (u (radial ℂ z) : ℂ)
    erw [coe_radial_apply, TopPair.ofSubsetMap_snd_apply]
    let w : ({0}ᶜ : Set ℂ) := z
    change ‖F w‖⁻¹ • F w = (u (radial ℂ w) : ℂ)
    rw [hN, hr w, inv_smul_smul₀ (norm_ne_zero_iff.mpr w.property)]
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Rℤ
  have hcomp : TopPair.singularHomologyMap g Rℤ 2 ≫ radialδ ℂ 0 =
      radialδ ℂ 0 ≫ H.map (TopCat.ofHom u) := by
    refine (TopPair.singularHomologyδ_naturality_assoc Rℤ g 2 1 rfl
      (H.map (TopCat.ofHom (radial ℂ)))).symm.trans ?_
    change (((puncturedPair ℂ).singularHomologyδ Rℤ 2 1 rfl ≫ H.map (TopPair.Hom.snd g)) ≫
      H.map (TopCat.ofHom (radial ℂ))) = _
    erw [Category.assoc, ← Functor.map_comp, hsnd, Functor.map_comp, ← Category.assoc]
  apply oC.zsmul_left_injective Complex.finrank_real_complex 0
  apply (ConcreteCategory.bijective_of_isIso (radialδ ℂ 0)).1
  dsimp only
  erw [map_zsmul, ← hA, ← ConcreteCategory.comp_apply, hcomp, ConcreteCategory.comp_apply]
  exact (o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin u
    (radialδ ℂ 0 (oC 0).val)).symm

/-- Homological degree agrees with the winding number for every continuous circle map. -/
theorem degree_circle_eq_circleDegree (u : C(Circle, Circle)) :
    o.degree o finrank_euclideanSpace_fin u = u.circleDegree := by
  let f : sphere (0 : ℂ) 1 → ℂ := fun z => (u z : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp u.continuous
  have hu : ∀ z, ‖f z‖ = 1 := fun z => Circle.norm_coe (u z)
  let F : C(ℂ, ℂ) := ⟨sphereCone f, continuous_sphereCone hf (fun z => (hu z).le)⟩
  have hN : ∀ z, ‖F z‖ = ‖z‖ := norm_sphereCone hu
  have hr : ∀ z : ({0}ᶜ : Set ℂ), F z = ‖(z : ℂ)‖ • (u (radial ℂ z) : ℂ) := by
    intro z
    have hz : ‖(z : ℂ)‖ • (radial ℂ z : ℂ) = (z : ℂ) := by
      rw [coe_radial_apply, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.property)]
    exact (congrArg F hz.symm).trans (sphereCone_smul_coe (f := f) (norm_nonneg _) _)
  obtain ⟨oC⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ℂ) Complex.finrank_real_complex
  rw [degree_circle_eq_localDegree o oC u F hN hr, ← Circle.degree_toBasedLoop]
  refine oC.localDegree_eq_degree_toBasedLoop (r := 1) one_pos (fun z hz => ?_) ?_
  · exact norm_pos_iff.mp (by rw [hN]; exact one_pos.trans_le hz)
  · intro ζ
    have hb : F ζ = (u ζ : ℂ) := sphereCone_coe (f := f) ζ
    simp [hb]

/-- Integer powers, including orientation-reversing powers. -/
theorem degree_circle_zpow (n : ℤ) :
    o.degree o finrank_euclideanSpace_fin ⟨fun z : Circle => z ^ n, continuous_zpow n⟩ = n := by
  rw [degree_circle_eq_circleDegree, ContinuousMap.circleDegree_zpow]

/-- The degree of the natural power map on the circle is the exponent. -/
theorem degree_circle_pow (n : ℕ) :
    o.degree o finrank_euclideanSpace_fin ⟨fun z : Circle => z ^ n, continuous_pow n⟩ = n := by
  simpa only [zpow_natCast] using degree_circle_zpow o n

end TopComb.EquivHopf
