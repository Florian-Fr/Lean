module

public import TopComb.Index.EquivHopf.NormalCone
public import TopComb.Index.EquivHopf.ProductIndex

/-!
# Local index of a homogeneous extension

For two oriented Euclidean spaces of the same dimension at least two, the local
index at the vertex of a cone equals the homological degree of the map of unit
spheres, oriented as boundaries. This computes the normal factor of a product
index in Kushkuley and Balanov, Chapter 3.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti TopComb.BoundaryDegree Module

namespace TopComb.EquivHopf

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] {m : ℕ} [hE : Fact (finrank ℝ E = m + 1 + 1)]
  [hV : Fact (finrank ℝ V = m + 1 + 1)] (oE : HomologicalOrientation E E (m + 1 + 1))
  (oV : HomologicalOrientation V V (m + 1 + 1))

/-- Orient the unit sphere by the radial image of the ambient orientation at zero. -/
def sphereBoundaryOrientation :
    HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
  (exists_orientation_fundamentalClass_eq finrank_euclideanSpace_fin
    (isFundamentalClass_sphereClass oE)).choose

theorem fundamentalClass_sphereBoundaryOrientation :
    (sphereBoundaryOrientation oE).fundamentalClass finrank_euclideanSpace_fin = sphereClass oE :=
  (exists_orientation_fundamentalClass_eq finrank_euclideanSpace_fin
    (isFundamentalClass_sphereClass oE)).choose_spec

private theorem pointFibreMap_at_zero (f : C(E, V)) (y : V) (hy : f 0 = y)
    (h : MapsTo f ({0}ᶜ : Set E) ({y}ᶜ : Set V)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) h) Rℤ (m + 1 + 1)
      (oE 0).val = oE.localIndex oV f 0 • (oV y).val := by
  subst y
  exact pointFibreMap_localIndex oE oV hE.out hV.out (f := f) (x := 0)
    (fun _ ha => by_contra fun hx => h hx ha)

variable (u : C(sphere (0 : E) 1, sphere (0 : V) 1))

/-- Naturality of the connecting morphism and of radial projection expresses
the image of the boundary class in terms of the local index. -/
theorem map_sphereClass_normalCone :
    (intHomology (m + 1)).map (TopCat.ofHom u) (sphereClass oE) =
      oE.localIndex oV (normalCone u) 0 • sphereClass oV := by
  have hm : MapsTo (normalCone u) ({0}ᶜ : Set E) ({0}ᶜ : Set V) :=
    fun x hx he => hx ((normalCone_eq_zero_iff u x).mp he)
  let g : puncturedPair E ⟶ puncturedPair V := TopPair.ofSubsetMap (TopCat.ofHom (normalCone u)) hm
  have hA : TopPair.singularHomologyMap g Rℤ (m + 1 + 1) (oE 0).val =
      oE.localIndex oV (normalCone u) 0 • (oV 0).val :=
    pointFibreMap_at_zero oE oV _ _ (normalCone_zero u) hm
  have hsnd : TopPair.Hom.snd g ≫ TopCat.ofHom (radial V) =
      TopCat.ofHom (radial E) ≫ TopCat.ofHom u := by
    ext z
    change (radial V (TopPair.Hom.snd g z) : V) = (u (radial E z) : V)
    erw [coe_radial_apply, TopPair.ofSubsetMap_snd_apply]
    let w : ({0}ᶜ : Set E) := z
    have hw : ‖(w : E)‖ • (radial E w : E) = (w : E) := by
      rw [coe_radial_apply, smul_inv_smul₀ (norm_ne_zero_iff.mpr w.property)]
    change ‖normalCone u w‖⁻¹ • normalCone u w = (u (radial E w) : V)
    rw [normalCone_norm, (congrArg (normalCone u) hw.symm).trans
      (normalCone_smul_coe u (norm_nonneg _) _), inv_smul_smul₀ (norm_ne_zero_iff.mpr w.property)]
  let H := intHomology (m + 1)
  have hcomp : TopPair.singularHomologyMap g Rℤ (m + 1 + 1) ≫ radialδ V m =
      radialδ E m ≫ H.map (TopCat.ofHom u) := by
    refine (TopPair.singularHomologyδ_naturality_assoc Rℤ g (m + 1 + 1) (m + 1) rfl
      (H.map (TopCat.ofHom (radial V)))).symm.trans ?_
    change (((puncturedPair E).singularHomologyδ Rℤ _ _ rfl ≫ H.map (TopPair.Hom.snd g)) ≫
      H.map (TopCat.ofHom (radial V))) = _
    erw [Category.assoc, ← Functor.map_comp, hsnd, Functor.map_comp, ← Category.assoc]
  unfold sphereClass
  erw [← ConcreteCategory.comp_apply, ← hcomp, ConcreteCategory.comp_apply, hA, map_zsmul]

/-- The vertex index of a cone equals the degree of its map of boundary spheres. -/
theorem localIndex_normalCone :
    oE.localIndex oV (normalCone u) 0 =
      (sphereBoundaryOrientation oE).degree (sphereBoundaryOrientation oV)
        finrank_euclideanSpace_fin u := by
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  have h := (sphereBoundaryOrientation oE).mapFundamentalClass_eq_degree_smul
    (sphereBoundaryOrientation oV) finrank_euclideanSpace_fin finrank_euclideanSpace_fin u
  rw [HomologicalOrientation.mapFundamentalClass_def, fundamentalClass_sphereBoundaryOrientation,
    fundamentalClass_sphereBoundaryOrientation] at h
  apply oV.zsmul_left_injective hV.out 0
  apply (ConcreteCategory.bijective_of_isIso (radialδ V m)).1
  dsimp only
  erw [map_zsmul, map_zsmul]
  exact (map_sphereClass_normalCone oE oV u).symm.trans h

end TopComb.EquivHopf
