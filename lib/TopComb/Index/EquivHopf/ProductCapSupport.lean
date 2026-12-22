module

public import TopComb.Index.EquivHopf.ProductCap

/-!
# Support restriction and projection for the product cap

The homotopy contracting the first coordinate is relative to the pair
`(F × N, F × (N ∖ A))`. The zero section therefore realizes the inverse
to projection on homology. Restriction to smaller supports on the base
commutes with both the cap operation and projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Projection

variable (F : Type) {N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  (A : Set N)

/-- The pair obtained by pulling back the base pair along the projection. -/
abbrev productBasePair :=
  ofSubset ((snd (TopCat.of F) (TopCat.of N)) ⁻¹' Aᶜ)

/-- Projection onto the base as a map of pairs. -/
abbrev productBaseProjection : productBasePair F A ⟶ ofSubset (Aᶜ : Set (TopCat.of N)) :=
  ofSubsetMap (snd (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ Aᶜ)

/-- The zero section as a map of pairs. -/
abbrev productZeroSection : ofSubset (Aᶜ : Set (TopCat.of N)) ⟶ productBasePair F A :=
  ofSubsetMap (TopCat.ofHom ⟨Prod.mk (0 : F), by fun_prop⟩) fun _ hx => hx

/-- The second coordinate is fixed throughout the contraction. -/
def productBaseProjectionHomotopy :
    TopPair.Homotopy (productBaseProjection F A ≫ productZeroSection F A)
      (𝟙 (productBasePair F A)) := by
  let X := TopCat.of (F × N)
  let V := (snd (TopCat.of F) (TopCat.of N)) ⁻¹' Aᶜ
  let r : X ⟶ X := TopCat.ofHom ⟨fun x => (0, x.2), by fun_prop⟩
  let H : r.hom.Homotopy (TopCat.Hom.hom (𝟙 X)) :=
    { toFun := fun t => ((t.1 : ℝ) • t.2.1, t.2.2)
      continuous_toFun := by
        change Continuous (fun t : unitInterval × (F × N) => ((t.1 : ℝ) • t.2.1, t.2.2))
        fun_prop
      map_zero_left := fun _ => Prod.ext (zero_smul _ _) rfl
      map_one_left := fun _ => Prod.ext (one_smul _ _) rfl }
  have hr : MapsTo r V V := fun _ hx => hx
  have he : productBaseProjection F A ≫ productZeroSection F A = ofSubsetMap r hr :=
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  rw [he, ← ofSubsetMap_id (B := V) fun _ hx => hx]
  exact ofSubsetHomotopy H (B := V) (B' := V) fun _ _ hx => hx

/-- Projection and the zero section identify the relative homology groups
in every degree, without any closedness condition on the support. -/
def productBaseProjectionIso (q : ℕ) :
    (productBasePair F A).singularHomology intCoeff q ≅ localHomology intCoeff A q where
  hom := TopPair.singularHomologyMap (productBaseProjection F A) intCoeff q
  inv := TopPair.singularHomologyMap (productZeroSection F A) intCoeff q
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp,
      (productBaseProjectionHomotopy F A).congr_singularHomologyMap, singularHomologyMap_id]
  inv_hom_id := by
    have he : productZeroSection F A ≫ productBaseProjection F A =
        𝟙 (ofSubset (Aᶜ : Set (TopCat.of N))) := by
      rw [← ofSubsetMap_id (B := (Aᶜ : Set (TopCat.of N))) fun _ hx => hx]
      exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
    rw [← TopPair.singularHomologyMap_comp, he, singularHomologyMap_id]

end Projection

section Cap

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  {p q n : ℕ} {A : Set N}

omit [NormedSpace ℝ F] in
/-- Outside the support on the zero section one of the two coordinates
lies outside its respective support. -/
theorem productCap_compl_subset (F : Type) [NormedAddCommGroup F] (A : Set N) :
    (Prod.mk (0 : F) '' A : Set (TopCat.of (F × N)))ᶜ ⊆
      (fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ ∪ (snd (TopCat.of F) (TopCat.of N)) ⁻¹' Aᶜ := by
  intro v hv
  by_cases h : v.1 = 0
  · exact Or.inr fun h' => hv ⟨v.2, h', Prod.ext h.symm rfl⟩
  exact Or.inl h

/-- Cap a class supported along the zero section by a normal class. The
result is relative to the complement of the support on the base. -/
def productCap (hA : IsClosed A) (h : p + q = n) (a : PointClass (0 : F) p) :
    localHomology intCoeff (Prod.mk (0 : F) '' A) n ⟶
      (productBasePair F A).singularHomology intCoeff q :=
  TopPair.singularHomologyMap
      (ofSubsetMap (𝟙 (TopCat.of (F × N))) (productCap_compl_subset F A)) intCoeff n ≫
    triadCap ℤ intMul.inv intMul.hom (productCapExcisive hA) p q n h
      (TopPair.singularCohomologyMap
        (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) p a)

end Cap

section Restriction

variable {p q n : ℕ} {X : TopCat.{0}} {U V V' : Set X}

/-- Enlarging the second member of the triad commutes with cap product. -/
theorem triadCap_restrict (he : IsExcisiveTriad intCoeff U V)
    (he' : IsExcisiveTriad intCoeff U V') (hv : V ⊆ V') (h : p + q = n)
    (a : (ofSubset U).singularCohomology intCoeff ℤ intCoeff p) :
    triadCap ℤ intMul.inv intMul.hom he p q n h a ≫
        TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) hv) intCoeff q =
      TopPair.singularHomologyMap
        (ofSubsetMap (𝟙 X) (union_subset_union (Subset.refl U) hv)) intCoeff n ≫
        triadCap ℤ intMul.inv intMul.hom he' p q n h a := by
  have hu : MapsTo (𝟙 X) U U := fun _ hx => hx
  have ht := triadCap_naturality ℤ intMul.inv intMul.hom he he' (𝟙 X)
    hu (fun _ hv' => hv hv') p q n h a
  rw [ofSubsetMap_id hu, TopPair.singularCohomologyMap_id] at ht
  exact ht

/-- A commuting square of maps of pairs induces a commuting square on
relative singular homology. -/
private theorem homology_square {P Q R S : TopPair.{0}}
    {i : P ⟶ Q} {j : P ⟶ R} {k : Q ⟶ S} {l : R ⟶ S}
    (he : i ≫ k = j ≫ l) (r : ℕ) :
    TopPair.singularHomologyMap i intCoeff r ≫ TopPair.singularHomologyMap k intCoeff r =
      TopPair.singularHomologyMap j intCoeff r ≫ TopPair.singularHomologyMap l intCoeff r := by
  rw [← TopPair.singularHomologyMap_comp, he, TopPair.singularHomologyMap_comp]

/-- Paste the squares for the change of pair, the cap and the projection. -/
private theorem projected_cap_diagram {P Q R S P' Q' R' S' : ModuleCat.{0} ℤ}
    {i : P ⟶ Q} {c : Q ⟶ R} {j : R ⟶ S}
    {i' : P' ⟶ Q'} {c' : Q' ⟶ R'} {j' : R' ⟶ S'}
    {u : P ⟶ P'} {v : Q ⟶ Q'} {w : R ⟶ R'} {y : S ⟶ S'}
    (hi : i ≫ v = u ≫ i') (hc : c ≫ w = v ≫ c') (hj : j ≫ y = w ≫ j') (z : P) :
    y (j ((i ≫ c) z)) = j' (c' (i' (u z))) := by
  have h : (i ≫ c) ≫ j ≫ y = u ≫ i' ≫ c' ≫ j' := by
    rw [hj, Category.assoc, ← Category.assoc c, hc, Category.assoc v, ← Category.assoc i,
      hi, Category.assoc]
  exact ConcreteCategory.congr_hom h z

variable {N : Type} [TopologicalSpace N] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set N}

omit [NormedSpace ℝ F] in
/-- Projecting the supported cap and restricting it at a point gives the
projected point cap of the original class restricted to the corresponding
point of the zero section. -/
theorem productCap_restrict [T1Space N] (hA : IsClosed A) {x : N} (hx : x ∈ A)
    (h : p + q = n) (a : PointClass (0 : F) p)
    (z : (localHomology intCoeff (Prod.mk (0 : F) '' A) n : ModuleCat ℤ)) :
    localHomologyRestriction intCoeff (singleton_subset_iff.mpr hx) q
        (TopPair.singularHomologyMap (productBaseProjection F A) intCoeff q (productCap hA h a z)) =
      pointCapProj h x a (localHomologyRestriction intCoeff
        (singleton_subset_iff.mpr (mem_image_of_mem (Prod.mk (0 : F)) hx)) n z) := by
  let P := TopCat.of (F × N)
  let U := (fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ
  let V (S : Set N) := (snd (TopCat.of F) (TopCat.of N)) ⁻¹' Sᶜ
  have hv : V A ⊆ V {x} := preimage_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
  have hu : U ∪ V A ⊆ U ∪ V {x} := union_subset_union (Subset.refl U) hv
  have hr := compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
  have ht := compl_subset_compl.mpr
    (singleton_subset_iff.mpr (mem_image_of_mem (Prod.mk (0 : F)) hx))
  have hi : ofSubsetMap (𝟙 P) (productCap_compl_subset F A) ≫ ofSubsetMap (𝟙 P) hu =
      ofSubsetMap (𝟙 P) ht ≫ ofSubsetMap (𝟙 P) (point_compl_subset (0 : F) x) :=
    ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl
  have hj : productBaseProjection F A ≫ ofSubsetMap (𝟙 (TopCat.of N)) hr =
      ofSubsetMap (𝟙 P) hv ≫ productBaseProjection F {x} :=
    ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl
  have hc := triadCap_restrict (productCapExcisive hA)
    (productCapExcisive (isClosed_singleton (x := x))) hv h
    (TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) p a)
  rw [localHomologyRestriction_def, localHomologyRestriction_def]
  exact projected_cap_diagram (homology_square hi n) hc (homology_square hj q) z

end Restriction

end TopComb.EquivHopf
