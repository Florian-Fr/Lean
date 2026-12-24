module

public import TopComb.Cohomology.AlexanderDuality.CompactPairs

@[expose] public section

/-!
# Compactly supported cohomology of an open subset as relative Čech cohomology

Let `Z` be a compact Hausdorff space, `C ⊆ Z` a closed set and `j : Y → Z` an open embedding with
image `Z ∖ C`, where `Y` is a second countable topological manifold. For every abelian group `F`,

`Ȟ^q(Z, C; F) ≅ H^q_c(Y; F)`

(`AlexanderDuality.toCompactSupport`, `AlexanderDuality.bijective_toCompactSupport`), where `H_c`
is singular cohomology with compact supports. On the restriction of a class of a neighbourhood `N`
of `C` the isomorphism is the class with compact support of the singular class of its pullback to
`Y` (`AlexanderDuality.restrictMap_comp_toCompactSupport`). For an open embedding `i : U → Y` the
restriction `Ȟ^q(Z, Z ∖ U; F) → Ȟ^q(Z, C; F)` corresponds to the extension
`i_! : H^q_c(U; F) → H^q_c(Y; F)` (`AlexanderDuality.toCompactSupport_naturality`).

The proof is tautness of the pair `(Z, C)`, excision, and the comparison of Čech and singular
cohomology along the complements of compact sets.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology

namespace TopComb.AlexanderDuality

open Cech

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

section Coefficients

variable (F : ModuleCat.{0} ℤ) (q : ℕ)

/-- The isomorphism `C(X, A; ℤ₀) ≅ C(X, A; ℤ)` of relative singular chains of the isomorphism
`ℤ₀ ≅ ℤ` of chain coefficients. -/
def pairChainIso (P : TopPair.{0}) :
    P.singularChainComplex ℤ₀ ≅ P.singularChainComplex (ModuleCat.of ℤ ℤ) :=
  ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopPair.toSSetPair.obj P)

section Elements

variable {R : Type} [Ring R] {A B B' C C' : ModuleCat.{0} R}

/-- A commutative square of modules, on elements. -/
theorem apply_apply_of_comp_eq {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (h : f ≫ g = f' ≫ g') (x : A) : g (f x) = g' (f' x) :=
  ConcreteCategory.congr_hom h x

/-- A composite of two maps of modules, on elements. -/
theorem apply_eq_of_eq_comp {f : A ⟶ B} {g : B ⟶ C} {c : A ⟶ C} (h : f ≫ g = c) (x : A) :
    g (f x) = c x :=
  ConcreteCategory.congr_hom h x

/-- A map of modules followed by an isomorphism vanishes where the map vanishes. -/
theorem comp_iso_apply_eq_zero_iff (f : A ⟶ B) (e : B ≅ C) (x : A) :
    (f ≫ e.hom) x = 0 ↔ f.hom x = 0 :=
  map_eq_zero_iff e.hom.hom e.toLinearEquiv.injective

/-- An element `x` with `f(x) = b(e'⁻¹ y)` for a map `b` that corresponds to `b'` under
isomorphisms `e'` and `e` has `e(f(x)) = b'(y)`. -/
theorem comp_iso_apply_eq_of_apply_eq (f : A ⟶ B) (e : B ≅ C) (e' : B' ≅ C') (b : B' ⟶ B)
    (b' : C' ⟶ C) (hb : b ≫ e.hom = e'.hom ≫ b') {c : A ⟶ C} (hc : c = f ≫ e.hom) (x : A) (y : C')
    (h : f.hom x = b.hom (e'.inv y)) : c x = b' y := by
  subst hc
  have h₁ := apply_apply_of_comp_eq hb (e'.inv y)
  rw [Iso.inv_hom_id_apply] at h₁
  exact (congrArg e.hom h).trans h₁

end Elements

/-- There is one `ℤ`-linear structure on the category of abelian groups. -/
theorem linearInt_eq (I J : Linear ℤ (ModuleCat.{0} ℤ)) : I = J := by
  cases I with
  | mk m hc hd =>
    cases J with
    | mk m' hc' hd' =>
      have he : m = m' := funext fun X => funext fun Y => Subsingleton.elim _ _
      subst m'
      rfl

/-- The singular cohomology of a pair, for a given linear structure on the category of modules. -/
abbrev linearCohomology {R : Type} [CommRing R] (F : ModuleCat.{0} R) (q : ℕ)
    (I : Linear R (ModuleCat.{0} R)) (P : TopPair.{0}) : ModuleCat.{0} R :=
  letI := I
  P.singularCohomology (ModuleCat.of R R) R F q

/-- The map of a map of pairs, for a given linear structure on the category of modules. -/
abbrev linearCohomologyMap {R : Type} [CommRing R] (F : ModuleCat.{0} R) (q : ℕ)
    (I : Linear R (ModuleCat.{0} R)) {P Q : TopPair.{0}} (f : P ⟶ Q) :
    linearCohomology F q I Q ⟶ linearCohomology F q I P :=
  letI := I
  TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := F) f q

/-- The singular cohomology of a pair for two equal linear structures of the category of
modules. -/
def linearStructureIso {R : Type} [CommRing R] (F : ModuleCat.{0} R) (q : ℕ)
    {I J : Linear R (ModuleCat.{0} R)} (h : I = J) (P : TopPair.{0}) :
    linearCohomology F q I P ≅ linearCohomology F q J P :=
  eqToIso (congrArg (linearCohomology F q · P) h)

theorem linearStructureIso_naturality {R : Type} [CommRing R] (F : ModuleCat.{0} R) (q : ℕ)
    {I J : Linear R (ModuleCat.{0} R)} (h : I = J) {P Q : TopPair.{0}} (f : P ⟶ Q) :
    linearCohomologyMap F q I f ≫ (linearStructureIso F q h P).hom =
      (linearStructureIso F q h Q).hom ≫ linearCohomologyMap F q J f := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map of relative singular cohomology of an inclusion `A ⊆ B` is the map of the identity. -/
theorem cohomologyMap_singularPairMap {R : Type} [CommRing R] (F : ModuleCat.{0} R) (q : ℕ)
    {Y : TopCat.{0}} {A B : Set Y} (h : A ⊆ B) (h' : MapsTo (𝟙 Y) A B) :
    Smith.cohomologyMap (singularPairMap R h) F q =
      linearCohomologyMap F q ModuleCat.instLinear (TopPair.ofSubsetMap (𝟙 Y) h') := by
  have e : TauCeti.TopTriple.totalToOuter.app (TauCeti.TopTriple.ofSubset h) =
      TopPair.ofSubsetMap (𝟙 Y) h' := TauCeti.TopTriple.totalToOuter_app_ofSubset h
  exact congrArg (fun f => linearCohomologyMap F q ModuleCat.instLinear f) e

/-- The change of the chain coefficients from `ℤ` to `ℤ₀` in the singular cohomology of a pair. -/
def chainCoefficientIso (P : TopPair.{0}) :
    linearCohomology F q Linear.preadditiveIntLinear P ≅ P.singularCohomology ℤ₀ ℤ F q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ F).mapIso (pairChainIso P).op)

/-- The change of chain coefficients is natural in the pair. -/
theorem chainCoefficientIso_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) :
    linearCohomologyMap F q Linear.preadditiveIntLinear f ≫
        (chainCoefficientIso F q P).hom =
      (chainCoefficientIso F q Q).hom ≫
        TopPair.singularCohomologyMap (R := ℤ₀) (k := ℤ) (M := F) f q := by
  have h := congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor ℤ F).map φ.op)
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom).naturality
        (TopPair.toSSetPair.map f))
  simp only [op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · q) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of the chain coefficients from `ℤ` to `ℤ₀` in the singular cohomology of a pair,
from the conventions of the comparison map with Čech cohomology to those of the duality map. -/
def pairCoefficientIso (P : TopPair.{0}) :
    linearCohomology F q ModuleCat.instLinear P ≅
      P.singularCohomology ℤ₀ ℤ F q :=
  linearStructureIso F q (linearInt_eq _ _) P ≪≫ chainCoefficientIso F q P

/-- The change of chain coefficients is natural in the pair. -/
@[reassoc]
theorem pairCoefficientIso_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) :
    linearCohomologyMap F q ModuleCat.instLinear f ≫
        (pairCoefficientIso F q P).hom =
      (pairCoefficientIso F q Q).hom ≫
        TopPair.singularCohomologyMap (R := ℤ₀) (k := ℤ) (M := F) f q := by
  rw [pairCoefficientIso, pairCoefficientIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    ← chainCoefficientIso_naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (linearStructureIso_naturality F q _ f)

/-- **The singular class of a relative Čech class**, with the chain coefficients `ℤ₀` of the
duality map. -/
def cechPair (Y : TopCat.{0}) (S : Set Y) :
    cohomology PUnit.{1} Y S F q ⟶ (TopPair.ofSubset S).singularCohomology ℤ₀ ℤ F q :=
  cechToSingularRel Y ℤ F q S ≫ (pairCoefficientIso F q (TopPair.ofSubset S)).hom

theorem cechPair_def {Y : TopCat.{0}} (S : Set Y) :
    cechPair F q Y S =
      cechToSingularRel Y ℤ F q S ≫ (pairCoefficientIso F q (TopPair.ofSubset S)).hom :=
  rfl

/-- The singular class of a relative Čech class is natural for maps of pairs. -/
@[reassoc]
theorem cohomologyMap_comp_cechPair {X Y : TopCat.{0}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (hAB : A ⊆ f ⁻¹' B) :
    cohomologyMap (G := PUnit.{1}) .rel F q f.hom.continuous (fun _ _ => rfl) hAB ≫
        cechPair F q X A =
      cechPair F q Y B ≫ TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hAB) q := by
  rw [cechPair, cechPair, ← Category.assoc, cohomologyMap_comp_cechToSingularRel f hAB,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (pairCoefficientIso_naturality F q (TopPair.ofSubsetMap f hAB))

/-- The singular class of a relative Čech class is natural for restrictions. -/
@[reassoc]
theorem restrictMap_comp_cechPair {Y : TopCat.{0}} {S T : Set Y} (h : S ⊆ T)
    (h' : MapsTo (𝟙 Y) S T) :
    restrictMap F q h ≫ cechPair F q Y S =
      cechPair F q Y T ≫ TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h') q := by
  rw [restrictMap_eq_cohomologyMap_id']
  exact cohomologyMap_comp_cechPair F q (𝟙 Y) h

theorem cechPair_apply_eq_zero_iff {Y : TopCat.{0}} {S : Set Y}
    (x : cohomology PUnit.{1} Y S F q) :
    cechPair F q Y S x = 0 ↔ (cechToSingularRel Y ℤ F q S).hom x = 0 := by
  rw [cechPair]
  exact comp_iso_apply_eq_zero_iff _ _ x

/-- Restrictions compose, on elements. -/
theorem restrictMap_restrictMap {Z : Type} [TopologicalSpace Z] {S T U : Set Z} (h₁ : S ⊆ T)
    (h₂ : T ⊆ U) (h₃ : S ⊆ U) (x : cohomology PUnit.{1} Z U F q) :
    restrictMap F q h₁ (restrictMap F q h₂ x) = restrictMap F q h₃ x :=
  apply_eq_of_eq_comp (restrictMap_comp F q h₁ h₂ h₃) x

/-- Restrictions of singular classes compose, on elements. -/
theorem singularCohomologyMap_singularCohomologyMap {Y : TopCat.{0}} {S T U : Set Y}
    (h₁ : MapsTo (𝟙 Y) S T) (h₂ : MapsTo (𝟙 Y) T U) (h₃ : MapsTo (𝟙 Y) S U)
    (y : (TopPair.ofSubset U).singularCohomology ℤ₀ ℤ F q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h₁) q
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h₂) q y) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h₃) q y := by
  refine apply_eq_of_eq_comp ?_ y
  rw [← TopPair.singularCohomologyMap_comp,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₂ h₃ (Category.id_comp _)]

/-- The class with compact support of a singular class does not change under restrictions. -/
theorem compactSupportCohomologyι_singularCohomologyMap {Y : TopCat.{0}} {K L : Compacts Y}
    (h : K ≤ L) (y : (TopPair.ofSubset (K : Set Y)ᶜ).singularCohomology ℤ₀ ℤ F q) :
    TopCat.compactSupportCohomologyι q L (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 Y) (TopCat.mapsTo_id_compl_compacts h)) q y) =
      TopCat.compactSupportCohomologyι q K y :=
  apply_eq_of_eq_comp (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι q h) y

/-- The singular class of a restriction, on elements. -/
theorem cechPair_restrictMap {Y : TopCat.{0}} {S T : Set Y} (h : S ⊆ T)
    (h' : MapsTo (𝟙 Y) S T) (x : cohomology PUnit.{1} Y T F q) :
    cechPair F q Y S (restrictMap F q h x) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h') q (cechPair F q Y T x) :=
  apply_apply_of_comp_eq (restrictMap_comp_cechPair F q h h') x

section Limit

variable {Y : TopCat.{0}} [T2Space Y] [SecondCountableTopology Y] {n : ℕ}
  (hY : IsLocallyEuclidean n Y)

include hY

/-- A class of `Ȟ^q(Y, Y ∖ K; F)` whose singular class vanishes restricts to zero in
`Ȟ^q(Y, Y ∖ L; F)` for a compact set `L ⊇ K`. -/
theorem exists_restrictMap_eq_zero_of_cechPair (K : Compacts Y)
    (x : cohomology PUnit.{1} Y ((K : Set Y)ᶜ) F q) (hx : cechPair F q Y (K : Set Y)ᶜ x = 0) :
    ∃ (L : Compacts Y) (h : K ≤ L),
      restrictMap F q (compl_subset_compl.2 h : ((L : Set Y)ᶜ) ⊆ (K : Set Y)ᶜ) x = 0 :=
  exists_restrictMap_eq_zero hY F q K x ((cechPair_apply_eq_zero_iff F q x).1 hx)

/-- Every class of `H^q(Y, Y ∖ K; F)` restricts, for a compact set `L ⊇ K`, to the singular class
of a class of `Ȟ^q(Y, Y ∖ L; F)`. -/
theorem exists_cechPair_eq (K : Compacts Y)
    (y : (TopPair.ofSubset ((K : Set Y)ᶜ)).singularCohomology ℤ₀ ℤ F q) :
    ∃ (L : Compacts Y) (h : K ≤ L) (x : cohomology PUnit.{1} Y ((L : Set Y)ᶜ) F q),
      cechPair F q Y (L : Set Y)ᶜ x = TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 Y) (TopCat.mapsTo_id_compl_compacts h)) q y := by
  obtain ⟨L, hKL, x', hx'⟩ := exists_cechToSingularRel_eq hY F q K
    ((pairCoefficientIso F q (TopPair.ofSubset (K : Set Y)ᶜ)).inv y)
  rw [cohomologyMap_singularPairMap F q _ (TopCat.mapsTo_id_compl_compacts hKL)] at hx'
  refine ⟨L, hKL, x', ?_⟩
  exact comp_iso_apply_eq_of_apply_eq _ _ _ _ _ (pairCoefficientIso_naturality F q
    (TopPair.ofSubsetMap (𝟙 Y) (TopCat.mapsTo_id_compl_compacts hKL))) (cechPair_def F q _) x' y hx'

end Limit

end Coefficients

section Legs

variable {Y Z : TopCat.{0}} (F : ModuleCat.{0} ℤ) (q : ℕ) (j : Y ⟶ Z)

/-- The map `j^* : Ȟ^q(Z, N; F) → Ȟ^q(Y, j⁻¹(N); F)`. -/
def pullbackPair (N : Set Z) :
    cohomology PUnit.{1} Z N F q ⟶ cohomology PUnit.{1} Y (j ⁻¹' N) F q :=
  cohomologyMap (G := PUnit.{1}) .rel F q j.hom.continuous (fun _ _ => rfl)
    (subset_rfl : j ⁻¹' N ⊆ j ⁻¹' N)

/-- The maps `j^*` commute with the restrictions. -/
theorem restrictMap_comp_pullbackPair {N N' : Set Z} (hN : N' ⊆ N) :
    restrictMap F q hN ≫ pullbackPair F q j N' =
      pullbackPair F q j N ≫ restrictMap F q (preimage_mono hN : j ⁻¹' N' ⊆ j ⁻¹' N) :=
  (cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := F)
    (n := q) (f := j) j.hom.continuous (fun _ _ => rfl) (hBA := (preimage_mono hN :
      j ⁻¹' N' ⊆ j ⁻¹' N)) (hBA' := hN) subset_rfl subset_rfl).symm

/-- The maps `j^*` commute with the restrictions, on elements. -/
theorem pullbackPair_restrictMap {N N' : Set Z} (hN : N' ⊆ N)
    (z : cohomology PUnit.{1} Z N F q) :
    pullbackPair F q j N' (restrictMap F q hN z) =
      restrictMap F q (preimage_mono hN : j ⁻¹' N' ⊆ j ⁻¹' N) (pullbackPair F q j N z) :=
  apply_apply_of_comp_eq (restrictMap_comp_pullbackPair F q j hN) z

/-- For a set `N ⊆ Z` and a compact set `K ⊆ Y` with `Y ∖ K ⊆ j⁻¹(N)`: the map
`Ȟ^q(Z, N; F) → H^q(Y, Y ∖ K; F) → H^q_c(Y; F)`. -/
def compactLeg (N : Set Z) (K : Compacts Y) (h : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) :
    cohomology PUnit.{1} Z N F q ⟶ Y.compactSupportCohomology ℤ₀ ℤ F q :=
  pullbackPair F q j N ≫
    cechPair F q Y (j ⁻¹' N) ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h) q ≫
        TopCat.compactSupportCohomologyι q K

/-- The map `Ȟ^q(Z, N; F) → H^q(Y, Y ∖ K; F) → H^q_c(Y; F)`, on elements. -/
theorem compactLeg_apply (N : Set Z) (K : Compacts Y) (h : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N))
    (z : cohomology PUnit.{1} Z N F q) :
    compactLeg F q j N K h z = TopCat.compactSupportCohomologyι q K
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h) q
        (cechPair F q Y (j ⁻¹' N) (pullbackPair F q j N z))) :=
  ((apply_eq_of_eq_comp rfl _).trans ((apply_eq_of_eq_comp rfl _).trans
    (apply_eq_of_eq_comp rfl z))).symm

/-- A class of `Ȟ^q(Z, N; F)` whose image in `Ȟ^q(Y, j⁻¹(N); F)` is the restriction of a class of
`Ȟ^q(Y, S; F)`, on elements. -/
theorem compactLeg_apply_of_eq (N : Set Z) (K : Compacts Y)
    (h : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) (z : cohomology PUnit.{1} Z N F q) {S : Set Y}
    (hS : j ⁻¹' N ⊆ S) (hS' : MapsTo (𝟙 Y) (K : Set Y)ᶜ S) (x : cohomology PUnit.{1} Y S F q)
    (hz : pullbackPair F q j N z = restrictMap F q hS x) :
    compactLeg F q j N K h z = TopCat.compactSupportCohomologyι q K
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) hS') q (cechPair F q Y S x)) := by
  have e₁ := (congrArg (cechPair F q Y (j ⁻¹' N)) hz).trans (cechPair_restrictMap F q hS hS x)
  have e₂ := singularCohomologyMap_singularCohomologyMap F q h (fun _ hx => hS hx) hS'
    (cechPair F q Y S x)
  exact (compactLeg_apply F q j N K h z).trans
    (congrArg (TopCat.compactSupportCohomologyι q K) ((congrArg _ e₁).trans e₂))

/-- The map `Ȟ^q(Z, N; F) → H^q_c(Y; F)` does not change when the compact set grows. -/
theorem compactLeg_eq_of_le {N : Set Z} {K L : Compacts Y} (hKL : K ≤ L)
    (hK : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) (hL : MapsTo (𝟙 Y) (L : Set Y)ᶜ (j ⁻¹' N)) :
    compactLeg F q j N K hK = compactLeg F q j N L hL := by
  rw [compactLeg, compactLeg, ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι q hKL,
    ← TopPair.singularCohomologyMap_comp_assoc,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hL (Category.id_comp _)]

/-- The maps `Ȟ^q(Z, N; F) → H^q_c(Y; F)` commute with the restrictions. -/
theorem restrictMap_comp_compactLeg {N N' : Set Z} (hN : N' ⊆ N) (K : Compacts Y)
    (h : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) (h' : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N')) :
    restrictMap F q hN ≫ compactLeg F q j N' K h' = compactLeg F q j N K h := by
  have e' := restrictMap_comp_cechPair_assoc F q (preimage_mono hN : j ⁻¹' N' ⊆ j ⁻¹' N)
    (fun _ hx => hN hx) (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) h') q ≫
        TopCat.compactSupportCohomologyι q K)
  rw [compactLeg, compactLeg, ← Category.assoc, restrictMap_comp_pullbackPair, Category.assoc, e',
    ← TopPair.singularCohomologyMap_comp_assoc]
  exact congrArg (fun f => _ ≫ _ ≫ TopPair.singularCohomologyMap f q ≫ _)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ h (Category.id_comp _))

/-- The map `Ȟ^q(Z, N; F) → H^q_c(Y; F)` does not depend on the compact set. -/
theorem compactLeg_congr {N : Set Z} (K L : Compacts Y)
    (hK : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) (hL : MapsTo (𝟙 Y) (L : Set Y)ᶜ (j ⁻¹' N)) :
    compactLeg F q j N K hK = compactLeg F q j N L hL := by
  have h : MapsTo (𝟙 Y) ((K ⊔ L : Compacts Y) : Set Y)ᶜ (j ⁻¹' N) := fun x hx =>
    hK fun hx' => hx (Or.inl hx')
  exact (compactLeg_eq_of_le F q j le_sup_left hK h).trans
    (compactLeg_eq_of_le F q j le_sup_right hL h).symm

end Legs

section Comparison

variable {Y Z : TopCat.{0}} [CompactSpace Z] [T2Space Z] (F : ModuleCat.{0} ℤ) (q : ℕ) {j : Y ⟶ Z}
  (hj : IsOpenEmbedding j) {C : Set Z} (hC : (range j)ᶜ = C)

include hj hC in
omit [T2Space Z] in
theorem isCompact_preimage_closure_compl {N : Set Z} (hN : N ∈ 𝓝ˢ C) :
    IsCompact (j ⁻¹' closure Nᶜ) := by
  refine hj.isInducing.isCompact_preimage' isClosed_closure.isCompact fun z hz => ?_
  by_contra h
  rw [closure_compl] at hz
  exact hz (subset_interior_iff_mem_nhdsSet.2 hN (hC ▸ h))

/-- The compact set `j⁻¹(cl(Z ∖ N))` of `Y` for a neighbourhood `N` of `Z ∖ j(Y)`. -/
def complNbhd {N : Set Z} (hN : N ∈ 𝓝ˢ C) : Compacts Y :=
  ⟨j ⁻¹' closure Nᶜ, isCompact_preimage_closure_compl hj hC hN⟩

omit [T2Space Z] in
theorem mapsTo_complNbhd {N : Set Z} (hN : N ∈ 𝓝ˢ C) :
    MapsTo (𝟙 Y) (complNbhd hj hC hN : Set Y)ᶜ (j ⁻¹' N) := fun _ hx =>
  by_contra fun h => hx (subset_closure h)

/-- **Relative Čech cohomology and cohomology with compact supports**: for a compact Hausdorff
space `Z` and an open embedding `j : Y → Z` with `Z ∖ j(Y) = C`, the map
`Ȟ^q(Z, C; F) → H^q_c(Y; F)`. -/
def toCompactSupport :
    cohomology PUnit.{1} Z C F q ⟶ Y.compactSupportCohomology ℤ₀ ℤ F q :=
  (tautIsoAbs F q C).inv ≫ colimit.desc (tautDiagram F q (tautSystem_id C))
    { pt := Y.compactSupportCohomology ℤ₀ ℤ F q
      ι :=
        { app N := compactLeg F q j (OrderDual.ofDual N).1
            (complNbhd hj hC (OrderDual.ofDual N).2.2)
            (mapsTo_complNbhd hj hC _)
          naturality N N' f := by
            have h : MapsTo (𝟙 Y) (complNbhd hj hC (OrderDual.ofDual N').2.2 : Set Y)ᶜ
                (j ⁻¹' (OrderDual.ofDual N).1) := fun x hx =>
              leOfHom f (mapsTo_complNbhd hj hC (OrderDual.ofDual N').2.2 hx)
            exact ((restrictMap_comp_compactLeg F q j (leOfHom f) _ h _).trans
              (compactLeg_congr F q j _ _ _ _)).trans (Category.comp_id _).symm } }

private theorem restrictMap_comp_toCompactSupport_closed {N : Set Z} (hN : IsClosed N)
    (hNC : N ∈ 𝓝ˢ C) (h : C ⊆ N) :
    restrictMap F q h ≫ toCompactSupport F q hj hC =
      compactLeg F q j N (complNbhd hj hC hNC) (mapsTo_complNbhd hj hC _) := by
  let N' : ClosedNbhd C := OrderDual.toDual ⟨N, hN, hNC⟩
  have e := (tautSystem_id C).ι_colimitIso_hom F q N'
  rw [toCompactSupport, ← Category.assoc]
  refine (congrArg (· ≫ _) ((Iso.comp_inv_eq (tautIsoAbs F q C)).2 e.symm)).trans ?_
  exact colimit.ι_desc _ N'

/-- **Characterization of the comparison map**: for a set `N ⊇ C` and a compact set `K ⊆ Y` with
`Y ∖ K ⊆ j⁻¹(N)`, the map `Ȟ^q(Z, C; F) → H^q_c(Y; F)` on restrictions of classes of
`Ȟ^q(Z, N; F)` is the map `Ȟ^q(Z, N; F) → H^q(Y, Y ∖ K; F) → H^q_c(Y; F)`. -/
@[reassoc]
theorem restrictMap_comp_toCompactSupport {N : Set Z} (h : C ⊆ N) (K : Compacts Y)
    (hK : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) :
    restrictMap F q h ≫ toCompactSupport F q hj hC = compactLeg F q j N K hK := by
  have hCc : IsClosed C := hC ▸ hj.isOpen_range.isClosed_compl
  have hKo : IsOpen (j '' (K : Set Y))ᶜ :=
    (K.isCompact.image j.hom.continuous).isClosed.isOpen_compl
  have hCK : C ⊆ (j '' (K : Set Y))ᶜ := by
    rintro _ hz ⟨y, -, rfl⟩
    exact (hC ▸ hz : j y ∈ (range j)ᶜ) ⟨y, rfl⟩
  have hKN : (j '' (K : Set Y))ᶜ ⊆ N := fun z hz => by
    by_cases hzr : z ∈ range j
    · obtain ⟨y, rfl⟩ := hzr
      exact hK fun hy => hz ⟨y, hy, rfl⟩
    · exact h (hC ▸ hzr)
  obtain ⟨V, hV, hCV, hVK⟩ := normal_exists_closure_subset hCc hKo hCK
  have hVC : closure V ∈ 𝓝ˢ C :=
    Filter.mem_of_superset (hV.mem_nhdsSet.2 hCV) subset_closure
  have hL := mapsTo_complNbhd hj hC hVC
  have hL' : MapsTo (𝟙 Y) (complNbhd hj hC hVC : Set Y)ᶜ (j ⁻¹' N) :=
    fun x hx => (hVK.trans hKN) (hL hx)
  rw [compactLeg_congr F q j K (complNbhd hj hC hVC) hK hL',
    ← restrictMap_comp_compactLeg F q j (hVK.trans hKN) _ hL' hL,
    ← restrictMap_comp_toCompactSupport_closed F q hj hC isClosed_closure hVC
      (hCV.trans subset_closure), ← Category.assoc, restrictMap_comp]

/-- On the classes restricted from a neighbourhood `N` of `C`, on elements. -/
theorem toCompactSupport_restrictMap {N : Set Z} (h : C ⊆ N) (K : Compacts Y)
    (hK : MapsTo (𝟙 Y) (K : Set Y)ᶜ (j ⁻¹' N)) (z : cohomology PUnit.{1} Z N F q) :
    toCompactSupport F q hj hC (restrictMap F q h z) = compactLeg F q j N K hK z :=
  apply_eq_of_eq_comp (restrictMap_comp_toCompactSupport F q hj hC h K hK) z

variable [T2Space Y] [SecondCountableTopology Y] {n : ℕ} (hY : IsLocallyEuclidean n Y)

include hY

include hj in
omit [CompactSpace Z] [T2Space Z] [T2Space Y] [SecondCountableTopology Y] hY in
/-- The complement of the image of the interior of a compact set `L ⊆ Y`. -/
private theorem preimage_compl_image_interior (L : Set Y) :
    j ⁻¹' (j '' interior L)ᶜ = (interior L)ᶜ := by
  rw [preimage_compl, preimage_image_eq _ hj.injective]

include hj in
private theorem isIso_cohomologyMap_compl_image_interior (L : Compacts Y) :
    IsIso (pullbackPair F q j (j '' interior (L : Set Y))ᶜ) := by
  have := metrizableSpace_of_forall_isLocallyEuclideanAt
    (X := Y) fun x => ⟨n, isLocallyEuclidean_iff.1 hY x⟩
  have := paracompactSpace_of_metrizableSpace Y
  refine isIso_cohomologyMap_openEmbedding hj (P := (j '' (L : Set Y))ᶜ)
    (L.isCompact.image j.hom.continuous).isClosed.isOpen_compl
    (compl_subset_compl.2 (image_subset_range _ _)) ?_ F q
  exact closure_minimal (compl_subset_compl.2 (image_mono interior_subset))
    (hj.isOpenMap _ isOpen_interior).isClosed_compl

include hC in
omit [CompactSpace Z] [T2Space Z] [T2Space Y] [SecondCountableTopology Y] hY in
private theorem subset_compl_image (S : Set Y) : C ⊆ (j '' S)ᶜ := by
  rintro _ hz ⟨y, -, rfl⟩
  exact (hC ▸ hz : j y ∈ (range j)ᶜ) ⟨y, rfl⟩

private theorem injective_toCompactSupport : Function.Injective (toCompactSupport F q hj hC) := by
  have := hY.locallyCompactSpace
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨N, ⟨hNc, hN⟩, z, rfl⟩ := (tautSystem_id C).exists_restrictMap_eq F q x
  have hK := mapsTo_complNbhd hj hC hN
  set K := complNbhd hj hC hN with hKdef
  have hz := (toCompactSupport_restrictMap F q hj hC (subset_of_mem_nhdsSet hN) K hK z).symm.trans
    hx
  rw [compactLeg_apply, TopCat.compactSupportCohomologyι_eq_zero_iff] at hz
  obtain ⟨L, hKL, hz⟩ := hz
  have hL : MapsTo (𝟙 Y) (L : Set Y)ᶜ (j ⁻¹' N) := fun x hx => hK fun hx' => hx (hKL hx')
  have hz' : cechPair F q Y (L : Set Y)ᶜ (restrictMap F q hL (pullbackPair F q j N z)) = 0 := by
    rw [cechPair_restrictMap F q hL hL]
    rwa [singularCohomologyMap_singularCohomologyMap F q _ _ hL] at hz
  obtain ⟨L₁, hLL₁, hz₁⟩ := exists_restrictMap_eq_zero_of_cechPair F q hY L _ hz'
  obtain ⟨L₂, hL₂, hL₁₂⟩ := exists_compact_superset L₁.isCompact
  have hN'L : j ⁻¹' (j '' interior L₂)ᶜ ⊆ (L₁ : Set Y)ᶜ := by
    rw [preimage_compl_image_interior hj]
    exact compl_subset_compl.2 hL₁₂
  have hN'N : (j '' interior L₂)ᶜ ⊆ N := fun z hz => by
    by_contra h
    have hzr : z ∈ range j := by
      by_contra hzr
      exact h (subset_of_mem_nhdsSet hN (hC ▸ hzr))
    obtain ⟨y, rfl⟩ := hzr
    exact hz ⟨y, hL₁₂ (hLL₁ (hKL (subset_closure h))), rfl⟩
  have hiso := isIso_cohomologyMap_compl_image_interior F q hj hY ⟨L₂, hL₂⟩
  have hinj := (ConcreteCategory.bijective_of_isIso
    (pullbackPair F q j (j '' interior L₂)ᶜ)).1
  have hzN' : restrictMap F q hN'N z = 0 := by
    apply hinj
    rw [map_zero, pullbackPair_restrictMap,
      ← restrictMap_restrictMap F q hN'L ((compl_subset_compl.2 hLL₁).trans hL),
      ← restrictMap_restrictMap F q (compl_subset_compl.2 hLL₁) hL, hz₁, map_zero]
  exact (restrictMap_restrictMap F q (subset_compl_image hC _) hN'N _ z).symm.trans
    ((congrArg _ hzN').trans (map_zero _))

private theorem surjective_toCompactSupport : Function.Surjective (toCompactSupport F q hj hC) := by
  have := hY.locallyCompactSpace
  intro x
  obtain ⟨K, -, y, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨L, hKL, x', hx'⟩ := exists_cechPair_eq F q hY K y
  obtain ⟨L₂, hL₂, hL₁₂⟩ := exists_compact_superset L.isCompact
  have hN'L : j ⁻¹' (j '' interior L₂)ᶜ ⊆ (L : Set Y)ᶜ := by
    rw [preimage_compl_image_interior hj]
    exact compl_subset_compl.2 hL₁₂
  have hN'Lm : MapsTo (𝟙 Y) (j ⁻¹' (j '' interior L₂)ᶜ) (L : Set Y)ᶜ := hN'L
  have hLN' : MapsTo (𝟙 Y) ((⟨L₂, hL₂⟩ : Compacts Y) : Set Y)ᶜ (j ⁻¹' (j '' interior L₂)ᶜ) := by
    rw [preimage_compl_image_interior hj]
    exact fun x hx hx' => hx (interior_subset hx')
  have hiso := isIso_cohomologyMap_compl_image_interior F q hj hY ⟨L₂, hL₂⟩
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
    (pullbackPair F q j (j '' interior L₂)ᶜ)).2 (restrictMap F q hN'L x')
  have hKL₂ : K ≤ ⟨L₂, hL₂⟩ := fun y hy => interior_subset (hL₁₂ (hKL hy))
  have hLm : MapsTo (𝟙 Y) ((⟨L₂, hL₂⟩ : Compacts Y) : Set Y)ᶜ (L : Set Y)ᶜ :=
    fun _ hx => hN'Lm (hLN' hx)
  refine ⟨restrictMap F q (subset_compl_image hC (interior L₂)) z, ?_⟩
  have e₁ := singularCohomologyMap_singularCohomologyMap F q hLm
    (TopCat.mapsTo_id_compl_compacts hKL) (TopCat.mapsTo_id_compl_compacts hKL₂) y
  have e₂ := compactSupportCohomologyι_singularCohomologyMap F q hKL₂ y
  refine (toCompactSupport_restrictMap F q hj hC _ ⟨L₂, hL₂⟩ hLN' z).trans
    ((compactLeg_apply_of_eq F q j _ _ hLN' z hN'L hLm x' hz).trans ?_)
  rw [hx', e₁, e₂]

/-- **`H^q_c(Y; F)` is relative Čech cohomology**: let `Z` be a compact Hausdorff space and
`j : Y → Z` an open embedding with `Z ∖ j(Y) = C`, where `Y` is Hausdorff, second countable and
locally Euclidean. Then `Ȟ^q(Z, C; F) → H^q_c(Y; F)` is bijective. -/
theorem bijective_toCompactSupport : Function.Bijective (toCompactSupport F q hj hC) :=
  ⟨injective_toCompactSupport F q hj hC hY, surjective_toCompactSupport F q hj hC hY⟩

end Comparison

section Naturality

variable {U Y Z : TopCat.{0}} [CompactSpace Z] [T2Space Z] [T2Space Y] (F : ModuleCat.{0} ℤ) (q : ℕ)
  {i : U ⟶ Y} {j : Y ⟶ Z} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
  (hij : IsOpenEmbedding (i ≫ j)) {C D : Set Z} (hC : (range j)ᶜ = C)
  (hD : (range (i ≫ j))ᶜ = D)

include hi hj hij hC hD in
/-- **Naturality for open embeddings**: for open embeddings `i : U → Y` and `j : Y → Z`, the
restriction `Ȟ^q(Z, Z ∖ U; F) → Ȟ^q(Z, Z ∖ Y; F)` corresponds to the extension of classes with
compact support `i_! : H^q_c(U; F) → H^q_c(Y; F)`. -/
theorem toCompactSupport_naturality (hCD : C ⊆ D) :
    restrictMap F q hCD ≫ toCompactSupport F q hj hC =
      toCompactSupport F q hij hD ≫ TopCat.compactSupportCohomologyExtend hi q := by
  refine ConcreteCategory.ext_apply fun x => ?_
  obtain ⟨N, ⟨hNc, hN⟩, z, rfl⟩ := (tautSystem_id D).exists_restrictMap_eq F q x
  have hDN := subset_of_mem_nhdsSet hN
  have hK := mapsTo_complNbhd hij hD hN
  set K := complNbhd hij hD hN
  have hK' : MapsTo (𝟙 Y) (K.map i i.hom.continuous : Set Y)ᶜ (j ⁻¹' N) := fun y hy => by
    by_contra h
    by_cases hyr : y ∈ range i
    · obtain ⟨u, rfl⟩ := hyr
      exact hy ⟨u, by_contra fun hu => h (hK hu), rfl⟩
    · refine h (hDN (hD ▸ ?_))
      rintro ⟨u, hu⟩
      exact hyr ⟨u, hj.injective hu⟩
  have hiN : MapsTo i ((i ≫ j) ⁻¹' N) (j ⁻¹' N) := fun _ hx => hx
  have key : compactLeg F q j N (K.map i i.hom.continuous) hK' =
      compactLeg F q (i ≫ j) N K hK ≫ TopCat.compactSupportCohomologyExtend hi q := by
    have e : pullbackPair F q (i ≫ j) N = pullbackPair F q j N ≫
        cohomologyMap (G := PUnit.{1}) .rel F q i.hom.continuous (fun _ _ => rfl) hiN :=
      cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := F) (n := q)
        (A := (i ≫ j) ⁻¹' N) (B := j ⁻¹' N) (C := N) i.hom.continuous (fun _ _ => rfl)
        j.hom.continuous (fun _ _ => rfl) (i ≫ j).hom.continuous (fun _ _ => rfl)
        (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx)
    have hm : MapsTo i (K : Set U)ᶜ (j ⁻¹' N) := fun u hu => hiN (hK hu)
    have e₂ := TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hK hiN hm (Category.id_comp _)
    have e₃ := TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
      (TopCat.mapsTo_compl_compacts_map hi.injective K) hK' hm (Category.comp_id _)
    rw [compactLeg, compactLeg, e]
    simp only [Category.assoc]
    rw [cohomologyMap_comp_cechPair_assoc F q i hiN, ← TopPair.singularCohomologyMap_comp_assoc,
      e₂, ← e₃, TopPair.singularCohomologyMap_comp_assoc,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend hi q K]
  have h₃ := restrictMap_restrictMap F q hCD hDN (hCD.trans hDN) z
  refine (apply_eq_of_eq_comp rfl _).symm.trans ((congrArg _ h₃).trans
    ((toCompactSupport_restrictMap F q hj hC (hCD.trans hDN) _ hK' z).trans ?_))
  refine Eq.trans ?_ (apply_eq_of_eq_comp rfl _)
  rw [key, toCompactSupport_restrictMap F q hij hD hDN _ hK z]
  exact (apply_eq_of_eq_comp rfl z).symm

end Naturality

end TopComb.AlexanderDuality
