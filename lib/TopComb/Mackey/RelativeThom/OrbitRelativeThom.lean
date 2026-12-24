module

public import TopComb.Mackey.RelativeThom.ProductThom
public import TopComb.Mackey.RelativeThom.Collar

/-!
# The relative Thom isomorphism for orbit spaces: open pairs

Let `G` be a finite group, `V ≠ 0` a complex representation of real dimension `r`, `R` a commutative
ring in which `|G|` is invertible, and `(X, A)` a pair of `G`-spaces with `A` open in `X`. The class
`t(X) ∈ H^r((X × V)/G, (X × V₀)/G; R)` of `TopComb.orbitThomClass` and the relative cup product give

`H^k(X/G, A/G; M) → H^{k+r}((X × V)/G, (A × V ∪ X × V₀)/G; M)`, `a ↦ q^*a ⌣ t(X)`

(`orbitRelThom`). It is natural (`orbitRelThom_naturality`) and an isomorphism if the comparisons of
chains are quasi-isomorphisms (`bijective_orbitRelThom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopPair TauCeti Module Set Topology

namespace TopComb

universe u

open GSpacePair

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousConstSMul G V]

namespace GSpacePair

variable (P : GSpacePair G)

/-- The subset `A/G` of `X/G`. -/
def orbitImage : Set P.orbitSpace :=
  range ((orbitPair G).obj P).map

variable {P}

theorem mk_mem_orbitImage (x : P.carrier) : P.orbitProjection x ∈ P.orbitImage ↔ x ∈ P.sub :=
  mem_range_orbitPair_map x

theorem isOpen_orbitImage (hA : IsOpen P.sub) : IsOpen P.orbitImage := by
  refine (isQuotientMap_quot_mk (r := orbitRel G P.carrier)).isOpen_preimage.1 ?_
  convert hA
  ext x
  exact mk_mem_orbitImage x

theorem mapsTo_orbitImage {Q : GSpacePair G} (f : P ⟶ Q) :
    MapsTo (orbitSpaceMap f) P.orbitImage Q.orbitImage := by
  intro x
  induction x using Quotient.inductionOn with
  | h x => exact fun hx => (mk_mem_orbitImage _).2 (f.mapsTo ((mk_mem_orbitImage x).1 hx))

variable (P) in
/-- The pair `(X/G, A/G)`, with `A/G` as a subset of `X/G`. -/
def orbitPairIso : (orbitPair G).obj P ≅ ofSubset (X := P.orbitSpace) P.orbitImage :=
  isoOfSubsetRange _

theorem fst_orbitPairIso_hom (x : P.orbitSpace) : TopPair.Hom.fst P.orbitPairIso.hom x = x :=
  isoOfSubsetRange_hom_fst_apply ((orbitPair G).obj P) x

theorem fst_orbitPairIso_inv (x : P.orbitSpace) : TopPair.Hom.fst P.orbitPairIso.inv x = x :=
  isoOfSubsetRange_inv_fst_apply ((orbitPair G).obj P) x

variable (V P) in
omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem mem_orbitImage_relThomPair (x : (thomPair V P).orbitSpace) :
    x ∈ (relThomPair V P).orbitImage ↔
      x ∈ orbitProj V P ⁻¹' P.orbitImage ∪ (thomPair V P).orbitImage := by
  induction x using Quotient.inductionOn with
  | h x =>
    refine (mk_mem_orbitImage (P := relThomPair V P) x).trans (or_congr ?_ ?_)
    · exact (mk_mem_orbitImage (P := P) x.1).symm
    · exact (mk_mem_orbitImage (P := thomPair V P) x).symm

variable (V P) in
/-- The pair `((X × V)/G, (A × V ∪ X × V₀)/G)`, with subsets of `(X × V)/G`. -/
def relOrbitPairIso : (orbitPair G).obj (relThomPair V P) ≅
    ofSubset (X := (thomPair V P).orbitSpace)
      (orbitProj V P ⁻¹' P.orbitImage ∪ (thomPair V P).orbitImage) :=
  (relThomPair V P).orbitPairIso ≪≫
    ofSubsetIso (X := (thomPair V P).orbitSpace) (Y := (thomPair V P).orbitSpace)
      (Homeomorph.refl _) (mem_orbitImage_relThomPair V P)

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem fst_relOrbitPairIso_hom (x : (thomPair V P).orbitSpace) :
    TopPair.Hom.fst (relOrbitPairIso V P).hom x = x := by
  let e := ofSubsetIso (X := (thomPair V P).orbitSpace) (Y := (thomPair V P).orbitSpace)
    (Homeomorph.refl _) (mem_orbitImage_relThomPair V P)
  have h0 : e.hom = ofSubsetMap (𝟙 (thomPair V P).orbitSpace)
      fun x => (mem_orbitImage_relThomPair V P x).1 := ofSubsetIso_hom ..
  have h1 (y : (thomPair V P).orbitSpace) : TopPair.Hom.fst e.hom y = y := by
    rw [h0]
    exact ofSubsetMap_fst_apply (𝟙 (thomPair V P).orbitSpace) _ y
  exact (h1 _).trans (fst_orbitPairIso_hom (P := relThomPair V P) x)

end GSpacePair

variable [Finite G] {R : Type u} [CommRing R] {P Q : GSpacePair G}
  (hR : IsUnit (Nat.card G : R)) (hT : QuasiIso ((orbitComparison G IntLift).app (thomPair V P)))
  (hTQ : QuasiIso ((orbitComparison G IntLift).app (thomPair V Q))) {r : ℕ}
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r)
  (M : ModuleCat.{u} R) (hA : IsOpen P.sub) (hB : IsOpen Q.sub)

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [Finite G] in
theorem isOpen_thomPair_sub : IsOpen (thomPair V P).sub :=
  isOpen_ne.preimage continuous_snd

/-- The class `t(X)`, for `(X × V₀)/G` as a subset of `(X × V)/G`. -/
def orbitThomClass' : (ofSubset (X := (thomPair V P).orbitSpace)
    (thomPair V P).orbitImage).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r :=
  TopPair.singularCohomologyMap (thomPair V P).orbitPairIso.inv r (orbitThomClass hR hT w)

/-- **The relative Thom homomorphism for orbit spaces**
`H^k(X/G, A/G; M) → H^m((X × V)/G, (A × V ∪ X × V₀)/G; M)`, `a ↦ q^*a ⌣ t(X)`, for a pair `(X, A)`
of `G`-spaces with `A` open in `X`, `k + r = m`. -/
def orbitRelThom (k m : ℕ) (h : k + r = m) :
    ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R M m :=
  (TopPair.singularCohomologyMap (relOrbitPairIso V P).hom m).hom ∘ₗ
    relativeThom M (E := (thomPair V P).orbitSpace) (B := P.orbitSpace) (orbitProj V P)
      (A := P.orbitImage) (isOpen_orbitImage hA) (isOpen_orbitImage isOpen_thomPair_sub)
      (orbitThomClass' hR hT w) k m h ∘ₗ
    (TopPair.singularCohomologyMap P.orbitPairIso.inv k).hom

variable {k m : ℕ} (h : k + r = m)

theorem orbitRelThom_apply (a : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k) :
    orbitRelThom hR hT w M hA k m h a =
      TopPair.singularCohomologyMap (relOrbitPairIso V P).hom m
        (relativeThom M (E := (thomPair V P).orbitSpace) (B := P.orbitSpace) (orbitProj V P)
          (A := P.orbitImage) (isOpen_orbitImage hA) (isOpen_orbitImage isOpen_thomPair_sub)
          (orbitThomClass' hR hT w) k m h (TopPair.singularCohomologyMap P.orbitPairIso.inv k a)) :=
  rfl

/-- **Naturality** of the relative Thom homomorphisms for open pairs. -/
theorem orbitRelThom_naturality (f : P ⟶ Q)
    (a : ((orbitPair G).obj Q).singularCohomology (ModuleCat.of R R) R M k) :
    orbitRelThom hR hT w M hA k m h (TopPair.singularCohomologyMap ((orbitPair G).map f) k a) =
      TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) f)) m
        (orbitRelThom hR hTQ w M hB k m h a) := by
  let F := orbitSpaceMap (thomPairMap (V := V) f)
  have hF : MapsTo F (thomPair V P).orbitImage (thomPair V Q).orbitImage :=
    mapsTo_orbitImage (thomPairMap (V := V) f)
  have hf := mapsTo_orbitImage f
  have hc : F ≫ orbitProj V Q = orbitProj V P ≫ orbitSpaceMap f := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  have hFf : MapsTo F (orbitProj V P ⁻¹' P.orbitImage ∪ (thomPair V P).orbitImage)
      (orbitProj V Q ⁻¹' Q.orbitImage ∪ (thomPair V Q).orbitImage) := by
    refine fun x hx => hx.imp (fun h => ?_) fun h => hF h
    have h1 : orbitProj V Q (F x) = orbitSpaceMap f (orbitProj V P x) :=
      ConcreteCategory.congr_hom hc x
    change orbitProj V Q (F x) ∈ Q.orbitImage
    rw [h1]
    exact hf h
  have h1 : P.orbitPairIso.inv ≫ (orbitPair G).map f =
      ofSubsetMap (orbitSpaceMap f) hf ≫ Q.orbitPairIso.inv :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x =>
      (congrArg (orbitSpaceMap f) (fst_orbitPairIso_inv x)).trans
        ((fst_orbitPairIso_inv _).trans (ofSubsetMap_fst_apply _ hf x)).symm)
  have h2 : (thomPair V P).orbitPairIso.inv ≫ (orbitPair G).map (thomPairMap (V := V) f) =
      ofSubsetMap F hF ≫ (thomPair V Q).orbitPairIso.inv :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x =>
      (congrArg F (fst_orbitPairIso_inv x)).trans
        ((fst_orbitPairIso_inv _).trans (ofSubsetMap_fst_apply _ hF x)).symm)
  have h3 : (orbitPair G).map (relThomPairMap (V := V) f) ≫ (relOrbitPairIso V Q).hom =
      (relOrbitPairIso V P).hom ≫ ofSubsetMap F hFf := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    refine (fst_relOrbitPairIso_hom (P := Q) (F x)).trans ?_
    exact ((ofSubsetMap_fst_apply F hFf _).trans
      (congrArg F (fst_relOrbitPairIso_hom (P := P) x))).symm
  have ht : TopPair.singularCohomologyMap (ofSubsetMap F hF) r (orbitThomClass' hR hTQ w) =
      orbitThomClass' hR hT w := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine (congrArg (fun f => TopPair.singularCohomologyMap f r (orbitThomClass hR hTQ w))
      h2.symm).trans ?_
    refine (singularCohomologyMap_comp_apply _ _ _ _).trans ?_
    exact congrArg _ (orbitThomClass_map hR hT hTQ w f)
  have ha : TopPair.singularCohomologyMap P.orbitPairIso.inv k
      (TopPair.singularCohomologyMap ((orbitPair G).map f) k a) =
        TopPair.singularCohomologyMap (ofSubsetMap (orbitSpaceMap f) hf) k
          (TopPair.singularCohomologyMap Q.orbitPairIso.inv k a) := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine (congrArg (fun f => TopPair.singularCohomologyMap f k a) h1).trans ?_
    exact singularCohomologyMap_comp_apply _ _ _ _
  have key := relativeThom_naturality (M := M) (orbitProj V Q) (isOpen_orbitImage hB)
    (isOpen_orbitImage isOpen_thomPair_sub) (orbitThomClass' hR hTQ w) h (orbitProj V P)
    (isOpen_orbitImage hA) (isOpen_orbitImage isOpen_thomPair_sub) F (orbitSpaceMap f) hc hF hf hFf
    (TopPair.singularCohomologyMap Q.orbitPairIso.inv k a)
  rw [orbitRelThom_apply, orbitRelThom_apply, ha, ← ht]
  refine (congrArg _ key).trans ?_
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  refine Eq.trans ?_ (singularCohomologyMap_comp_apply _ _ _ _)
  exact congrArg (fun f => TopPair.singularCohomologyMap f m _) h3.symm

section Product

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [Finite G]
  [DistribMulAction G V] [ContinuousConstSMul G V] in
theorem isOpen_offZero : IsOpen (offZero V P.carrier) :=
  isOpen_ne.preimage continuous_snd

/-- The relative Thom homomorphism `H^k(X, A; M) → H^m(X × V, A × V ∪ X × V₀; M)` of the product
bundle. -/
def spaceRelThom (k m : ℕ) (h : k + r = m) :
    P.toTopPair.singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      (relThomPair V P).toTopPair.singularCohomology (ModuleCat.of R R) R M m :=
  relativeThom M (E := TopCat.of (P.carrier × V)) (B := TopCat.of P.carrier)
    (TopCat.ofHom ContinuousMap.fst) (A := P.sub) hA isOpen_offZero
    (prodFibreClass P.carrier w) k m h

/-- The relative Thom homomorphisms commute with the projections onto the orbit spaces. -/
theorem toOrbitPair_orbitRelThom
    (a : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k) :
    TopPair.singularCohomologyMap (relThomPair V P).toOrbitPair m
        (orbitRelThom hR hT w M hA k m h a) =
      spaceRelThom w M hA k m h (TopPair.singularCohomologyMap P.toOrbitPair k a) := by
  let F := (thomPair V P).orbitProjection
  have hF : MapsTo F (offZero V P.carrier) (thomPair V P).orbitImage :=
    fun x hx => (mk_mem_orbitImage (P := thomPair V P) x).2 hx
  have hf : MapsTo P.orbitProjection P.sub P.orbitImage := fun x hx => (mk_mem_orbitImage x).2 hx
  have hFf : MapsTo F ((TopCat.ofHom ContinuousMap.fst : TopCat.of (P.carrier × V) ⟶
      TopCat.of P.carrier) ⁻¹' P.sub ∪ offZero V P.carrier)
      (orbitProj V P ⁻¹' P.orbitImage ∪ (thomPair V P).orbitImage) :=
    fun x hx => hx.imp (fun h => hf h) fun h => hF h
  have ht : TopPair.singularCohomologyMap (ofSubsetMap F hF) r (orbitThomClass' hR hT w) =
      prodFibreClass P.carrier w := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ (toOrbitPair_orbitThomClass hR hT w)
    refine congrArg (fun f => TopPair.singularCohomologyMap f r (orbitThomClass hR hT w)) ?_
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x =>
      (fst_orbitPairIso_inv _).trans (ofSubsetMap_fst_apply F hF x))
  have ha : TopPair.singularCohomologyMap (ofSubsetMap P.orbitProjection hf) k
      (TopPair.singularCohomologyMap P.orbitPairIso.inv k a) =
        TopPair.singularCohomologyMap P.toOrbitPair k a := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine congrArg (fun f => TopPair.singularCohomologyMap f k a) ?_
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x =>
      (fst_orbitPairIso_inv _).trans (ofSubsetMap_fst_apply _ hf x))
  have h3 : (relThomPair V P).toOrbitPair ≫ (relOrbitPairIso V P).hom = ofSubsetMap F hFf := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    exact (fst_relOrbitPairIso_hom (P := P) (F x)).trans (ofSubsetMap_fst_apply F hFf x).symm
  have key := relativeThom_naturality (M := M) (orbitProj V P) (isOpen_orbitImage hA)
    (isOpen_orbitImage isOpen_thomPair_sub) (orbitThomClass' hR hT w) h
    (E' := TopCat.of (P.carrier × V)) (B' := TopCat.of P.carrier)
    (TopCat.ofHom ContinuousMap.fst) (A' := P.sub) (E₀' := offZero V P.carrier)
    hA isOpen_offZero F P.orbitProjection rfl hF hf hFf
    (TopPair.singularCohomologyMap P.orbitPairIso.inv k a)
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    exact congrArg (fun f => TopPair.singularCohomologyMap f m _) h3
  · exact congrArg₂ (fun t a => relativeThom M (E := TopCat.of (P.carrier × V))
      (B := TopCat.of P.carrier) (TopCat.ofHom ContinuousMap.fst) (A := P.sub) hA isOpen_offZero
      t k m h a) ht ha

omit [Finite G] in
/-- The relative Thom homomorphism of the product bundle is equivariant. -/
theorem translation_spaceRelThom (g : G)
    (a : P.toTopPair.singularCohomology (ModuleCat.of R R) R M k) :
    spaceRelThom w M hA k m h (TopPair.singularCohomologyMap (P.translation g) k a) =
      TopPair.singularCohomologyMap ((relThomPair V P).translation g) m
        (spaceRelThom w M hA k m h a) := by
  let F : TopCat.of (P.carrier × V) ⟶ TopCat.of (P.carrier × V) :=
    TopPair.Hom.fst ((thomPair V P).translation g)
  have hF : MapsTo F (offZero V P.carrier) (offZero V P.carrier) :=
    fun x hx => (thomPair V P).smul_mem g hx
  have hf : MapsTo (P.translationMap g) P.sub P.sub := fun x hx => P.smul_mem g hx
  have hFf : MapsTo F ((TopCat.ofHom ContinuousMap.fst : TopCat.of (P.carrier × V) ⟶
      TopCat.of P.carrier) ⁻¹' P.sub ∪ offZero V P.carrier) ((TopCat.ofHom ContinuousMap.fst :
        TopCat.of (P.carrier × V) ⟶ TopCat.of P.carrier) ⁻¹' P.sub ∪ offZero V P.carrier) :=
    fun x hx => hx.imp (fun h => hf h) fun h => hF h
  have ht : TopPair.singularCohomologyMap (ofSubsetMap F hF) r (prodFibreClass P.carrier w) =
      prodFibreClass P.carrier w := by
    refine Eq.trans ?_ (translation_fibreClass P w g)
    refine congrArg (fun f => TopPair.singularCohomologyMap f r (fibreClass P w)) ?_
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ofSubsetMap_fst_apply F hF x)
  have ha : TopPair.singularCohomologyMap (ofSubsetMap (P.translationMap g) hf) k a =
        TopPair.singularCohomologyMap (P.translation g) k a :=
    congrArg (fun f => TopPair.singularCohomologyMap f k a) (TopPair.hom_ext_of_fst _
      (TopCat.ext fun x => ofSubsetMap_fst_apply (P.translationMap g) hf x))
  have key := relativeThom_naturality (M := M) (E := TopCat.of (P.carrier × V))
    (B := TopCat.of P.carrier) (TopCat.ofHom ContinuousMap.fst) (A := P.sub)
    (E₀ := offZero V P.carrier) hA isOpen_offZero (prodFibreClass P.carrier w) h
    (E' := TopCat.of (P.carrier × V)) (B' := TopCat.of P.carrier)
    (TopCat.ofHom ContinuousMap.fst) (A' := P.sub) (E₀' := offZero V P.carrier)
    hA isOpen_offZero F (P.translationMap g) rfl hF hf hFf a
  refine Eq.trans (congrArg₂ (fun t a => relativeThom M (E := TopCat.of (P.carrier × V))
      (B := TopCat.of P.carrier) (TopCat.ofHom ContinuousMap.fst) (A := P.sub) hA isOpen_offZero
      t k m h a) ht ha).symm (key.trans ?_)
  refine congrArg (fun f => TopPair.singularCohomologyMap f m (spaceRelThom w M hA k m h a)) ?_
  exact TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ofSubsetMap_fst_apply F hFf x)

end Product

/-- **The relative Thom isomorphism for orbit spaces, open pairs.** Let `G` be a finite group,
`V ≠ 0` a complex representation of real dimension `r`, `|G|` invertible in `R`, and `(X, A)` a pair
of `G`-spaces with `A` open in `X` for which the comparisons of the chains of `(X, A)`,
`(X × V, X × V₀)` and `(X × V, A × V ∪ X × V₀)` are quasi-isomorphisms. Then
`H^k(X/G, A/G; M) → H^{k+r}((X × V)/G, (A × V ∪ X × V₀)/G; M)`, `a ↦ q^*a ⌣ t(X)`, is an
isomorphism. -/
theorem bijective_orbitRelThom (hP : QuasiIso ((orbitComparison G IntLift).app P))
    (hTA : QuasiIso ((orbitComparison G IntLift).app (relThomPair V P))) (hV : 1 ≤ finrank ℂ V)
    (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) {k m : ℕ} (h : k + finrank ℝ V = m) :
    Function.Bijective (orbitRelThom hR hT w M hA k m h) := by
  have hF : 2 ≤ finrank ℝ V := by rw [finrank_real_of_complex]; omega
  have hΨ : Function.Bijective (spaceRelThom (P := P) w M hA k m h) :=
    bijective_relativeThom_prod hF w hw hA isOpen_offZero h
  have hM := bijective_card_smul_of_isUnit hR M
  constructor
  · intro a b hab
    refine injective_toOrbitPair hP hM (hΨ.1 ?_)
    rw [← toOrbitPair_orbitRelThom hR hT, ← toOrbitPair_orbitRelThom hR hT, hab]
  · intro y
    obtain ⟨a', ha'⟩ := hΨ.2 (TopPair.singularCohomologyMap (relThomPair V P).toOrbitPair m y)
    have hinv := (mem_range_toOrbitPair_iff hTA hM _).1 ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_range_toOrbitPair_iff hP hM a').2 fun g => hΨ.1 (by
      rw [translation_spaceRelThom, ha']
      exact hinv g)
    refine ⟨a, injective_toOrbitPair hTA hM ?_⟩
    rw [toOrbitPair_orbitRelThom, ha']

end TopComb
