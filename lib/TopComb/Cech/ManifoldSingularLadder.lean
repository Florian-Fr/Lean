module

public import TopComb.Cech.ManifoldSingularIn
public import TopComb.Cech.ManifoldSingularGerm
public import TopComb.Cech.Tautness

@[expose] public section

/-!
# Čech and singular cohomology: the ladder of the sequences of a pair

For an open set `N` of a space `Z`, the comparison maps from Čech to singular cohomology form a
map from the exact sequence of the pair `(Z, N)` in Čech cohomology,
`Ȟⁿ(Z, N) → Ȟⁿ(Z) → Ȟⁿ_Z(N) → Ȟⁿ⁺¹(Z, N)`, to the exact sequence of the pair in singular
cohomology, `Hⁿ(Z, N) → Hⁿ(Z) → Hⁿ(N) → Hⁿ⁺¹(Z, N)`; on `Ȟⁿ_Z(N)` the comparison map is the map
`ρ : Ȟⁿ_Z(N) → Ȟⁿ(N)` of the inclusion followed by the comparison map of `N`.

* `Cech.singularTripleConnecting_empty`: the connecting map of the triple `(Z, N, ∅)` is the
  connecting map of the pair `(Z, N)` after `Hⁿ(N, ∅) ≅ Hⁿ(N)`.
* `Cech.pairLadder`: for a monotone family of sets `s i` of `Z`, the two exact sequences of the
  pairs `(Z, s i)` and the comparison maps between them, as a map of exact sequences of families
  of groups (`Cech.GermLadder`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set

namespace TopComb.Cech

section Connecting

variable {Y : TopCat.{0}} (S : Set Y) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The map from the singular chain sequence of the pair `(Y, S)` to that of the triple
`(Y, S, ∅)`. -/
def pairToTripleChainMap :
    (TopPair.ofSubset S).singularChainComplexShortComplex (ModuleCat.of R R) ⟶
      (TauCeti.TopTriple.ofSubset (empty_subset S)).singularChainComplexShortComplex
        (ModuleCat.of R R) where
  τ₁ := (TauCeti.TopTriple.innerPair.obj
    (TauCeti.TopTriple.ofSubset (empty_subset S))).singularChainComplexπ (ModuleCat.of R R)
  τ₂ := (TauCeti.TopTriple.totalPair.obj
    (TauCeti.TopTriple.ofSubset (empty_subset S))).singularChainComplexπ (ModuleCat.of R R)
  τ₃ := 𝟙 _
  comm₁₂ := (TauCeti.TopTriple.ofSubset (empty_subset S)).singularChainComplexπ_comp_innerToTotal
    (ModuleCat.of R R)
  comm₂₃ := ((TauCeti.TopTriple.ofSubset (empty_subset S)).singularChainComplexπ_comp_totalToOuter
    (ModuleCat.of R R)).trans (Category.comp_id _).symm

/-- **The connecting map of the triple `(Y, S, ∅)` is that of the pair `(Y, S)`**: it is
`Hⁿ(S, ∅) ≅ Hⁿ(S)` followed by the connecting map `Hⁿ(S) → Hⁿ⁺¹(Y, S)` of the pair. -/
theorem singularTripleConnecting_empty :
    singularTripleConnecting R (empty_subset S) M n =
      innerPairπ S R M n ≫
        (TopPair.ofSubset S).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1) := by
  have key := HomologicalComplex.HomologySequence.δ_naturality
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).mapShortComplex.map
      (ShortComplex.opMap (pairToTripleChainMap S R)))
    (singularTripleCochainShortExact R (empty_subset S) M)
    ((TopPair.ofSubset S).shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M)
    n (n + 1) rfl
  have e : ((TauCeti.ChainComplex.linearYonedaFunctor R M).mapShortComplex.map
      (ShortComplex.opMap (pairToTripleChainMap S R))).τ₁ = 𝟙 _ :=
    (TauCeti.ChainComplex.linearYonedaFunctor R M).map_id _
  rw [e] at key
  erw [HomologicalComplex.homologyMap_id, Category.comp_id] at key
  exact key

end Connecting

section Squares

variable {Z : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The restriction `Ȟⁿ(Z, T) → Ȟⁿ(Z, S)` is the map of the identity of pairs. -/
theorem restrictMap_eq_cohomologyMap_id' {S T : Set Z} (h : S ⊆ T) :
    restrictMap M n h = cohomologyMap .rel M n continuous_id (fun _ _ => rfl) h := by
  have e := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := n) (f := id) (A := S) (A' := T) (B := S) (B' := S) continuous_id
    (fun _ _ => rfl) (hBA := subset_refl S) (hBA' := h) h preimage_id.ge
  have h0 : cohomologyMapOfSubset PUnit.{1} .rel (subset_refl S) M n = 𝟙 _ := restrictMap_id M n S
  rw [h0, Category.comp_id, cohomologyMap_id, Category.comp_id] at e
  exact e.symm

/-- **The comparison maps commute with `Ȟⁿ(Z, S) → Ȟⁿ(Z)` and `Hⁿ(Z, S) → Hⁿ(Z)`.** -/
theorem restrictMap_comp_cechToSingular (S : Set Z) :
    restrictMap M n (empty_subset S) ≫ cechToSingular Z R M n =
      cechToSingularRel Z R M n S ≫ Smith.cohomologyMap (pairπ R S) M n := by
  rw [← cechToSingularRel_comp_cohomologyMap_pairπ, ← Category.assoc,
    cohomologyMapOfSubset_comp_cechToSingularRel, Category.assoc, ← Smith.cohomologyMap_comp,
    pairπ_comp_singularPairMap]

/-- **The comparison maps commute with `Ȟⁿ(Z) → Ȟⁿ_Z(S)` and `Hⁿ(Z) → Hⁿ(S)`**, the comparison
map on `Ȟⁿ_Z(S)` being `ρ` followed by the comparison map of `S`. -/
theorem cohomologyToIn_comp_cechToSingular (S : Set Z) :
    cohomologyToIn PUnit.{1} .rel (empty_subset S) M n ≫ cohomologyInRestriction R M n S ≫
        cechToSingular (TopCat.of S) R M n =
      cechToSingular Z R M n ≫ singularMap R M n (subsetInclusion S) := by
  rw [← Category.assoc, cohomologyToIn_comp_cohomologyInRestriction, cechMap_comp_cechToSingular]

/-- **The comparison maps commute with the connecting maps** of the pair `(Z, S)`. -/
theorem cohomologyInConnecting_comp_cechToSingularRel_empty (S : Set Z) :
    cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M n ≫
        cechToSingularRel Z R M (n + 1) S =
      (cohomologyInRestriction R M n S ≫ cechToSingular (TopCat.of S) R M n) ≫
        (TopPair.ofSubset S).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1) := by
  rw [cohomologyInConnecting_comp_cechToSingularRel, singularTripleConnecting_empty]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (cechToSingularIn_comp_innerPairπ S R M n))

/-- The restrictions of `Ȟⁿ(Z) → Ȟⁿ_Z(S)` to smaller sets. -/
theorem cohomologyToIn_comp_cohomologyInRes {S' S : Set Z} (h : S' ⊆ S) :
    cohomologyToIn PUnit.{1} .rel (empty_subset S) M n ≫ cohomologyInRes R M n h =
      cohomologyToIn PUnit.{1} .rel (empty_subset S') M n := by
  have e := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (id : Z → Z)) continuous_id (fun _ _ => rfl) (hBA := empty_subset S')
    (hBA' := empty_subset S) h (empty_subset _)
  rw [cohomologyMap_id, Category.id_comp] at e
  exact e.symm

/-- The connecting maps of the pairs `(Z, S)` commute with the restrictions. -/
theorem cohomologyInRes_comp_cohomologyInConnecting {S' S : Set Z} (h : S' ⊆ S) :
    cohomologyInRes R M n h ≫ cohomologyInConnecting PUnit.{1} .rel (empty_subset S') M n =
      cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M n ≫ restrictMap M (n + 1) h := by
  rw [restrictMap_eq_cohomologyMap_id']
  exact cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (id : Z → Z)) continuous_id (fun _ _ => rfl) (hBA := empty_subset S')
    (hBA' := empty_subset S) h (empty_subset _)

/-- The singular restrictions `Hⁿ(Z, S) → Hⁿ(Z, S')` compose. -/
theorem singularPairMap_comp {S'' S' S : Set Z} (h : S'' ⊆ S') (h' : S' ⊆ S) :
    singularPairMap R h ≫ singularPairMap R h' = singularPairMap R (h.trans h') := by
  refine (TopPair.singularChainComplexMap_comp _ _ _).symm.trans
    (congrArg (TopPair.singularChainComplexMap · _) (TopPair.hom_ext_of_fst _ rfl))

end Squares

/-- **A family of modules with restriction morphisms**, as a family of groups. -/
def GermFamily.ofModuleCat {I : Type} [Preorder I] {R : Type} [Ring R]
    (obj : I → ModuleCat.{0} R) (res : ∀ {i j : I}, j ≤ i → (obj i ⟶ obj j))
    (res_res : ∀ {i j k : I} (hij : j ≤ i) (hjk : k ≤ j),
      res hij ≫ res hjk = res (hjk.trans hij)) : GermFamily I where
  obj i := obj i
  res h := (res h).hom.toAddMonoidHom
  res_res hij hjk x := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (res_res hij hjk)) x

/-- An equation of composites of module maps, evaluated at an element. -/
theorem GermHom.naturality_of_comp {R : Type} [Ring R]
    {A B C D : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D}
    (h : f ≫ g = f' ≫ g') (x : A) : g (f x) = g' (f' x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

section Ladder

variable {Z : TopCat.{0}} {I : Type} [Preorder I] {s : I → Set Z} (hs : Monotone s)
  (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- The Čech groups `Ȟ^q(Z, s i)`. -/
def relFamily (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat (fun i => cohomology PUnit.{1} Z (s i) M q)
    (fun h => restrictMap M q (hs h)) fun _ _ => restrictMap_comp M q _ _ _

/-- The constant family `Ȟ^q(Z)`. -/
def absFamily (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat (fun _ => cohomology PUnit.{1} Z ∅ M q) (fun _ => 𝟙 _)
    fun _ _ => Category.id_comp _

/-- The Čech groups `Ȟ^q_Z(s i)`. -/
def innFamily (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat (fun i => cohomologyIn PUnit.{1} Z (empty_subset (s i)) M q)
    (fun h => cohomologyInRes R M q (hs h)) fun _ _ => cohomologyInRes_comp R M q _ _

/-- The singular groups `H^q(Z, s i)`. -/
def relFamily' (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat
    (fun i => (TopPair.ofSubset (s i)).singularCohomology (ModuleCat.of R R) R M q)
    (fun h => Smith.cohomologyMap (singularPairMap R (hs h)) M q) fun _ _ => by
      rw [← Smith.cohomologyMap_comp, singularPairMap_comp]

/-- The constant family `H^q(Z)`. -/
def absFamily' (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat (fun _ => singularCohomologyOf Z R M q) (fun _ => 𝟙 _)
    fun _ _ => Category.id_comp _

/-- The singular groups `H^q(s i)`. -/
def innFamily' (q : ℕ) : GermFamily I :=
  GermFamily.ofModuleCat (fun i => singularCohomologyOf (TopCat.of (s i)) R M q)
    (fun h => singularMap R M q (subsetInclusionOfSubset (hs h))) fun _ _ =>
      (singularMap_comp R M q _ _).symm

/-- **The ladder of the sequences of the pairs `(Z, s i)`**: the exact sequences of the pairs in
Čech and in singular cohomology, and the comparison maps between them. -/
def pairLadder : GermLadder I where
  rel := relFamily hs R M
  abs := absFamily R M
  inn := innFamily hs R M
  rel' := relFamily' hs R M
  abs' := absFamily' R M
  inn' := innFamily' hs R M
  f₁ q :=
    { app i := (restrictMap M q (empty_subset (s i))).hom.toAddMonoidHom
      naturality h x := (GermHom.naturality_of_comp
        ((restrictMap_comp M q _ _ _).trans (Category.comp_id _).symm) x).symm }
  f₂ q :=
    { app i := (cohomologyToIn PUnit.{1} .rel (empty_subset (s i)) M q).hom.toAddMonoidHom
      naturality h x := GermHom.naturality_of_comp
        ((cohomologyToIn_comp_cohomologyInRes R M q (hs h)).trans (Category.id_comp _).symm) x }
  f₃ q :=
    { app i := (cohomologyInConnecting PUnit.{1} .rel (empty_subset (s i)) M q).hom.toAddMonoidHom
      naturality h x := (GermHom.naturality_of_comp
        (cohomologyInRes_comp_cohomologyInConnecting R M q (hs h)) x).symm }
  g₁ q :=
    { app i := (Smith.cohomologyMap (pairπ R (s i)) M q).hom.toAddMonoidHom
      naturality h x := (GermHom.naturality_of_comp
        (((Smith.cohomologyMap_comp _ _ _ _).symm.trans (by rw [pairπ_comp_singularPairMap])).trans
          (Category.comp_id _).symm) x).symm }
  g₂ q :=
    { app i := (singularMap R M q (subsetInclusion (s i))).hom.toAddMonoidHom
      naturality h x := GermHom.naturality_of_comp
        (((singularMap_comp R M q _ _).symm).trans (Category.id_comp _).symm) x }
  g₃ q :=
    { app i := ((TopPair.ofSubset (s i)).singularCohomologyδ (ModuleCat.of R R) R M q
        (q + 1)).hom.toAddMonoidHom
      naturality h x := GermHom.naturality_of_comp
        (TopPair.singularCohomologyδ_naturality (TauCeti.TopTriple.totalToOuter.app
          (TauCeti.TopTriple.ofSubset (hs h))) q (q + 1)) x }
  cRel q :=
    { app i := (cechToSingularRel Z R M q (s i)).hom.toAddMonoidHom
      naturality h x := (GermHom.naturality_of_comp
        (cohomologyMapOfSubset_comp_cechToSingularRel R M q (hs h)) x).symm }
  cAbs q :=
    { app _ := (cechToSingular Z R M q).hom.toAddMonoidHom
      naturality _ _ := rfl }
  cInn q :=
    { app i := (cohomologyInRestriction R M q (s i) ≫
        cechToSingular (TopCat.of (s i)) R M q).hom.toAddMonoidHom
      naturality {i j} h x := by
        have e : cohomologyInRes R M q (hs h) ≫ (cohomologyInRestriction R M q (s j) ≫
            cechToSingular (TopCat.of (s j)) R M q) = (cohomologyInRestriction R M q (s i) ≫
            cechToSingular (TopCat.of (s i)) R M q) ≫
              singularMap R M q (subsetInclusionOfSubset (hs h)) := by
          rw [← Category.assoc, cohomologyInRes_comp_cohomologyInRestriction, Category.assoc,
            cechMap_comp_cechToSingular, Category.assoc]
        exact (GermHom.naturality_of_comp e x).symm }
  ex₁ q i := exact_pair₁ PUnit.{1} .rel (s i) M q
  ex₂ q i := exact_pair₂ PUnit.{1} .rel (s i) M q
  ex₃ q i := exact_pair₃ PUnit.{1} .rel (s i) M q
  inj₀ i := injective_cohomologyMapOfSubset_zero .rel (empty_subset (s i)) M
  ex₁' q i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopPair.ofSubset (s i)).singularCohomology_exact_space (ModuleCat.of R R) R M q)
  ex₂' q i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopPair.ofSubset (s i)).singularCohomology_exact_subspace (ModuleCat.of R R) R M q (q + 1))
  ex₃' q i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopPair.ofSubset (s i)).singularCohomology_exact_relative (ModuleCat.of R R) R M q (q + 1))
  inj₀' i := (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((TopPair.ofSubset (s i)).singularCohomologyπ (ModuleCat.of R R) R M 0)))
  s₁ q i x := GermHom.naturality_of_comp (restrictMap_comp_cechToSingular R M q (s i)) x
  s₂ q i x := GermHom.naturality_of_comp (cohomologyToIn_comp_cechToSingular R M q (s i)) x
  s₃ q i x := GermHom.naturality_of_comp
    (cohomologyInConnecting_comp_cechToSingularRel_empty R M q (s i)) x

/-- **On the absolute terms, eventual bijectivity is bijectivity**: if the comparison maps of the
ladder are eventually bijective on the absolute terms `Ȟ^q(Z) → H^q(Z)`, then `Ȟ^q(Z) → H^q(Z)`
is an isomorphism. -/
theorem isIso_cechToSingular_of_bij [Nonempty I] {q : ℕ}
    (h : GermLadder.Bij ((pairLadder hs R M).cAbs q)) : IsIso (cechToSingular Z R M q) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨_, _, h0⟩ := h.1 (Classical.arbitrary I) x hx
    exact h0
  · obtain ⟨_, _, x, hx⟩ := h.2 (Classical.arbitrary I) y
    exact ⟨x, hx⟩

/-- **An isomorphism `Ȟ^q(Z) → H^q(Z)` is eventually bijective** on the absolute terms of the
ladder. -/
theorem bij_cAbs_of_isIso {q : ℕ} (h : IsIso (cechToSingular Z R M q)) :
    GermLadder.Bij ((pairLadder hs R M).cAbs q) := by
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 h
  refine ⟨fun i x hx => ⟨i, le_rfl, ?_⟩, fun i y => ?_⟩
  · exact (injective_iff_map_eq_zero _).1 hb.1 x hx
  · obtain ⟨x, hx⟩ := hb.2 y
    exact ⟨i, le_rfl, x, hx⟩

/-- **The comparison maps on the subspace terms are eventually bijective** if every `s i` contains
the closure of some `s j` with `j ≤ i`, and the comparison maps `Ȟ^q(s i) → H^q(s i)` are
isomorphisms: `ρ : Ȟ^q_Z(s i) → Ȟ^q(s i)` is inverse to the extensions
`Ȟ^q(s i) → Ȟ^q_Z(s j)` up to restrictions. -/
theorem bij_cInn [T2Space Z] (hcl : ∀ i, ∃ j, ∃ _ : j ≤ i, closure (s j) ⊆ s i)
    (hc : ∀ i q, IsIso (cechToSingular (TopCat.of (s i)) R M q)) (q : ℕ) :
    GermLadder.Bij ((pairLadder hs R M).cInn q) := by
  refine ⟨fun i x hx => ?_, fun i y => ?_⟩
  · obtain ⟨j, hj, hcj⟩ := hcl i
    have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 (hc i q)).1
    have hρ : (cohomologyInRestriction R M q (s i)).hom x = 0 :=
      (injective_iff_map_eq_zero _).1 hinj _ hx
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyInRestriction_comp_cohomologyInExtension R M q hcj)) x
    exact ⟨j, hj, e.symm.trans ((congrArg (cohomologyInExtension R M q hcj).hom hρ).trans
      (map_zero _))⟩
  · obtain ⟨j, hj, hcj⟩ := hcl i
    obtain ⟨z, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (hc i q)).2 y
    refine ⟨j, hj, (cohomologyInExtension R M q hcj).hom z, ?_⟩
    have e : cohomologyInExtension R M q hcj ≫ cohomologyInRestriction R M q (s j) ≫
        cechToSingular (TopCat.of (s j)) R M q =
        cechToSingular (TopCat.of (s i)) R M q ≫
          singularMap R M q (subsetInclusionOfSubset (hs hj)) := by
      rw [← Category.assoc, cohomologyInExtension_comp_cohomologyInRestriction,
        cechMap_comp_cechToSingular]
    exact GermHom.naturality_of_comp e z

end Ladder

end TopComb.Cech
