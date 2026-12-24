module

public import TopComb.GCW.HopfTheorem.MapDegree
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The cohomology of a sum of maps

Let `f, f₁, f₂ : U → V` be maps, `y` a point of `V`, and `E₁`, `E₂` disjoint closed subsets of `U`.
Suppose that `f = f₁` and `f₂ = y` outside `E₂`, and `f = f₂` and `f₁ = y` outside `E₁`. Then
`f^* = f₁^* + f₂^*` on cohomology in positive degrees (`TopComb.integralPullback_eq_add`), and the
degrees of the maps satisfy `d(f) = d(f₁) + d(f₂)` (`TopComb.mapDegree_eq_add`). This applies to
the sum of two maps on a suspension; T. tom Dieck, *Transformation Groups*, p. 129.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

attribute [local instance 2000] ModuleCat.instLinear

open Fundamental (Z)

/-- A map of pairs `(X, A) → (V, y)` which is constant on `X` induces zero on cohomology. -/
theorem singularCohomologyMap_eq_zero_of_const {V : Type} [TopologicalSpace V] {y : V}
    {P : TopPair.{0}} (f : P ⟶ TopPair.ofSubset (X := TopCat.of V) {y})
    (hf : ∀ x : P.fst, TopPair.Hom.fst f x = y) (n : ℕ) :
    TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) f n = 0 := by
  let R := TopPair.ofSubset (X := TopCat.of ({y} : Set V)) univ
  let a : P ⟶ R := TopPair.ofHom (TopCat.ofHom ⟨fun _ ↦ ⟨y, rfl⟩, continuous_const⟩)
    (TopCat.ofHom ⟨fun _ ↦ ⟨⟨y, rfl⟩, trivial⟩, continuous_const⟩) rfl
  let b : R ⟶ TopPair.ofSubset (X := TopCat.of V) {y} :=
    TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
  have h : f = a ≫ b := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext x
    exact hf x
  have hR : IsZero (R.singularCohomology Z ℤ Z n) :=
    TopPair.isZero_singularCohomology_of_isZero_singularHomology R Z Z n fun j _ ↦
      R.isZero_singularHomology_of_surjective_map Z (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩) j
  rw [h, TopPair.singularCohomologyMap_comp, hR.eq_of_tgt (TopPair.singularCohomologyMap b n) 0,
    zero_comp]

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {n : ℕ}

/-- **The cohomology of a sum of maps.** -/
theorem integralPullback_eq_add (hn : 0 < n) {E₁ E₂ : Set U} (h₁ : IsClosed E₁) (h₂ : IsClosed E₂)
    (h : Disjoint E₁ E₂) {f f₁ f₂ : C(U, V)} {y : V} (hf₁ : ∀ x ∉ E₂, f x = f₁ x ∧ f₂ x = y)
    (hf₂ : ∀ x ∉ E₁, f x = f₂ x ∧ f₁ x = y) (u : integralCohomology V n) :
    integralPullback f n u = integralPullback f₁ n u + integralPullback f₂ n u := by
  have hsub : (E₁ ∪ E₂)ᶜ ⊆ E₁ᶜ := compl_subset_compl.2 subset_union_left
  let T : TopTriple.{0} := TopTriple.ofSubset (X := TopCat.of U) hsub
  let P := TopTriple.totalPair.obj T
  let Q := TopPair.ofSubset (X := TopCat.of V) {y}
  have hN : ∀ g ∈ ({f, f₁, f₂} : Set C(U, V)), ∀ x ∈ (E₁ ∪ E₂)ᶜ, g x ∈ ({y} : Set V) := by
    rintro g hg x hx
    have h1 := hf₁ x fun hx' ↦ hx (.inr hx')
    have h2 := hf₂ x fun hx' ↦ hx (.inl hx')
    rcases hg with rfl | rfl | rfl
    · exact h2.1.trans h1.2
    · exact h2.2
    · exact h1.2
  let pr (g : C(U, V)) (hg : g ∈ ({f, f₁, f₂} : Set C(U, V))) : P ⟶ Q :=
    TopPair.ofHom (TopCat.ofHom g)
      (TopCat.ofHom ⟨fun x : ((E₁ ∪ E₂)ᶜ : Set U) ↦ ⟨g x, hN g hg x x.2⟩, by fun_prop⟩) rfl
  have m0 : f ∈ ({f, f₁, f₂} : Set C(U, V)) := .inl rfl
  have m1 : f₁ ∈ ({f, f₁, f₂} : Set C(U, V)) := .inr (.inl rfl)
  have m2 : f₂ ∈ ({f, f₁, f₂} : Set C(U, V)) := .inr (.inr rfl)
  -- the part of the complement of `E₂`
  let e : TopPair.interPair (X := TopCat.of U) E₂ᶜ E₁ᶜ ⟶ P :=
    TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun x ↦ (⟨x.1.1, fun hx ↦ hx.elim x.2 x.1.2⟩ : ((E₁ ∪ E₂)ᶜ : Set U)),
        by fun_prop⟩) rfl
  have he : e ≫ TopTriple.totalToOuter.app T =
      TopPair.excisionMap (X := TopCat.of U) E₂ᶜ E₁ᶜ :=
    TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦
      (TopPair.excisionMap_fst_apply (X := TopCat.of U) E₂ᶜ E₁ᶜ x).symm))
  have hex := TopPair.isIso_singularCohomologyMap_excisionMap Z ℤ Z (X := TopCat.of U) E₂ᶜ E₁ᶜ
    (by
      rw [h₂.isOpen_compl.interior_eq, h₁.isOpen_compl.interior_eq, ← compl_inter,
        inter_comm, h.inter_eq, compl_empty]) n
  let H (g : C(U, V)) (hg : g ∈ ({f, f₁, f₂} : Set C(U, V))) :=
    TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (pr g hg) n
  -- the two restrictions of the sum
  have hinner : (H f m0 - H f₁ m1 - H f₂ m2) ≫ TopPair.singularCohomologyMap (R := Z) (k := ℤ)
      (M := Z) (TopTriple.innerToTotal.app T) n = 0 := by
    rw [Preadditive.sub_comp, Preadditive.sub_comp, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
      singularCohomologyMap_eq_zero_of_const (TopTriple.innerToTotal.app T ≫ pr f₁ m1)
        (fun x : (E₁ᶜ : Set U) ↦ (hf₂ x.1 x.2).2)]
    have h1 : TopTriple.innerToTotal.app T ≫ pr f m0 = TopTriple.innerToTotal.app T ≫ pr f₂ m2 := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext ?_))
      exact fun x : (E₁ᶜ : Set U) ↦ (hf₂ x.1 x.2).1
    rw [h1, sub_zero, sub_self]
  have houter : (H f m0 - H f₁ m1 - H f₂ m2) ≫ TopPair.singularCohomologyMap (R := Z) (k := ℤ)
      (M := Z) e n = 0 := by
    rw [Preadditive.sub_comp, Preadditive.sub_comp, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
      singularCohomologyMap_eq_zero_of_const (e ≫ pr f₂ m2)
        (fun x : (E₂ᶜ : Set U) ↦ (hf₁ x.1 x.2).2)]
    have h1 : e ≫ pr f m0 = e ≫ pr f₁ m1 := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext ?_))
      exact fun x : (E₂ᶜ : Set U) ↦ (hf₁ x.1 x.2).1
    rw [h1, sub_self, sub_zero]
  have hz : H f m0 - H f₁ m1 - H f₂ m2 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (T.singularCohomology_exact_total Z ℤ Z n) ((H f m0 - H f₁ m1 - H f₂ m2).hom v)
      (ConcreteCategory.congr_hom hinner v)
    have h0 : (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
        (TopPair.excisionMap (X := TopCat.of U) E₂ᶜ E₁ᶜ) n).hom w = 0 := by
      have hc := (congrArg (fun g ↦ TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) g n)
        he.symm).trans (TopPair.singularCohomologyMap_comp e (TopTriple.totalToOuter.app T) n)
      refine (ConcreteCategory.congr_hom hc w).trans ?_
      exact (congrArg _ hw).trans (ConcreteCategory.congr_hom houter v)
    have h1 : w = 0 := (ModuleCat.mono_iff_injective _).1 (@IsIso.mono_of_iso _ _ _ _ _ hex)
      (h0.trans (map_zero _).symm)
    rw [← hw, h1]
    exact map_zero _
  -- the class comes from the pair `(V, y)`
  have hpt : IsZero (Q.snd.singularCohomology Z ℤ Z n) :=
    isZero_singularCohomology_of_contractibleSpace Z ℤ Z (TopCat.of ({y} : Set V)) hn.ne'
  obtain ⟨v, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (Q.singularCohomology_exact_space Z ℤ Z n) u
    (ConcreteCategory.congr_hom (hpt.eq_of_tgt
      (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) Q.map n) 0) u)
  have hnat (g : C(U, V)) (hg) : integralPullback g n ((Q.singularCohomologyπ Z ℤ Z n).hom v) =
      (P.singularCohomologyπ Z ℤ Z n).hom ((H g hg).hom v) :=
    ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (pr g hg) n) v
  refine (hnat f m0).trans ?_
  rw [show H f m0 = H f₁ m1 + H f₂ m2 by rw [← sub_eq_zero, ← hz]; abel]
  refine (map_add (P.singularCohomologyπ Z ℤ Z n).hom _ _).trans ?_
  exact congrArg₂ (· + ·) (hnat f₁ m1).symm (hnat f₂ m2).symm

/-- **The degree of a sum of maps.** -/
theorem mapDegree_eq_add (hn : 0 < n) (oU : CohomologyOrientation U n)
    (oV : CohomologyOrientation V n) {E₁ E₂ : Set U} (h₁ : IsClosed E₁) (h₂ : IsClosed E₂)
    (h : Disjoint E₁ E₂) {f f₁ f₂ : C(U, V)} {y : V} (hf₁ : ∀ x ∉ E₂, f x = f₁ x ∧ f₂ x = y)
    (hf₂ : ∀ x ∉ E₁, f x = f₂ x ∧ f₁ x = y) :
    mapDegree oU oV f = mapDegree oU oV f₁ + mapDegree oU oV f₂ := by
  unfold mapDegree
  rw [integralPullback_eq_add hn h₁ h₂ h hf₁ hf₂, map_add]

end TopComb
