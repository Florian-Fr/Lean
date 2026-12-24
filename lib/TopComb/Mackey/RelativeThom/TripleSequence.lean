module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The exact cohomology sequence of nested subsets

Let `B ⊆ A ⊆ X` be subsets of a space. The exact cohomology sequence of the triple `(X, A, B)` is
stated for the pairs `(X, A)`, `(X, B)` and `(A, A ∩ B)` of subsets:

`⋯ → Hⁿ(X, A) → Hⁿ(X, B) → Hⁿ(A, A ∩ B) → Hⁿ⁺¹(X, A) → ⋯`.

* `TopPair.tripleRestrict`, `TopPair.excisionRestrict`, `TopPair.tripleConnecting`: the maps;
* `TopPair.exact_tripleRestrict_excisionRestrict`, `TopPair.exact_excisionRestrict_connecting`,
  `TopPair.exact_connecting_tripleRestrict`: exactness;
* `TopPair.injective_tripleRestrict`: the first map is injective if the second one is onto;
* `TopPair.bijective_ofSubsetMap`: homotopy equivalences of pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology

universe w

namespace TopPair

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K) {X : TopCat.{w}} {A B : Set X}

/-- The restriction `Hⁿ(X, A) → Hⁿ(X, B)` for `B ⊆ A`. -/
def tripleRestrict (h : B ⊆ A) (n : ℕ) :
    (ofSubset A).singularCohomology (ModuleCat.of K K) K M n →ₗ[K]
      (ofSubset B).singularCohomology (ModuleCat.of K K) K M n :=
  (TopPair.singularCohomologyMap (ofSubsetMap (𝟙 X) fun _ hx => h hx) n).hom

variable (A B) in
/-- The restriction `Hⁿ(X, B) → Hⁿ(A, A ∩ B)`. -/
def excisionRestrict (n : ℕ) :
    (ofSubset B).singularCohomology (ModuleCat.of K K) K M n →ₗ[K]
      (interPair A B).singularCohomology (ModuleCat.of K K) K M n :=
  (TopPair.singularCohomologyMap (excisionMap A B) n).hom

/-- The pair `(A, A ∩ B)` is the inner pair of the triple `(X, A, B)`. -/
def innerIso (h : B ⊆ A) : TopTriple.innerPair.obj (TopTriple.ofSubset h) ≅ interPair A B where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => ⟨⟨x.1, h x.2⟩, x.2⟩, by fun_prop⟩) rfl
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩) rfl
  hom_inv_id := TopPair.hom_ext_of_fst _ rfl
  inv_hom_id := TopPair.hom_ext_of_fst _ rfl

/-- The connecting homomorphism `Hⁿ(A, A ∩ B) → Hⁿ⁺¹(X, A)` of the triple `(X, A, B)`. -/
def tripleConnecting (h : B ⊆ A) (n : ℕ) :
    (interPair A B).singularCohomology (ModuleCat.of K K) K M n →ₗ[K]
      (ofSubset A).singularCohomology (ModuleCat.of K K) K M (n + 1) :=
  (TopPair.singularCohomologyMap (innerIso h).hom n ≫
    (TopTriple.ofSubset h).singularCohomologyδ (ModuleCat.of K K) K M n (n + 1) rfl).hom

variable (h : B ⊆ A) (n : ℕ)

theorem innerIso_inv_comp : TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
    (TopTriple.innerToTotal.app (TopTriple.ofSubset h)) n =
      TopPair.singularCohomologyMap (TopTriple.ofSubsetTotalPairIso h).hom n ≫
        ModuleCat.ofHom (excisionRestrict M A B n) ≫
          TopPair.singularCohomologyMap (innerIso h).hom n := by
  have h1 : TopTriple.innerToTotal.app (TopTriple.ofSubset h) =
      (innerIso h).hom ≫ excisionMap A B ≫ (TopTriple.ofSubsetTotalPairIso h).hom :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x =>
      (excisionMap_fst_apply (X := X) A B (show ↥A from x)).symm)
  rw [h1, singularCohomologyMap_comp, singularCohomologyMap_comp]
  rfl

theorem innerIso_inv_comp_apply
    (x : (TopTriple.totalPair.obj (TopTriple.ofSubset h)).singularCohomology (ModuleCat.of K K) K M
      n) : TopPair.singularCohomologyMap (TopTriple.innerToTotal.app (TopTriple.ofSubset h)) n x =
      TopPair.singularCohomologyMap (innerIso h).hom n (excisionRestrict M A B n
        (TopPair.singularCohomologyMap (TopTriple.ofSubsetTotalPairIso h).hom n x)) :=
  ConcreteCategory.congr_hom (innerIso_inv_comp M h n) x

theorem tripleRestrict_apply (x : (ofSubset A).singularCohomology (ModuleCat.of K K) K M n) :
    tripleRestrict M h n x =
      TopPair.singularCohomologyMap (TopTriple.ofSubsetTotalPairIso h).hom n
        (TopPair.singularCohomologyMap
          (TopTriple.totalToOuter.app (TopTriple.ofSubset h)) n x) := by
  have h1 : ofSubsetMap (𝟙 X) (fun _ hx => h hx) = (TopTriple.ofSubsetTotalPairIso h).hom ≫
      TopTriple.totalToOuter.app (TopTriple.ofSubset h) := by
    rw [TopTriple.totalToOuter_app_ofSubset]
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun y => (ofSubsetMap_fst_apply (𝟙 X) _ y).trans
      (ofSubsetMap_fst_apply (𝟙 X) (B := B) (B' := A) (fun _ hx => h hx) y).symm)
  refine (congrArg (fun f => TopPair.singularCohomologyMap f n x) h1).trans ?_
  exact ConcreteCategory.congr_hom (singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K)
    (M := M) (TopTriple.ofSubsetTotalPairIso h).hom
      (TopTriple.totalToOuter.app (TopTriple.ofSubset h)) n) x

theorem bijective_map_iso {P Q : TopPair.{w}} (e : P ≅ Q) : Function.Bijective
    (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) e.hom n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨TopPair.singularCohomologyMap e.inv n,
    fun x => ?_, fun x => ?_⟩ <;>
  · rw [← ConcreteCategory.comp_apply, ← singularCohomologyMap_comp]
    simp [singularCohomologyMap_id]

/-- Exactness of `Hⁿ(X, A) → Hⁿ(X, B) → Hⁿ(A, A ∩ B)`. -/
theorem exact_tripleRestrict_excisionRestrict :
    Function.Exact (tripleRestrict M h n) (excisionRestrict M A B n) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopTriple.ofSubset h).singularCohomology_exact_total (ModuleCat.of K K) K M n)
  have h1 := bijective_map_iso M n (TopTriple.ofSubsetTotalPairIso h)
  intro y
  obtain ⟨y, rfl⟩ := h1.2 y
  have h2 : excisionRestrict M A B n (TopPair.singularCohomologyMap
      (TopTriple.ofSubsetTotalPairIso h).hom n y) = 0 ↔
      TopPair.singularCohomologyMap (TopTriple.innerToTotal.app (TopTriple.ofSubset h)) n y =
        0 := by
    rw [innerIso_inv_comp_apply]
    exact ((injective_iff_map_eq_zero' (TopPair.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := M) (innerIso h).hom n).hom).1 (bijective_map_iso M n (innerIso h)).1 _).symm
  refine h2.trans ((hex y).trans ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, h1.1 ?_⟩⟩)
  · exact (tripleRestrict_apply M h n x).trans (congrArg _ hx)
  · exact (tripleRestrict_apply M h n x).symm.trans hx

/-- Exactness of `Hⁿ(X, B) → Hⁿ(A, A ∩ B) → Hⁿ⁺¹(X, A)`. -/
theorem exact_excisionRestrict_connecting :
    Function.Exact (excisionRestrict M A B n) (tripleConnecting M h n) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopTriple.ofSubset h).singularCohomology_exact_inner (ModuleCat.of K K) K M n (n + 1))
  have h1 := bijective_map_iso M n (TopTriple.ofSubsetTotalPairIso h)
  intro y
  refine (hex (TopPair.singularCohomologyMap (innerIso h).hom n y)).trans
    ⟨fun ⟨x, hx⟩ => ⟨TopPair.singularCohomologyMap (TopTriple.ofSubsetTotalPairIso h).hom n x,
      (bijective_map_iso M n (innerIso h)).1 ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · exact (innerIso_inv_comp_apply M h n x).symm.trans hx
  · obtain ⟨x, rfl⟩ := h1.2 x
    exact ⟨x, (innerIso_inv_comp_apply M h n x).trans (congrArg _ hx)⟩

/-- Exactness of `Hⁿ(A, A ∩ B) → Hⁿ⁺¹(X, A) → Hⁿ⁺¹(X, B)`. -/
theorem exact_connecting_tripleRestrict :
    Function.Exact (tripleConnecting M h n) (tripleRestrict M h (n + 1)) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopTriple.ofSubset h).singularCohomology_exact_outer (ModuleCat.of K K) K M n (n + 1))
  intro y
  have h1 := bijective_map_iso M (n + 1) (TopTriple.ofSubsetTotalPairIso h)
  rw [tripleRestrict_apply]
  refine ((injective_iff_map_eq_zero' (TopPair.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := M) (TopTriple.ofSubsetTotalPairIso h).hom (n + 1)).hom).1 h1.1 _).trans
        ((hex y).trans ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩)
  obtain ⟨x, rfl⟩ := (bijective_map_iso M n (innerIso h)).2 x
  exact ⟨x, hx⟩

theorem injective_homologyMap_zero {L L' : CochainComplex (ModuleCat.{w} K) ℕ} (f : L ⟶ L')
    [Mono f] : Function.Injective (HomologicalComplex.homologyMap f 0) := by
  have h1 : HomologicalComplex.cyclesMap f 0 ≫ L'.homologyπ 0 =
      L.homologyπ 0 ≫ HomologicalComplex.homologyMap f 0 :=
    (HomologicalComplex.homologyπ_naturality f 0).symm
  have : Mono (HomologicalComplex.homologyMap f 0) := by
    have h2 : IsIso (L'.homologyπ 0) := (CochainComplex.isoHomologyπ₀ L').isIso_hom
    have h3 : IsIso (L.homologyπ 0) := (CochainComplex.isoHomologyπ₀ L).isIso_hom
    have h4 : HomologicalComplex.homologyMap f 0 =
        inv (L.homologyπ 0) ≫ HomologicalComplex.cyclesMap f 0 ≫ L'.homologyπ 0 := by
      rw [h1, IsIso.inv_hom_id_assoc]
    rw [h4]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- If the restrictions `Hᵐ(X, B) → Hᵐ(A, A ∩ B)` are onto, then `Hⁿ(X, A) → Hⁿ(X, B)` is
injective. -/
theorem injective_tripleRestrict (hr : ∀ m, Function.Surjective (excisionRestrict M A B m)) :
    Function.Injective (tripleRestrict M h n) := by
  cases n with
  | zero =>
    have h1 := bijective_map_iso M 0 (TopTriple.ofSubsetTotalPairIso h)
    have hS := (TopTriple.ofSubset h).shortExact_singularCochainComplexShortComplex
      (ModuleCat.of K K) K M
    have := hS.mono_f
    have h2 := injective_homologyMap_zero
      ((TopTriple.ofSubset h).singularCochainComplexShortComplex (ModuleCat.of K K) K M).f
    intro x y hxy
    rw [tripleRestrict_apply, tripleRestrict_apply] at hxy
    exact h2 (h1.1 hxy)
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact_connecting_tripleRestrict M h n x).1 hx
    exact (exact_excisionRestrict_connecting M h n y).2 (hr n y)

/-- Homotopy equivalences of pairs induce isomorphisms. -/
theorem bijective_ofSubsetMap {Y : TopCat.{w}} {S : Set X} {T : Set Y} (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T S)
    (F : (f ≫ g).hom.Homotopy (𝟙 X : X ⟶ X).hom) (hF : ∀ τ x, x ∈ S → F (τ, x) ∈ S)
    (F' : (g ≫ f).hom.Homotopy (𝟙 Y : Y ⟶ Y).hom) (hF' : ∀ τ x, x ∈ T → F' (τ, x) ∈ T) (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (ofSubsetMap f hf) n) := by
  have h1 := (ofSubsetHomotopy F hF).congr_singularCohomologyMap (ModuleCat.of K K) K M n
  have h2 := (ofSubsetHomotopy F' hF').congr_singularCohomologyMap (ModuleCat.of K K) K M n
  have h1' := h1.trans ((congrArg (fun f => TopPair.singularCohomologyMap (R := ModuleCat.of K K)
    (k := K) (M := M) f n) (ofSubsetMap_id _)).trans (singularCohomologyMap_id _ n))
  have h2' := h2.trans ((congrArg (fun f => TopPair.singularCohomologyMap (R := ModuleCat.of K K)
    (k := K) (M := M) f n) (ofSubsetMap_id _)).trans (singularCohomologyMap_id _ n))
  have h1'' := (singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K) (M := M)
    (ofSubsetMap f hf) (ofSubsetMap g hg) n).symm.trans ((congrArg (fun f =>
      TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) f n)
        (ofSubsetMap_comp f g hf hg (hg.comp hf)).symm).trans h1')
  have h2'' := (singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K) (M := M)
    (ofSubsetMap g hg) (ofSubsetMap f hf) n).symm.trans ((congrArg (fun f =>
      TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) f n)
        (ofSubsetMap_comp g f hg hf (hf.comp hg)).symm).trans h2')
  exact Function.bijective_iff_has_inverse.2 ⟨TopPair.singularCohomologyMap (ofSubsetMap g hg) n,
    fun x => ConcreteCategory.congr_hom h2'' x, fun x => ConcreteCategory.congr_hom h1'' x⟩

end TopPair
