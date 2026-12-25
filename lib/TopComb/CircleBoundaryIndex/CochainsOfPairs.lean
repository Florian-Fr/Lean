module

public import TopComb.FramedManifolds.IntegralModel
public import TopComb.FramedManifolds.Index

@[expose] public section

/-!
# Cochains of pairs of spaces

A class of `Hⁿ(X, A; M)` is represented by functions `φ` on the singular `n`-simplices of `X` that
are cocycles and vanish on the simplices of `A`.

* `TopComb.SimplexCochains.RelRepresents`: the relation between functions and classes, with the
  existence of classes and of functions, sums, multiples and pull-backs;
* `TopComb.SimplexCochains.RelRepresents.eq_zero_iff`: the class is zero if and only if `φ` is the
  coboundary of a function that vanishes on the simplices of `A`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb.SimplexCochains

variable {k : Type} [CommRing k] {M N : ModuleCat.{0} k} {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
  {n : ℕ}

local notation "𝕜" => ModuleCat.of k k

/-- The inclusion of a subspace. -/
abbrev inclusionOf (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A cochain vanishes on the simplices of a subspace. -/
def VanishesOn (A : Set X) {C : Type} [AddCommGroup C] (φ : Sing X n → C) : Prop :=
  ∀ σ : Sing (TopCat.of A) n, φ (push (inclusionOf A) σ) = 0

/-- The values of a cochain of the pair `(X, A)` on the simplices of `X`. -/
def relValues (A : Set X) (n : ℕ)
    (x : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n) : Sing X n → M :=
  cochainValuesEquiv k M (TopCat.toSSet.obj X) n
    (((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).f.f n x)

theorem relValues_add (x y : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n) :
    relValues A n (x + y) = relValues A n x + relValues A n y := by
  unfold relValues
  rw [map_add]
  exact map_add _ _ _

theorem relValues_smul (a : k) (x : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n) :
    relValues A n (a • x) = a • relValues A n x := by
  unfold relValues
  rw [map_smul]
  refine funext fun σ ↦ ?_
  exact (cochainValuesEquiv_apply k M _ n _ σ).trans
    (congrArg (a • ·) (cochainValuesEquiv_apply k M _ n _ σ).symm)

theorem shortExact_eval (A : Set X) (n : ℕ) :
    (((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).map
      (HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.up ℕ) n)).ShortExact :=
  ((TopPair.ofSubset A).shortExact_singularCochainComplexShortComplex 𝕜 k M).map_of_exact _

theorem relValues_injective : Function.Injective (relValues (k := k) (M := M) A n) := by
  intro x y h
  exact (shortExact_eval A n).moduleCat_injective_f ((cochainValuesEquiv k M _ n).injective h)

theorem relValues_d (x : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n) :
    relValues A (n + 1) (((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).d n (n + 1) x) =
      coboundary (relValues A n x) := by
  have h := ConcreteCategory.congr_hom
    (((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).f.comm n (n + 1)) x
  exact (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1)) h.symm).trans (values_d _)

theorem values_restrict (ψ : (X.singularCochainComplex 𝕜 k M).X n) (σ : Sing (TopCat.of A) n) :
    cochainValuesEquiv k M (TopCat.toSSet.obj (TopCat.of A)) n
        (((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).g.f n ψ) σ =
      cochainValuesEquiv k M (TopCat.toSSet.obj X) n ψ (push (inclusionOf A) σ) :=
  cochainValuesEquiv_chainComplexMap k M _ (TopCat.toSSet.map (inclusionOf A)) n ψ σ

theorem vanishesOn_relValues (x : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n) :
    VanishesOn A (relValues A n x) := by
  intro σ
  refine (values_restrict _ σ).symm.trans ?_
  have h := ConcreteCategory.congr_hom
    (((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).map
      (HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.up ℕ) n)).zero x
  exact (congrArg (fun z ↦ cochainValuesEquiv k M (TopCat.toSSet.obj (TopCat.of A)) n z σ) h).trans
    (congrFun (map_zero (cochainValuesEquiv k M (TopCat.toSSet.obj (TopCat.of A)) n)) σ)

theorem VanishesOn.exists_relValues {φ : Sing X n → M} (h : VanishesOn A φ) :
    ∃ x : ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).X n, relValues A n x = φ := by
  obtain ⟨ψ, rfl⟩ := (cochainValuesEquiv k M (TopCat.toSSet.obj X) n).surjective φ
  have h1 : ((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).g.f n ψ = 0 := by
    refine (cochainValuesEquiv k M (TopCat.toSSet.obj (TopCat.of A)) n).injective ?_
    exact (funext fun σ ↦ (values_restrict ψ σ).trans (h σ)).trans (map_zero _).symm
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (shortExact_eval (M := M) A n).exact ψ h1
  exact ⟨x, congrArg _ hx⟩

theorem relValues_pull (f : X ⟶ Y) (hf : MapsTo f A B)
    (x : ((TopPair.ofSubset B).singularCochainComplex 𝕜 k M).X n) :
    relValues A n ((TopPair.singularCochainComplexMap (R := 𝕜) (k := k) (M := M)
      (TopPair.ofSubsetMap f hf)).f n x) = fun σ ↦ relValues B n x (push f σ) := by
  have h := congrArg (fun F ↦ HomologicalComplex.Hom.f F n)
    (TopPair.singularCochainComplexShortComplexMap (R := 𝕜) (k := k) (M := M)
      (TopPair.ofSubsetMap f hf)).comm₁₂
  have h1 := ConcreteCategory.congr_hom h x
  rw [TopPair.singularCochainComplexShortComplexMap_τ₁,
    TopPair.singularCochainComplexShortComplexMap_τ₂, TopPair.ofSubsetMap_fst] at h1
  refine (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n) h1).trans ?_
  exact funext fun σ ↦ cochainValuesEquiv_chainComplexMap k M _ (TopCat.toSSet.map f) n _ σ

/-- The function `φ` is a cocycle of the class `x` of the pair `(X, A)`. -/
def RelRepresents (φ : Sing X n → M) (x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n) : Prop :=
  ∃ z, ((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).homologyπ n z = x ∧
    relValues A n (((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).iCycles n z) = φ

theorem exists_relRepresents (x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n) :
    ∃ φ, RelRepresents φ x := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  exact ⟨_, z, rfl, rfl⟩

theorem RelRepresents.vanishesOn {φ : Sing X n → M}
    {x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n} (h : RelRepresents φ x) :
    VanishesOn A φ := by
  obtain ⟨z, -, rfl⟩ := h
  exact vanishesOn_relValues _

theorem RelRepresents.isCocycle {φ : Sing X n → M}
    {x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n} (h : RelRepresents φ x) :
    IsCocycle φ := by
  obtain ⟨z, -, rfl⟩ := h
  refine congrFun ((relValues_d _).symm.trans ?_)
  have h1 := ConcreteCategory.congr_hom
    (((TopPair.ofSubset A).singularCochainComplex 𝕜 k M).iCycles_d n (n + 1)) z
  refine (congrArg (relValues A (n + 1)) h1).trans ?_
  refine (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1)) (map_zero _)).trans ?_
  exact map_zero (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1))

theorem IsCocycle.exists_relRepresents {φ : Sing X n → M} (h : IsCocycle φ) (hA : VanishesOn A φ) :
    ∃ x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n, RelRepresents φ x := by
  obtain ⟨ψ, rfl⟩ := hA.exists_relValues (k := k)
  let L := (TopPair.ofSubset A).singularCochainComplex 𝕜 k M
  have h0 : L.d n (n + 1) ψ = 0 := by
    refine relValues_injective ((relValues_d ψ).trans ((funext h).trans ?_))
    refine ((congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1))
      (map_zero _)).trans ?_).symm
    exact map_zero (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1))
  exact ⟨_, L.moduleCatCyclesMk ψ (n + 1) (by simp) h0, rfl,
    congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk L n ψ (n + 1) (by simp) h0)⟩

theorem RelRepresents.eq_zero_iff {φ : Sing X (n + 1) → M}
    {x : (TopPair.ofSubset A).singularCohomology 𝕜 k M (n + 1)} (h : RelRepresents φ x) :
    x = 0 ↔ ∃ ψ : Sing X n → M, VanishesOn A ψ ∧ coboundary ψ = φ := by
  obtain ⟨z, rfl, rfl⟩ := h
  let L := (TopPair.ofSubset A).singularCochainComplex 𝕜 k M
  refine (L.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z).trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    refine ⟨relValues A n y, vanishesOn_relValues y, ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
    exact (relValues_d y).symm
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨y, rfl⟩ := hψ.exists_relValues (k := k)
    refine ⟨y, (L.moduleCat_iCycles_injective _) ?_⟩
    refine (L.moduleCat_iCycles_toCycles_apply (n + 1) n y).trans ?_
    exact relValues_injective ((relValues_d y).trans h)

theorem RelRepresents.add {φ ψ : Sing X n → M}
    {x y : (TopPair.ofSubset A).singularCohomology 𝕜 k M n} (h : RelRepresents φ x)
    (h' : RelRepresents ψ y) : RelRepresents (φ + ψ) (x + y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨z + w, map_add _ _ _, (congrArg (relValues A n) (map_add _ z w)).trans (relValues_add _ _)⟩

theorem RelRepresents.smul (a : k) {φ : Sing X n → M}
    {x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n} (h : RelRepresents φ x) :
    RelRepresents (a • φ) (a • x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨a • z, map_smul _ _ _, (congrArg (relValues A n) (map_smul _ a z)).trans
    (relValues_smul _ _)⟩

theorem RelRepresents.push {φ : Sing Y n → M}
    {x : (TopPair.ofSubset B).singularCohomology 𝕜 k M n} (h : RelRepresents φ x) (f : X ⟶ Y)
    (hf : MapsTo f A B) : RelRepresents (fun σ ↦ φ (push f σ))
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hf) n x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  let F := TopPair.singularCochainComplexMap (R := 𝕜) (k := k) (M := M) (TopPair.ofSubsetMap f hf)
  refine ⟨HomologicalComplex.cyclesMap F n z, (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality F n) z).symm, ?_⟩
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F n) z
  refine (congrArg (relValues A n) h1).trans ?_
  exact relValues_pull f hf _

/-- A function represents a class of `(X, A)` and its image in the cohomology of `X`. -/
theorem RelRepresents.represents {φ : Sing X n → M}
    {x : (TopPair.ofSubset A).singularCohomology 𝕜 k M n} (h : RelRepresents φ x) :
    Represents φ ((TopPair.ofSubset A).singularCohomologyπ 𝕜 k M n x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  let F := ((TopPair.ofSubset A).singularCochainComplexShortComplex 𝕜 k M).f
  refine ⟨HomologicalComplex.cyclesMap F n z, (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality F n) z).symm, ?_⟩
  exact congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n)
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F n) z)

end TopComb.SimplexCochains
