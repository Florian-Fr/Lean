module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# The singular homology of pairs over a field, with linear maps

For a field `k`, a space `X` and a subset `A` we write `Hₙ(X, A; k)` as a vector space
(`TopComb.PairHomology.Rel`) and the induced maps as linear maps:

* `TopComb.PairHomology.map`: the map induced by a map of pairs, with
  `map_map`, `map_eq_of_homotopy`, `bijective_map_of_excision`;
* `TopComb.PairHomology.boundary`: the connecting map `Hₙ₊₁(X, A) → Hₙ(A)`, with
  `boundary_map` (naturality) and `exists_ofAbs_eq` (exactness);
* `TopComb.PairHomology.coeffMap`: the change of coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti Set

namespace TopComb.PairHomology

variable (k : Type) [Field k]

/-- The relative homology `Hₙ(X, A; k)`. -/
abbrev Rel (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : ModuleCat.{0} k :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularHomology (𝟙_ (ModuleCat.{0} k)) n

/-- The homology `Hₙ(X; k)`. -/
abbrev Abs (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} k :=
  ((singularChains k).obj (TopCat.of X)).homology n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {D : Set Z}

/-- A map of pairs, as a morphism. -/
def pairMap (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) :
    TopPair.ofSubset (X := TopCat.of X) A ⟶ TopPair.ofSubset (X := TopCat.of Y) B :=
  TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom f) h

/-- The map of subspaces which underlies a map of pairs. -/
def restrict (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) : C(A, B) :=
  ⟨fun x ↦ ⟨f x, h x x.2⟩, by fun_prop⟩

theorem fst_pairMap (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.fst (pairMap f h) = TopCat.ofHom f :=
  TopPair.ofSubsetMap_fst _ _

theorem snd_pairMap (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.snd (pairMap f h) = TopCat.ofHom (restrict f h) := by
  ext x
  exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom f) h x)

theorem pairMap_comp (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) (g : C(Y, Z)) (h' : ∀ y ∈ B, g y ∈ D) :
    pairMap (g.comp f) (fun x hx ↦ h' _ (h x hx)) = pairMap f h ≫ pairMap g h' :=
  TopPair.ofSubsetMap_comp (X := TopCat.of X) (Y := TopCat.of Y) (Z := TopCat.of Z)
    (TopCat.ofHom f) (TopCat.ofHom g) h h' _

theorem pairMap_id (h : ∀ x ∈ A, ContinuousMap.id X x ∈ A) :
    pairMap (ContinuousMap.id X) h = 𝟙 (TopPair.ofSubset (X := TopCat.of X) A) :=
  TopPair.ofSubsetMap_id (X := TopCat.of X) h

/-- The linear map `Hₙ(X, A; k) → Hₙ(Y, B; k)` induced by a map of pairs. -/
def map (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) (n : ℕ) : Rel k X A n →ₗ[k] Rel k Y B n :=
  (TopPair.singularHomologyMap (pairMap f h) (𝟙_ (ModuleCat.{0} k)) n).hom

theorem map_map {f : C(X, Y)} (h : ∀ x ∈ A, f x ∈ B) {g : C(Y, Z)} (h' : ∀ y ∈ B, g y ∈ D)
    {n : ℕ} (x : Rel k X A n) :
    map k g h' n (map k f h n x) = map k (g.comp f) (fun x hx ↦ h' _ (h x hx)) n x := by
  have h1 := TopPair.singularHomologyMap_comp (pairMap f h) (𝟙_ (ModuleCat.{0} k)) (pairMap g h') n
  rw [← pairMap_comp] at h1
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x).symm

theorem map_congr {f g : C(X, Y)} (hfg : f = g) (h : ∀ x ∈ A, f x ∈ B) {n : ℕ}
    (x : Rel k X A n) : map k f h n x = map k g (hfg ▸ h) n x := by
  subst hfg
  rfl

theorem map_id {f : C(X, X)} (hf : ∀ x, f x = x) (h : ∀ x ∈ A, f x ∈ A) {n : ℕ}
    (x : Rel k X A n) : map k f h n x = x := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext hf
  rw [map, pairMap_id, TopPair.singularHomologyMap_id]
  rfl

/-- Homotopic maps of pairs induce the same map. -/
theorem map_eq_of_homotopy {f g : C(X, Y)} (h : ∀ x ∈ A, f x ∈ B) (h' : ∀ x ∈ A, g x ∈ B)
    (H : f.Homotopy g) (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) (n : ℕ) :
    map k f h n = map k g h' n := by
  have h1 : TopPair.Homotopy (pairMap f h) (pairMap g h') :=
    TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of Y) (g₀ := TopCat.ofHom f)
      (g₁ := TopCat.ofHom g) H hH
  exact congrArg ModuleCat.Hom.hom (h1.congr_singularHomologyMap (𝟙_ (ModuleCat.{0} k)) n)

/-- **Excision**: for an open set `U` and a closed set `K ⊆ U`, the inclusion of `(U, U ∖ K)` into
`(X, X ∖ K)` induces isomorphisms. -/
theorem bijective_map_of_excision {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (n : ℕ) : Function.Bijective (map k (A := (Subtype.val ⁻¹' Kᶜ : Set U)) (B := Kᶜ)
      (ContinuousMap.subtypeVal U) (fun _ h ↦ h) n) := by
  have h := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (X := TopCat.of X)
    (𝟙_ (ModuleCat.{0} k)) hU hK hKU n
  have h1 : TopPair.excisionMap (X := TopCat.of X) U Kᶜ =
      pairMap (A := (Subtype.val ⁻¹' Kᶜ : Set U)) (B := Kᶜ) (ContinuousMap.subtypeVal U)
        (fun _ h ↦ h) := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [fst_pairMap (A := (Subtype.val ⁻¹' Kᶜ : Set U)) (B := Kᶜ) (ContinuousMap.subtypeVal U)
      (fun _ h ↦ h)]
    ext x
    exact TopPair.excisionMap_fst_apply (X := TopCat.of X) U Kᶜ x
  rw [h1] at h
  exact ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap _ _ n)

/-- A homeomorphism of pairs induces isomorphisms. -/
theorem bijective_map_homeomorph (e : X ≃ₜ Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) :
    Function.Bijective (map k (e : C(X, Y)) (fun x hx ↦ (h x).1 hx) n) := by
  have h' : ∀ y ∈ B, (e.symm : C(Y, X)) y ∈ A := fun y hy ↦ (h _).2 (by simpa using hy)
  refine Function.bijective_iff_has_inverse.2 ⟨map k (e.symm : C(Y, X)) h' n, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [map_map]
    exact map_id k (fun x ↦ e.symm_apply_apply x) _ x
  · rw [map_map]
    exact map_id k (fun x ↦ e.apply_symm_apply x) _ x

/-- The connecting map `Hₙ₊₁(X, A; k) → Hₙ(A; k)`. -/
def boundary (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Rel k X A (n + 1) →ₗ[k] Abs k A n :=
  ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ (𝟙_ (ModuleCat.{0} k)) (n + 1) n
    rfl).hom

/-- The connecting maps are natural. -/
theorem boundary_map (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) (n : ℕ) (x : Rel k X A (n + 1)) :
    boundary k Y B n (map k f h (n + 1) x) =
      ContinuousMap.singularHomologyMap k n (restrict f h)
        (boundary k X A n x) := by
  have h1 := TopPair.singularHomologyδ_naturality (pairMap f h)
    (R := 𝟙_ (ModuleCat.{0} k)) (n + 1) n rfl
  rw [snd_pairMap] at h1
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x).symm

/-- The map `Hₙ(X; k) → Hₙ(X, A; k)`. -/
def ofAbs (A : Set X) (n : ℕ) : Abs k X n →ₗ[k] Rel k X A n :=
  ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ (𝟙_ (ModuleCat.{0} k)) n).hom

theorem map_ofAbs (f : C(X, Y)) (h : ∀ x ∈ A, f x ∈ B) (n : ℕ) (x : Abs k X n) :
    map k f h n (ofAbs k A n x) = ofAbs k B n (ContinuousMap.singularHomologyMap k n f x) := by
  have h1 := TopPair.singularHomologyπ_naturality (pairMap f h)
    (𝟙_ (ModuleCat.{0} k)) n
  rw [fst_pairMap] at h1
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x).symm

/-- Exactness: a class in `Hₙ₊₁(X, A)` with boundary zero comes from `Hₙ₊₁(X)`. -/
theorem exists_ofAbs_eq (n : ℕ) (x : Rel k X A (n + 1)) (hx : boundary k X A n x = 0) :
    ∃ y, ofAbs k A (n + 1) y = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_relative
      (𝟙_ (ModuleCat.{0} k)) (n + 1) n) x hx

/-- Exactness: classes which come from `Hₙ(A)` are zero in `Hₙ(X, A)`. -/
theorem ofAbs_singularHomologyMap_subtypeVal (n : ℕ) (x : Abs k A n) :
    ofAbs k A n (ContinuousMap.singularHomologyMap k n (ContinuousMap.subtypeVal A) x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((TopPair.ofSubset (X := TopCat.of X) A).homologyMap_comp_singularHomologyπ
      (𝟙_ (ModuleCat.{0} k)) n)) x

/-- If `Hₙ₊₁(A) → Hₙ₊₁(X)` is surjective, then `Hₙ₊₁(X, A) → Hₙ(A)` is injective. -/
theorem injective_boundary (n : ℕ) (h : Function.Surjective
    (ContinuousMap.singularHomologyMap k (n + 1) (ContinuousMap.subtypeVal A))) :
    Function.Injective (boundary k X A n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := exists_ofAbs_eq k n x hx
  obtain ⟨z, rfl⟩ := h y
  exact ofAbs_singularHomologyMap_subtypeVal k _ z

end TopComb.PairHomology
