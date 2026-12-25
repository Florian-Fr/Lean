module

public import TopComb.ClassifyingSpaces.Circle.PolynomialCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Cohomology classes with support in a subset

For a subset `A` of a space `X` let `H^n_A(X) = H^n(X, X ∖ A)` be the singular cohomology with
support in `A`, with coefficients in a commutative ring `K`. This file collects the pullbacks, the
map `H^n_A(X) → H^n(X)` that forgets supports, the product `H^p(X) × H^r_A(X) → H^{p+r}_A(X)` and
excision along open embeddings.

* `TopComb.StageLocalization.pull`: the pullback of a continuous map;
* `TopComb.StageLocalization.SupportGroup`: classes with support in a subset;
* `TopComb.StageLocalization.supportPull`, `TopComb.StageLocalization.forget`,
  `TopComb.StageLocalization.supportCup`: pullbacks, forgetting supports, products;
* `TopComb.StageLocalization.bijective_supportPull`: excision along an open embedding;
* `TopComb.StageLocalization.pull_forget_eq_zero`: a class with support in `A` vanishes on every
  space that is mapped to the complement of `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TauCeti

namespace TopComb.StageLocalization

variable {K : Type} [CommRing K] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! ### Pullbacks -/

/-- The pullback `H^n(Y; K) → H^n(X; K)` of a continuous map. -/
abbrev pull (f : C(X, Y)) (n : ℕ) :
    CohomologyGroup K (TopCat.of Y) n →ₗ[K] CohomologyGroup K (TopCat.of X) n :=
  cohomologyMap (TopCat.ofHom f) n

/-- The pullback along a composition. -/
theorem pull_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (a : CohomologyGroup K (TopCat.of Z) n) :
    pull (g.comp f) n a = pull f n (pull g n a) :=
  cohomologyMap_comp (TopCat.ofHom f) (TopCat.ofHom g) n a

/-- The pullback along the identity. -/
theorem pull_id (n : ℕ) (a : CohomologyGroup K (TopCat.of X) n) :
    pull (ContinuousMap.id X) n a = a := cohomologyMap_id n a

/-- Homotopic maps have the same pullback. -/
theorem pull_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ)
    (a : CohomologyGroup K (TopCat.of Y) n) : pull f n a = pull g n a :=
  ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some (ModuleCat.of K K) K (ModuleCat.of K K) n) a

/-- Pullbacks preserve products. -/
theorem pull_cup (f : C(X, Y)) {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K (TopCat.of Y) p)
    (b : CohomologyGroup K (TopCat.of Y) q) :
    pull f n (cohomologyCup h a b) = cohomologyCup h (pull f p a) (pull f q b) :=
  cohomologyMap_cup (TopCat.ofHom f) h a b

/-! ### Supports -/

variable (K) in
/-- The cohomology `H^n_A(X; K) = H^n(X, X ∖ A; K)` with support in the subset `A` of `X`. -/
abbrev SupportGroup (A : Set X) (n : ℕ) : Type :=
  (TopPair.ofSubset (X := TopCat.of X) Aᶜ).singularCohomology (ModuleCat.of K K) K
    (ModuleCat.of K K) n

variable {A : Set X} {B : Set Y} {C : Set Z}

/-- A map `f` with `f⁻¹(B) ⊆ A` maps the complement of `A` to the complement of `B`. -/
theorem mapsTo_compl_of_preimage (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) :
    MapsTo (TopCat.ofHom f) (Aᶜ : Set (TopCat.of X)) (Bᶜ : Set (TopCat.of Y)) :=
  fun x hx h ↦ hx (hf x h)

/-- The map of pairs `(X, X ∖ A) → (Y, Y ∖ B)` of a continuous map `f` with `f⁻¹(B) ⊆ A`. -/
def supportMap (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) :
    TopPair.ofSubset (X := TopCat.of X) Aᶜ ⟶ TopPair.ofSubset (X := TopCat.of Y) Bᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (mapsTo_compl_of_preimage f hf)

/-- The map of the ambient spaces. -/
theorem supportMap_fst (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) :
    TopPair.Hom.fst (supportMap f hf) = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _

/-- The pullback `H^n_B(Y) → H^n_A(X)` of a continuous map `f` with `f⁻¹(B) ⊆ A`. -/
def supportPull (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) (n : ℕ) :
    SupportGroup K B n →ₗ[K] SupportGroup K A n :=
  (TopPair.singularCohomologyMap (supportMap f hf) n).hom

/-- Pullbacks of classes with support are functorial. -/
theorem supportPull_comp (g : C(Y, Z)) (hg : ∀ y, g y ∈ C → y ∈ B) (f : C(X, Y))
    (hf : ∀ x, f x ∈ B → x ∈ A) (k : C(X, Z)) (hk : ∀ x, k x ∈ C → x ∈ A)
    (h : ∀ x, g (f x) = k x) (n : ℕ) (a : SupportGroup K C n) :
    supportPull f hf n (supportPull g hg n a) = supportPull k hk n a := by
  have e : supportMap f hf ≫ supportMap g hg = supportMap k hk :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext h)
  rw [supportPull, supportPull, supportPull, ← e]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (supportMap f hf)
    (supportMap g hg) n) a).symm

/-- The map `H^n_A(X) → H^n(X)` that forgets supports. -/
def forget (A : Set X) (n : ℕ) :
    SupportGroup K A n →ₗ[K] CohomologyGroup K (TopCat.of X) n :=
  ((TopPair.ofSubset (X := TopCat.of X) Aᶜ).singularCohomologyπ (ModuleCat.of K K) K
    (ModuleCat.of K K) n).hom

/-- Forgetting supports is natural. -/
theorem forget_supportPull (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) (n : ℕ)
    (a : SupportGroup K B n) :
    forget A n (supportPull f hf n a) = pull f n (forget B n a) :=
  TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (TopCat.ofHom f) (mapsTo_compl_of_preimage f hf) n a

/-- **A class with support in** `B` **vanishes off** `B`: its pullback along a map with values in
the complement of `B` is zero. -/
theorem pull_forget_eq_zero (f : C(X, Y)) (hf : ∀ x, f x ∉ B) (n : ℕ) (a : SupportGroup K B n) :
    pull f n (forget B n a) = 0 := by
  rw [← forget_supportPull f (A := ∅) (fun x h ↦ hf x h)]
  have key : ∀ T : Set (TopCat.of X), T = univ →
      (TopPair.ofSubset T).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) n = 0 := by
    rintro _ rfl
    exact TopPair.singularCohomologyπ_ofSubset_univ _ n
  exact ConcreteCategory.congr_hom (key _ compl_empty) _

/-- The product `H^p(X) × H^r_A(X) → H^m_A(X)`, `m = p + r`. -/
def supportCup {p r m : ℕ} (h : p + r = m) (b : CohomologyGroup K (TopCat.of X) p)
    (t : SupportGroup K A r) : SupportGroup K A m :=
  (TopPair.ofSubset (X := TopCat.of X) Aᶜ).pullbackCup (ModuleCat.of K K) (𝟙 (TopCat.of X)) r p m h
    t b

/-- The product with a class with support is additive in the first factor. -/
theorem supportCup_add {p r m : ℕ} (h : p + r = m) (b b' : CohomologyGroup K (TopCat.of X) p)
    (t : SupportGroup K A r) : supportCup h (b + b') t = supportCup h b t + supportCup h b' t :=
  map_add _ b b'

/-- The product with a class with support is linear in the first factor. -/
theorem supportCup_smul {p r m : ℕ} (h : p + r = m) (c : K) (b : CohomologyGroup K (TopCat.of X) p)
    (t : SupportGroup K A r) : supportCup h (c • b) t = c • supportCup h b t :=
  map_smul _ c b

/-- Products with classes with support are natural. -/
theorem supportPull_supportCup (f : C(X, Y)) (hf : ∀ x, f x ∈ B → x ∈ A) {p r m : ℕ}
    (h : p + r = m) (b : CohomologyGroup K (TopCat.of Y) p) (t : SupportGroup K B r) :
    supportPull f hf m (supportCup h b t) = supportCup h (pull f p b) (supportPull f hf r t) :=
  (TopPair.pullbackCup_naturality (supportMap f hf) (𝟙 (TopCat.of X)) (𝟙 (TopCat.of Y))
    (TopCat.ofHom f) (supportMap_fst f hf) h t b).symm

/-- Forgetting supports in a product. -/
theorem forget_supportCup {p r m : ℕ} (h : p + r = m) (b : CohomologyGroup K (TopCat.of X) p)
    (t : SupportGroup K A r) :
    forget A m (supportCup h b t) = cohomologyCup h b (forget A r t) := by
  have e₁ := (TopPair.ofSubset (X := TopCat.of X) Aᶜ).singularCohomologyπ_singularCup K
    (λ_ (𝟙_ (ModuleCat.{0} K))).inv (ρ_ (ModuleCat.of K K)).hom p r m h
    (TopCat.singularCohomologyMap (𝟙 (TopCat.of X)) p b) t
  have e₂ : TopCat.singularCohomologyMap (𝟙 (TopCat.of X)) p b = b := cohomologyMap_id p b
  refine (congrArg (forget A m) ((TopPair.ofSubset (X := TopCat.of X) Aᶜ).pullbackCup_apply
    (M := ModuleCat.of K K) (𝟙 (TopCat.of X)) h t b)).trans (e₁.trans ?_)
  exact (congrArg (cupRight (ModuleCat.of K K) (forget A r t) p m h) e₂).trans
    (cupRight_eq_cohomologyCup h b (forget A r t))

/-! ### Excision -/

/-- **Excision along an open embedding**: for an open embedding `f : X → Y` and `A ⊆ X` with closed
image in `Y`, the pullback `H^n_{f(A)}(Y) → H^n_A(X)` is bijective. -/
theorem bijective_supportPull {f : C(X, Y)} (hf : IsOpenEmbedding f) (hB : IsClosed B)
    (hAB : ∀ x, f x ∈ B ↔ x ∈ A) (hBf : B ⊆ range f) (n : ℕ) :
    Function.Bijective (supportPull (K := K) f (fun x ↦ (hAB x).1) n) := by
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (supportMap f fun x ↦ (hAB x).1) n) := by
    have hfst : (TopPair.Hom.fst (supportMap (A := A) f fun x ↦ (hAB x).1) : X → Y) = f :=
      funext fun x ↦ ConcreteCategory.congr_hom (supportMap_fst f fun x ↦ (hAB x).1) x
    refine TopPair.isIso_singularCohomologyMap_of_open_cover _
      (Eq.mpr (congrArg IsEmbedding hfst) hf.isEmbedding) ?_
      (fun b : Bool ↦ bif b then range f else Bᶜ) ?_ ?_ ?_ n
    · rintro x ⟨y, hy⟩
      have hy' : y.1 = f x := Eq.trans hy (congrFun hfst x)
      exact ⟨⟨x, fun h ↦ y.2 (hy' ▸ (hAB x).2 h)⟩, rfl⟩
    · rintro (_ | _)
      · exact hB.isOpen_compl
      · exact hf.isOpen_range
    · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
      by_cases hy : y ∈ B
      · exact ⟨true, hBf hy⟩
      · exact ⟨false, hy⟩
    · rintro (_ | _)
      · exact Or.inl fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩
      · exact Or.inr (congrArg range hfst).ge
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end TopComb.StageLocalization
