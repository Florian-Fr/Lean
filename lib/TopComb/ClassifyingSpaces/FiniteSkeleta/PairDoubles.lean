module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.Cohomology.BorelPairs

/-!
# The relative cohomology of a pair in the cohomology ring of a double

Let `P = (Z, B)` be a pair of spaces and let `W` be homeomorphic to the double of `Z` along `B`. The
total relative cohomology `H^*(Z, B; K)` is a direct summand of the ring `H^*(W; K)`: it is the
kernel of the restriction to the bottom copy of `Z`, and this is compatible with the products with
classes of `Z`. For an invariant subset `A` of a `G`-space `X` the Borel construction of the double
of `X` along `A` is the double of `X_G` along `A_G`, so that this applies to `H_G^*(X, A; K)`.

* `TopComb.RelativeDouble.toTotal`: the map `H^*(Z, B; K) → H^*(W; K)`, with
  `TopComb.RelativeDouble.injective_toTotal`, `TopComb.RelativeDouble.exact_toTotal` and
  `TopComb.RelativeDouble.toTotal_smul`;
* `TopComb.RelativeDouble.fromTotal`: the projection `H^*(W; K) → H^*(Z, B; K)`;
* `TopComb.RelativeDouble.toTotal_map`, `TopComb.RelativeDouble.top_toTotal`: naturality, and the
  restriction to the top copy;
* `TopComb.RelativeDouble.borelDoubleHomeomorph`: the Borel construction of the double.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology
open TopComb.PairLocalization (R H rel pull)
open scoped DirectSum

namespace TopComb.RelativeDouble

/-! ### The double of a pair -/

section Pairs

variable (P : TopPair.{0})

/-- The image of the subspace of a pair. -/
abbrev rangeSet : Set P.fst := range P.map

/-- The map from a pair to the pair of the space and the image of the subspace. -/
def toRange : P ⟶ pair (rangeSet P) :=
  TopPair.ofHom (𝟙 P.fst) (TopCat.ofHom P.isEmbedding_map.toHomeomorph.toHomotopyEquiv.toFun) rfl

variable {K : Type} [CommRing K]

/-- A pair has the relative cohomology of the space and the image of the subspace. -/
theorem bijective_rel_toRange (n : ℕ) :
    Function.Bijective (rel (ModuleCat.of K K) (toRange P) n) := by
  refine (ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_of_forall_isIso (toRange P) (fun m ↦ ?_) (fun m ↦ ?_) n)
  · exact (Homeomorph.refl P.fst).toHomotopyEquiv.isIso_singularCohomologyMap _ K _ m
  · exact P.isEmbedding_map.toHomeomorph.toHomotopyEquiv.isIso_singularCohomologyMap _ K _ m

variable {P} {W : Type} [TopologicalSpace W] (j : W ≃ₜ Double (rangeSet P))

/-- The retraction of the double onto the space. -/
def retraction : TopCat.of W ⟶ P.fst := TopCat.ofHom ((fold (rangeSet P)).comp ⟨j, j.continuous⟩)

/-- The bottom copy of the space in the double. -/
def section₀ : P.fst ⟶ TopCat.of W :=
  TopCat.ofHom (ContinuousMap.comp ⟨j.symm, j.symm.continuous⟩ (bottom (rangeSet P)))

/-- The bottom copy is a section of the retraction. -/
theorem section_comp_retraction : section₀ j ≫ retraction j = 𝟙 P.fst :=
  TopCat.ext fun z ↦ congrArg (fold (rangeSet P)) (j.apply_symm_apply (bottom (rangeSet P) z))

/-- The bottom copy followed by the homeomorphism. -/
theorem section_comp_homeomorph :
    section₀ j ≫ TopCat.ofHom ⟨j, j.continuous⟩ = TopCat.ofHom (bottom (rangeSet P)) :=
  TopCat.ext fun z ↦ j.apply_symm_apply (bottom (rangeSet P) z)

/-- The map `Hⁿ(Z, B; K) → Hⁿ(W; K)` in one degree. -/
def toDegree (n : ℕ) : PairCohomology.Group K P n →ₗ[K] CohomologyGroup K (TopCat.of W) n :=
  pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n ∘ₗ
    toDouble (ModuleCat.of K K) (rangeSet P) n ∘ₗ
      (LinearEquiv.ofBijective _ (bijective_rel_toRange (K := K) P n)).symm.toLinearMap

/-- The pullback along the homeomorphism is injective. -/
theorem injective_pull_homeomorph (n : ℕ) :
    Function.Injective (pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n) :=
  ((ConcreteCategory.isIso_iff_bijective _).1
    (j.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of K K) K (ModuleCat.of K K) n)).1

/-- The map in one degree is injective. -/
theorem injective_toDegree (n : ℕ) : Function.Injective (toDegree (K := K) j n) := by
  intro x y h
  have h₁ := injective_toDouble (ModuleCat.of K K) (rangeSet P) n (injective_pull_homeomorph j n h)
  exact (LinearEquiv.ofBijective _ (bijective_rel_toRange (K := K) P n)).symm.injective h₁

/-- The image of the map in one degree consists of the classes that vanish on the bottom copy. -/
theorem exact_toDegree (n : ℕ) : Function.Exact (toDegree (K := K) j n)
    (cohomologyMap (section₀ j) n) := by
  have h (x : H (ModuleCat.of K K) (TopCat.of (Double (rangeSet P))) n) :
      cohomologyMap (section₀ j) n (pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n x) =
        toBottom (ModuleCat.of K K) (rangeSet P) n x := by
    refine (pull_pull (ModuleCat.of K K) _ _ n x).trans ?_
    rw [section_comp_homeomorph]
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      (j.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of K K) K
        (ModuleCat.of K K) n)).2 x
    obtain ⟨z, hz⟩ := (exact_toDouble (ModuleCat.of K K) (rangeSet P) n y).1 ((h y).symm.trans hx)
    refine ⟨rel (ModuleCat.of K K) (toRange P) n z, ?_⟩
    refine congrArg (pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n) (Eq.trans ?_ hz)
    exact congrArg (toDouble (ModuleCat.of K K) (rangeSet P) n)
      ((LinearEquiv.ofBijective _ (bijective_rel_toRange (K := K) P n)).symm_apply_apply z)
  · rintro ⟨y, rfl⟩
    exact (h _).trans (toBottom_toDouble _ _ n _)

/-- The map in one degree on a class of the pair of the space and the image of the subspace. -/
theorem toDegree_rel (n : ℕ) (z : R (ModuleCat.of K K) (pair (rangeSet P)) n) :
    toDegree j n (rel (ModuleCat.of K K) (toRange P) n z) = pull (ModuleCat.of K K)
      (TopCat.ofHom ⟨j, j.continuous⟩) n (toDouble (ModuleCat.of K K) (rangeSet P) n z) :=
  congrArg (fun z ↦ pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n
    (toDouble (ModuleCat.of K K) (rangeSet P) n z))
      ((LinearEquiv.ofBijective _ (bijective_rel_toRange (K := K) P n)).symm_apply_apply z)

/-- The map in one degree is compatible with the products with classes of `Z`. -/
theorem toDegree_cup {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K P.fst p)
    (x : PairCohomology.Group K P q) : toDegree j n (PairCohomology.cup h a x) =
      cohomologyCup h (cohomologyMap (retraction j) p a) (toDegree j q x) := by
  let e (n : ℕ) := LinearEquiv.ofBijective _ (bijective_rel_toRange (K := K) P n)
  obtain ⟨y, rfl⟩ := (e q).surjective x
  have h₁ : PairCohomology.cup h a (e q y) =
      e n (PairCohomology.cup (P := pair (rangeSet P)) h a y) := by
    refine (Eq.trans ?_ (TopPair.singularCup_naturality K (toRange P) _ _ _ _ _ h a y))
    refine congrArg (fun b ↦ PairCohomology.cup h b (e q y)) ?_
    exact (cohomologyMap_id (K := K) p a).symm
  have h₂ (m : ℕ) (z) : toDegree j m (e m z) = pull (ModuleCat.of K K)
      (TopCat.ofHom ⟨j, j.continuous⟩) m (toDouble (ModuleCat.of K K) (rangeSet P) m z) :=
    congrArg (fun z ↦ pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) m
      (toDouble (ModuleCat.of K K) (rangeSet P) m z)) ((e m).symm_apply_apply z)
  rw [h₁, h₂, h₂]
  refine (congrArg (pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) n)
    (toDouble_cup h a y)).trans ?_
  refine (cohomologyMap_cup (K := K) (TopCat.ofHom ⟨j, j.continuous⟩) h _ _).trans ?_
  refine congrArg (fun b ↦ cohomologyCup h b _) ?_
  exact pull_pull (ModuleCat.of K K) (TopCat.ofHom ⟨j, j.continuous⟩) _ p a

/-- **The map** `H^*(Z, B; K) → H^*(W; K)` for a pair and a space homeomorphic to its double. -/
def toTotal : PairCohomology.Total K P →ₗ[K] CohomologyRing K (TopCat.of W) :=
  DirectSum.toModule K ℕ _ fun n ↦ cohomologyOf n ∘ₗ toDegree j n

/-- The map on a homogeneous class. -/
theorem toTotal_of (n : ℕ) (x : PairCohomology.Group K P n) :
    toTotal j (PairCohomology.of n x) = cohomologyOf n (toDegree j n x) :=
  DirectSum.toModule_lof K n x

/-- The components of the map. -/
theorem toTotal_apply (x : PairCohomology.Total K P) (n : ℕ) :
    toTotal j x n = toDegree j n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    change toTotal j (PairCohomology.of m a) n = _
    rw [toTotal_of]
    by_cases h : m = n
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- **The relative cohomology embeds** in the cohomology ring of the double. -/
theorem injective_toTotal : Function.Injective (toTotal (K := K) j) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
  refine (injective_iff_map_eq_zero _).1 (injective_toDegree j n) (x n) ?_
  rw [← toTotal_apply, hx, DirectSum.zero_apply]

/-- **The image of the relative cohomology** consists of the classes that vanish on the bottom
copy. -/
theorem exact_toTotal : Function.Exact (toTotal (K := K) j) (cohomologyRingMap (section₀ j)) := by
  intro x
  constructor
  · intro hx
    refine PairCohomology.mem_range_of_components (toTotal j).toAddMonoidHom x fun n ↦ ?_
    obtain ⟨y, hy⟩ := (exact_toDegree j n (x n)).1
      ((cohomologyRingMap_apply _ _ _).symm.trans (by rw [hx, DirectSum.zero_apply]))
    exact ⟨PairCohomology.of n y, (toTotal_of j n y).trans (congrArg _ hy)⟩
  · rintro ⟨y, rfl⟩
    refine DFinsupp.ext fun n ↦ (cohomologyRingMap_apply _ _ _).trans ?_
    rw [toTotal_apply]
    exact (exact_toDegree j n _).2 ⟨_, rfl⟩

/-- **Compatibility with products**: the product with a class of `Z` becomes the product with its
pullback along the retraction. -/
theorem toTotal_smul (a : CohomologyRing K P.fst) (x : PairCohomology.Total K P) :
    toTotal j (a • x) = cohomologyRingMap (retraction j) a * toTotal j x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]
  | of q b =>
    change toTotal j (a • PairCohomology.of q b) = _ * toTotal j (PairCohomology.of q b)
    induction a using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, map_zero, zero_mul]
    | add x y hx hy => rw [add_smul, map_add, map_add, add_mul, hx, hy]
    | of p a =>
      change toTotal j (cohomologyOf p a • _) = cohomologyRingMap _ (cohomologyOf p a) * _
      rw [PairCohomology.cohomologyOf_smul_of rfl, toTotal_of, toTotal_of, cohomologyRingMap_of,
        cohomologyOf_mul rfl, toDegree_cup]

/-- The restriction to the bottom copy of a class pulled back along the retraction. -/
theorem section_retraction (a : CohomologyRing K P.fst) :
    cohomologyRingMap (section₀ j) (cohomologyRingMap (retraction j) a) = a := by
  rw [← cohomologyRingMap_comp, section_comp_retraction, cohomologyRingMap_id]

/-- The part of a class of the double that vanishes on the bottom copy. -/
theorem mem_range_toTotal (z : CohomologyRing K (TopCat.of W)) :
    z - cohomologyRingMap (retraction j) (cohomologyRingMap (section₀ j) z) ∈
      LinearMap.range (toTotal (K := K) j) :=
  (exact_toTotal j _).1 (by rw [map_sub, section_retraction, sub_self])

/-- **The projection** `H^*(W; K) → H^*(Z, B; K)` onto the direct summand. -/
def fromTotal : CohomologyRing K (TopCat.of W) →ₗ[K] PairCohomology.Total K P :=
  (LinearEquiv.ofInjective _ (injective_toTotal j)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (LinearMap.id - (cohomologyRingMap (retraction j)).toLinearMap ∘ₗ
      (cohomologyRingMap (section₀ j)).toLinearMap) (mem_range_toTotal j)

/-- The image of the projection in the cohomology of the double. -/
theorem toTotal_fromTotal (z : CohomologyRing K (TopCat.of W)) : toTotal j (fromTotal j z) =
    z - cohomologyRingMap (retraction j) (cohomologyRingMap (section₀ j) z) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (injective_toTotal (K := K) j)).apply_symm_apply
    ⟨_, mem_range_toTotal j z⟩)

/-- The projection is the identity on the relative cohomology. -/
theorem fromTotal_toTotal (x : PairCohomology.Total K P) : fromTotal j (toTotal j x) = x :=
  injective_toTotal j
    (by rw [toTotal_fromTotal, (exact_toTotal j _).2 ⟨x, rfl⟩, map_zero, sub_zero])

/-- The projection is compatible with the products with classes of `Z`. -/
theorem fromTotal_mul (a : CohomologyRing K P.fst) (z : CohomologyRing K (TopCat.of W)) :
    fromTotal j (cohomologyRingMap (retraction j) a * z) = a • fromTotal j z :=
  injective_toTotal j (by
    rw [toTotal_smul, toTotal_fromTotal, toTotal_fromTotal, map_mul, section_retraction, map_mul,
      mul_sub])

/-- The map of ambient spaces of a map of pairs carries the image of the subspace into the image of
the subspace. -/
theorem mapsTo_rangeSet {Q : TopPair.{0}} (f : Q ⟶ P) :
    MapsTo (TopPair.Hom.fst f).hom (rangeSet Q) (rangeSet P) := by
  rintro _ ⟨z, rfl⟩
  exact ⟨TopPair.Hom.snd f z, ConcreteCategory.congr_hom (TopPair.Hom.w f) z⟩

section Naturality

variable {Q : TopPair.{0}} {V : Type} [TopologicalSpace V] (i : V ≃ₜ Double (rangeSet Q))
  (f : Q ⟶ P) (φ : C(V, W))
  (hφ : ∀ v, j (φ v) = RelativeDouble.map (TopPair.Hom.fst f).hom (mapsTo_rangeSet f) (i v))

include hφ in
/-- Naturality in one degree. -/
theorem toDegree_map (n : ℕ) (x : PairCohomology.Group K P n) :
    toDegree i n (rel (ModuleCat.of K K) f n x) =
      cohomologyMap (TopCat.ofHom φ) n (toDegree j n x) := by
  obtain ⟨y, rfl⟩ := (bijective_rel_toRange (K := K) P n).2 x
  have h : f ≫ toRange P =
      toRange Q ≫ pairMap (TopPair.Hom.fst f).hom (mapsTo_rangeSet f) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ (TopPair.ofSubsetMap_fst_apply _ _ z).symm)
  rw [toDegree_rel, rel_rel, h, ← rel_rel, toDegree_rel, toDouble_rel, pull_pull]
  refine Eq.trans ?_ (pull_pull (ModuleCat.of K K) (TopCat.ofHom φ) _ n _).symm
  exact congrArg (fun g ↦ pull (ModuleCat.of K K) g n
    (toDouble (ModuleCat.of K K) (rangeSet P) n y)) (TopCat.ext fun v ↦ (hφ v).symm)

include hφ in
/-- **Naturality** of the map `H^*(Z, B; K) → H^*(W; K)` in the pair. -/
theorem toTotal_map (x : PairCohomology.Total K P) :
    toTotal i (PairCohomology.map f x) = cohomologyRingMap (TopCat.ofHom φ) (toTotal j x) := by
  refine PairCohomology.directSum_ext_apply (K := K)
    ((toTotal i).toAddMonoidHom.comp (PairCohomology.map f).toAddMonoidHom)
    ((cohomologyRingMap (K := K) (TopCat.ofHom φ)).toRingHom.toAddMonoidHom.comp
      (toTotal j).toAddMonoidHom) (fun n z ↦ ?_) x
  change toTotal i (PairCohomology.map f (PairCohomology.of n z)) =
    cohomologyRingMap (TopCat.ofHom φ) (toTotal j (PairCohomology.of n z))
  rw [PairCohomology.map_of, toTotal_of, toTotal_of, cohomologyRingMap_of,
    toDegree_map j i f φ hφ]

end Naturality

/-- The top copy of a space in its double along a subset. -/
def top {Z : Type} [TopologicalSpace Z] (B : Set Z) : C(Z, Double B) :=
  ⟨fun z ↦ ⟨(z, 1), Or.inr (Or.inl rfl)⟩, by fun_prop⟩

/-- The restriction of the class of a relative class to the top copy is its image in absolute
cohomology. -/
theorem pull_top_toDouble {Z : Type} [TopologicalSpace Z] (B : Set Z) (n : ℕ)
    (x : R (ModuleCat.of K K) (pair B) n) :
    pull (ModuleCat.of K K) (TopCat.ofHom (top B)) n (toDouble (ModuleCat.of K K) B n x) =
      PairLocalization.forget (ModuleCat.of K K) (pair B) n x := by
  let M := ModuleCat.of K K
  let w := excisionEquiv M B n x
  have h₁ : TopCat.ofHom (topUpper B) ≫ TopPair.Hom.fst (excise B) = TopCat.ofHom (top B) :=
    (congrArg (TopCat.ofHom (topUpper B) ≫ ·) (fst_excise B)).trans rfl
  have h₂ : TopCat.ofHom (topUpper B) ≫ TopPair.Hom.fst (upperMap B) = 𝟙 (TopCat.of Z) :=
    (congrArg (TopCat.ofHom (topUpper B) ≫ ·) (fst_upperMap B)).trans rfl
  have h₃ : pull M (TopPair.Hom.fst (excise B)) n (PairLocalization.forget M (doublePair B) n w) =
      pull M (TopPair.Hom.fst (upperMap B)) n (PairLocalization.forget M (pair B) n x) :=
    (PairLocalization.pull_forget (excise B) w).trans
      ((congrArg (PairLocalization.forget M _ n) (rel_excise_excisionEquiv M B n x)).trans
        (PairLocalization.pull_forget (upperMap B) x).symm)
  have h₄ : pull M (TopCat.ofHom (top B)) n (PairLocalization.forget M (doublePair B) n w) =
      pull M (TopCat.ofHom (topUpper B)) n (pull M (TopPair.Hom.fst (excise B)) n
        (PairLocalization.forget M (doublePair B) n w)) :=
    (congrArg (fun g : TopCat.of Z ⟶ (doublePair B).fst ↦
      pull M g n (PairLocalization.forget M (doublePair B) n w)) h₁.symm).trans
        (pull_pull M _ _ n _).symm
  have h₅ : pull M (TopCat.ofHom (topUpper B)) n (pull M (TopPair.Hom.fst (upperMap B)) n
      (PairLocalization.forget M (pair B) n x)) =
        pull M (𝟙 (TopCat.of Z)) n (PairLocalization.forget M (pair B) n x) :=
    (pull_pull M _ _ n _).trans (congrArg (fun g : TopCat.of Z ⟶ (pair B).fst ↦
      pull M g n (PairLocalization.forget M (pair B) n x)) h₂)
  exact (h₄.trans ((congrArg _ h₃).trans h₅)).trans
    (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := M) (k := K) (M := M)
      (TopCat.of Z) n) _)

/-- The top copy of the space in the double. -/
def topSection : P.fst ⟶ TopCat.of W :=
  TopCat.ofHom (ContinuousMap.comp ⟨j.symm, j.symm.continuous⟩ (top (rangeSet P)))

/-- **The restriction to the top copy** of the image of a relative class is its image in the
absolute cohomology. -/
theorem top_toTotal (x : PairCohomology.Total K P) :
    cohomologyRingMap (topSection j) (toTotal j x) = PairCohomology.forget K P x := by
  refine PairCohomology.directSum_ext_apply (K := K)
    ((cohomologyRingMap (K := K) (topSection j)).toRingHom.toAddMonoidHom.comp
      (toTotal j).toAddMonoidHom) (PairCohomology.forget K P).toAddMonoidHom (fun n z ↦ ?_) x
  change cohomologyRingMap (topSection j) (toTotal j (PairCohomology.of n z)) =
    PairCohomology.forget K P (PairCohomology.of n z)
  rw [toTotal_of, cohomologyRingMap_of, PairCohomology.forget_of]
  refine congrArg (cohomologyOf n) ?_
  obtain ⟨y, rfl⟩ := (bijective_rel_toRange (K := K) P n).2 z
  have h : topSection j ≫ TopCat.ofHom ⟨j, j.continuous⟩ = TopCat.ofHom (top (rangeSet P)) :=
    TopCat.ext fun z ↦ j.apply_symm_apply (top (rangeSet P) z)
  rw [toDegree_rel]
  refine (pull_pull (ModuleCat.of K K) _ _ n _).trans ?_
  rw [h, pull_top_toDouble, ← PairLocalization.pull_forget]
  exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) P.fst n) _).symm

end Pairs

/-! ### The Borel construction of a double -/

section Borel

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

/-- The action on the double is by homeomorphisms. -/
instance continuousConstSMul_double : ContinuousConstSMul G (Double (A : Set X)) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_const_smul g).comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val

/-- The retraction of the double as an equivariant map. -/
def foldMap : EquivariantMap G (Double (A : Set X)) X :=
  { fold (A : Set X) with map_smul' := fun _ _ ↦ rfl }

/-- The bottom copy as an equivariant map. -/
def bottomMap : EquivariantMap G X (Double (A : Set X)) :=
  { bottom (A : Set X) with map_smul' := fun _ _ ↦ rfl }

/-- The top copy as an equivariant map. -/
def topMap : EquivariantMap G X (Double (A : Set X)) :=
  { top (A : Set X) with map_smul' := fun _ _ ↦ rfl }

/-- A class `[e, x]` lies in `A_G` if and only if `x ∈ A`. -/
theorem borelMk_mem_rangeSet {e : universalGSpace G} {x : X} :
    borelMk G e x ∈ rangeSet (borelPair A) ↔ x ∈ A := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨e', a⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨g, -, hg⟩ := borelMk_eq_borelMk_iff.mp ((borelMap_mk _ e' a).symm.trans hz)
    have h : g • x = (a : X) := hg
    exact (A.smul_mem_iff' g).1 (h ▸ a.2)
  · exact fun h ↦ ⟨borelMk G e ⟨x, h⟩, borelMap_mk _ _ _⟩

/-- The map `EG × D → D'` from the double `D` of `X` along `A` to the double `D'` of `X_G` along
`A_G`. -/
def borelDouble : C(universalGSpace G × Double (A : Set X), Double (rangeSet (borelPair A))) where
  toFun y := ⟨(borelMk G y.1 y.2.1.1, y.2.1.2),
    y.2.2.imp id (Or.imp id fun h ↦ ⟨(borelMk_mem_rangeSet A).2 h.1, h.2⟩)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact isOpenQuotientMap_borelMk.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

/-- The map is an open quotient map. -/
theorem isOpenQuotientMap_borelDouble : IsOpenQuotientMap (borelDouble A) := by
  refine ⟨?_, (borelDouble A).continuous, ?_⟩
  · rintro ⟨⟨z, s⟩, h⟩
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective (G := G) z
    exact ⟨(e, ⟨(x, s), h.imp id (Or.imp id fun h ↦ ⟨(borelMk_mem_rangeSet A).1 h.1, h.2⟩)⟩), rfl⟩
  · have hq : IsOpenMap (Prod.map (fun y : universalGSpace G × X ↦ borelMk G y.1 y.2)
        (id : ℝ → ℝ)) := isOpenQuotientMap_borelMk.isOpenMap.prodMap .id
    have hj : IsInducing fun y : universalGSpace G × Double (A : Set X) ↦
        ((y.1, y.2.1.1), y.2.1.2) :=
      (Homeomorph.prodAssoc _ _ _).symm.isInducing.comp
        (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).isInducing
    intro W hW
    obtain ⟨O, hO, rfl⟩ := hj.isOpen_iff.1 hW
    refine isOpen_induced_iff.2 ⟨_, hq O hO, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨⟨e, x⟩, s⟩, hx, hy⟩
      have h₁ : borelMk G e x = y.1.1 := congrArg Prod.fst hy
      have h₂ : s = y.1.2 := congrArg Prod.snd hy
      refine ⟨(e, ⟨(x, s), ?_⟩), hx, Subtype.ext hy⟩
      refine y.2.imp (h₂.trans ·) (Or.imp (h₂.trans ·) fun h ↦ ⟨?_, h₂ ▸ h.2⟩)
      exact (borelMk_mem_rangeSet A).1 (h₁ ▸ h.1)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((x.1, x.2.1.1), x.2.1.2), hx, rfl⟩

/-- Two points have the same image in the double exactly if they have the same class. -/
theorem borelDouble_eq_iff {y z : universalGSpace G × Double (A : Set X)} :
    borelDouble A y = borelDouble A z ↔ borelMk G y.1 y.2 = borelMk G z.1 z.2 := by
  constructor
  · intro h
    have h₁ : borelMk G y.1 y.2.1.1 = borelMk G z.1 z.2.1.1 := congrArg (fun w ↦ w.1.1) h
    have h₂ : y.2.1.2 = z.2.1.2 := congrArg (fun w ↦ w.1.2) h
    obtain ⟨g, hg, hg'⟩ := borelMk_eq_borelMk_iff.mp h₁
    exact borelMk_eq_borelMk_iff.mpr ⟨g, hg, Subtype.ext (Prod.ext hg' h₂.symm)⟩
  · intro h
    obtain ⟨g, hg, hg'⟩ := borelMk_eq_borelMk_iff.mp h
    refine Subtype.ext (Prod.ext ?_ (congrArg (fun w ↦ w.1.2) hg').symm)
    exact borelMk_eq_borelMk_iff.mpr ⟨g, hg, congrArg (fun w ↦ w.1.1) hg'⟩

/-- The quotient map `EG × D → D_G` for the double `D`. -/
def doubleMk : C(universalGSpace G × Double (A : Set X), borelSpace G (Double (A : Set X))) :=
  ⟨fun y ↦ borelMk G y.1 y.2, isOpenQuotientMap_borelMk.continuous⟩

/-- The map `EG × D → D_G` is a quotient map. -/
theorem isQuotientMap_doubleMk : IsQuotientMap (doubleMk A) :=
  isOpenQuotientMap_borelMk.isQuotientMap

/-- The map to the double of the Borel pair is constant on classes. -/
theorem factorsThrough_doubleMk : Function.FactorsThrough (borelDouble A) (doubleMk A) :=
  fun _ _ h ↦ (borelDouble_eq_iff A).2 h

/-- The quotient map is constant on the fibres of the map to the double of the Borel pair. -/
theorem factorsThrough_borelDouble : Function.FactorsThrough (doubleMk A) (borelDouble A) :=
  fun _ _ h ↦ (borelDouble_eq_iff A).1 h

/-- The map from the Borel construction of the double to the double of the Borel pair. -/
def fromBorelDouble : C(borelSpace G (Double (A : Set X)), Double (rangeSet (borelPair A))) :=
  (isQuotientMap_doubleMk A).lift (borelDouble A) (factorsThrough_doubleMk A)

/-- The map on the class of a point. -/
theorem fromBorelDouble_mk (y : universalGSpace G × Double (A : Set X)) :
    fromBorelDouble A (doubleMk A y) = borelDouble A y :=
  DFunLike.congr_fun ((isQuotientMap_doubleMk A).lift_comp (borelDouble A)
    (factorsThrough_doubleMk A)) y

/-- The inverse map. -/
def toBorelDouble : C(Double (rangeSet (borelPair A)), borelSpace G (Double (A : Set X))) :=
  (isOpenQuotientMap_borelDouble A).isQuotientMap.lift (doubleMk A) (factorsThrough_borelDouble A)

/-- The inverse map on the image of a point. -/
theorem toBorelDouble_borelDouble (y : universalGSpace G × Double (A : Set X)) :
    toBorelDouble A (borelDouble A y) = doubleMk A y :=
  DFunLike.congr_fun
    ((isOpenQuotientMap_borelDouble A).isQuotientMap.lift_comp (doubleMk A)
      (factorsThrough_borelDouble A)) y

/-- **The Borel construction of the double** of `X` along `A` is the double of `X_G` along `A_G`. -/
def borelDoubleHomeomorph :
    borelSpace G (Double (A : Set X)) ≃ₜ Double (rangeSet (borelPair A)) where
  toFun := fromBorelDouble A
  invFun := toBorelDouble A
  left_inv z := by
    obtain ⟨y, rfl⟩ := (isQuotientMap_doubleMk A).surjective z
    exact (congrArg (toBorelDouble A) (fromBorelDouble_mk A y)).trans
      (toBorelDouble_borelDouble A y)
  right_inv z := by
    obtain ⟨y, rfl⟩ := (isOpenQuotientMap_borelDouble A).surjective z
    exact (congrArg (fromBorelDouble A) (toBorelDouble_borelDouble A y)).trans
      (fromBorelDouble_mk A y)
  continuous_toFun := (fromBorelDouble A).continuous
  continuous_invFun := (toBorelDouble A).continuous

/-- The homeomorphism on the class of a point. -/
theorem borelDoubleHomeomorph_mk (e : universalGSpace G) (d : Double (A : Set X)) :
    borelDoubleHomeomorph A (borelMk G e d) = borelDouble A (e, d) :=
  fromBorelDouble_mk A (e, d)

/-- The retraction of the double of the Borel pair is induced by the retraction of the double. -/
theorem retraction_borelDouble : retraction (P := borelPair A) (borelDoubleHomeomorph A) =
    TopCat.ofHom (borelMap (foldMap A)) := by
  refine TopCat.ext fun z ↦ ?_
  obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective (G := G) z
  refine (congrArg (fold (rangeSet (borelPair A))) (borelDoubleHomeomorph_mk A e d)).trans ?_
  exact (borelMap_mk (foldMap A) e d).symm

/-- The bottom copy in the double of the Borel pair is induced by the bottom copy. -/
theorem section_borelDouble : section₀ (P := borelPair A) (borelDoubleHomeomorph A) =
    TopCat.ofHom (borelMap (bottomMap A)) := by
  refine TopCat.ext fun z ↦ (borelDoubleHomeomorph A).injective ?_
  refine ((borelDoubleHomeomorph A).apply_symm_apply _).trans ?_
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective (G := G) z
  refine Eq.trans ?_ (congrArg (borelDoubleHomeomorph A) (borelMap_mk (bottomMap A) e x)).symm
  exact (borelDoubleHomeomorph_mk A e (bottom (A : Set X) x)).symm

/-- The top copy in the double of the Borel pair is induced by the top copy. -/
theorem topSection_borelDouble : topSection (P := borelPair A) (borelDoubleHomeomorph A) =
    TopCat.ofHom (borelMap (topMap A)) := by
  refine TopCat.ext fun z ↦ (borelDoubleHomeomorph A).injective ?_
  refine ((borelDoubleHomeomorph A).apply_symm_apply _).trans ?_
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective (G := G) z
  refine Eq.trans ?_ (congrArg (borelDoubleHomeomorph A) (borelMap_mk (topMap A) e x)).symm
  exact (borelDoubleHomeomorph_mk A e (top (A : Set X) x)).symm

end Borel

/-- The double of a space along a subset, as the double of the pair. -/
def subsetDoubleHomeomorph {Z : Type} [TopologicalSpace Z] (B : Set Z) :
    Double B ≃ₜ Double (rangeSet (pair B)) :=
  Homeomorph.setCongr (congrArg carrier (Subtype.range_coe (s := B)).symm)

/-- The retraction for the double along a subset. -/
theorem retraction_subsetDouble {Z : Type} [TopologicalSpace Z] (B : Set Z) :
    retraction (P := pair B) (subsetDoubleHomeomorph B) = TopCat.ofHom (fold B) := rfl

/-- The bottom copy for the double along a subset. -/
theorem section_subsetDouble {Z : Type} [TopologicalSpace Z] (B : Set Z) :
    section₀ (P := pair B) (subsetDoubleHomeomorph B) = TopCat.ofHom (bottom B) := rfl

/-- The top copy for the double along a subset. -/
theorem topSection_subsetDouble {Z : Type} [TopologicalSpace Z] (B : Set Z) :
    topSection (P := pair B) (subsetDoubleHomeomorph B) = TopCat.ofHom (top B) := rfl

end TopComb.RelativeDouble
