module

public import TopComb.BorelGeneralGroups.ExcisiveCriteria
public import TopComb.BorelGeneralGroups.ExcisiveProducts
public import TopComb.BorelGeneralGroups.Maps
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule

/-!
# Products in the relative Borel cohomology of a topological group

Let `G` be a topological group, `X` a `G`-space, `k` a commutative ring, and let `A`, `B ⊆ D` be
invariant subsets of `X`. If the pair `A_G`, `B_G` of subspaces of `X_G` is excisive for `D_G`
(`TopComb.JoinBorel.IsExcisive`; for `D = A ∪ B` this says that `(X_G; A_G, B_G)` is an excisive
triad), there is a relative cup product

`Hᵖ_G(X, A; k) × H^q_G(X, B; k) → H^{p+q}_G(X, D; k)`.

This is T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.5) and (1.7).

* `TopComb.JoinBorel.relativeCup`: the product;
* `TopComb.JoinBorel.relativeCup_change`: naturality in maps along homomorphisms of groups, in
  particular in equivariant maps and for the restriction to subgroups;
* `TopComb.JoinBorel.forget_relativeCup`: the image in `H*_G(X)` is the cup product;
* `TopComb.JoinBorel.rel_relativeCup`: the image in `H*_G(X, B)` is the product of an absolute and a
  relative class;
* `TopComb.JoinBorel.relativeCup_assoc`, `TopComb.JoinBorel.relativeCup_comm`: associativity and
  graded commutativity;
* `TopComb.JoinBorel.relativeCup_cup_left`, `TopComb.JoinBorel.relativeCup_cup_right`: linearity
  over `H*_G(X)`;
* `TopComb.JoinBorel.isExcisive_of_le`, `TopComb.JoinBorel.isExcisive_of_isOpen`: the condition
  holds if `A ⊆ B = D`, and if `A` and `B` are open in `D = A ∪ B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]

/-- The subspace `A_G` of `X_G`. -/
abbrev subspaceRange (A : SubMulAction G X) : Set (of (Space G X)) := range (incl A)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The subspace `A_G ⊆ X_G` depends monotonically on `A`. -/
theorem subspaceRange_mono {A B : SubMulAction G X} (h : A ≤ B) :
    subspaceRange A ⊆ subspaceRange B := by
  intro z hz
  induction z using Quotient.inductionOn with | _ z
  exact (mk_mem_range_incl B z).2 (h ((mk_mem_range_incl A z).1 hz))

variable (k) in
/-- **Excisive triads** for Borel cohomology with coefficients in `k`: the invariant subsets `A` and
`B` lie in `D`, and the sum of the singular chains of `A_G` and of `B_G` computes the relative
homology of `(X_G, D_G)`. -/
def IsExcisive (A B D : SubMulAction G X) : Prop :=
  IsExcisiveFamily (ModuleCat.of k k) ![subspaceRange A, subspaceRange B] (subspaceRange D)

variable (k) in
/-- The condition on three invariant subsets that is used for associativity: the sum of the singular
chains of `A_G`, `B_G` and `C_G` computes the relative homology of `(X_G, D_G)`. -/
def IsExcisiveTriple (A B C D : SubMulAction G X) : Prop :=
  IsExcisiveFamily (ModuleCat.of k k) ![subspaceRange A, subspaceRange B, subspaceRange C]
    (subspaceRange D)

section Criteria

variable {A B D : SubMulAction G X}

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The condition is symmetric. -/
theorem IsExcisive.symm (h : IsExcisive k A B D) : IsExcisive k B A D :=
  IsExcisiveFamily.pair_symm h

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- For `A ⊆ B` the pair `A`, `B` is excisive for `B`. In particular this holds for `A = B`. -/
theorem isExcisive_of_le (h : A ≤ B) : IsExcisive k A B B :=
  (isExcisiveFamily_single (ModuleCat.of k k) (subspaceRange B)).reindex _ ![1]
    (Fin.forall_fin_one.2 Subset.rfl) ![0, 0]
    (Fin.forall_fin_two.2 ⟨subspaceRange_mono h, Subset.rfl⟩)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- For `A ⊆ B` the pair `B`, `A` is excisive for `B`. -/
theorem isExcisive_of_ge (h : A ≤ B) : IsExcisive k B A B := (isExcisive_of_le h).symm

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
variable (k A) in
/-- The triple `A`, `A`, `A` is excisive for `A`. -/
theorem isExcisiveTriple_self : IsExcisiveTriple k A A A A :=
  (isExcisiveFamily_single (ModuleCat.of k k) (subspaceRange A)).reindex _ ![0]
    (Fin.forall_fin_one.2 Subset.rfl) ![0, 0, 0]
    fun i ↦ by fin_cases i <;> exact Subset.rfl

end Criteria

section Transport

/-- The class of `(X_G, A_G)` as a class of the pair of `X_G` and its subspace `A_G`. -/
def toRange (A : SubMulAction G X) (n : ℕ) : PairCohomology.Group k (pair A) n →ₗ[k]
    PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) n :=
  (TopPair.singularCohomologyMap (rangeIso A).inv n).hom

/-- The inverse of `TopComb.JoinBorel.toRange`. -/
def fromRange (A : SubMulAction G X) (n : ℕ) :
    PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) n →ₗ[k]
      PairCohomology.Group k (pair A) n :=
  (TopPair.singularCohomologyMap (rangeIso A).hom n).hom

/-- `fromRange` is a left inverse of `toRange`. -/
theorem fromRange_toRange (A : SubMulAction G X) {n : ℕ} (x : PairCohomology.Group k (pair A) n) :
    fromRange A n (toRange A n x) = x := by
  refine (TopPair.singularCohomologyMap_comp_apply (rangeIso A).hom (rangeIso A).inv n x).symm.trans
    ?_
  rw [Iso.hom_inv_id]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) x

/-- `fromRange` is a right inverse of `toRange`. -/
theorem toRange_fromRange (A : SubMulAction G X) {n : ℕ}
    (x : PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) n) :
    toRange A n (fromRange A n x) = x := by
  refine (TopPair.singularCohomologyMap_comp_apply (rangeIso A).inv (rangeIso A).hom n x).symm.trans
    ?_
  rw [Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) x

/-- Naturality of `toRange`. -/
theorem toRange_naturality {K Y : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {A : SubMulAction G X}
    {A' : SubMulAction K Y} (c : pair A' ⟶ pair A) (f : of (Space K Y) ⟶ of (Space G X))
    (hf : TopPair.Hom.fst c = f) (h : MapsTo f (subspaceRange A') (subspaceRange A)) {n : ℕ}
    (x : PairCohomology.Group k (pair A) n) :
    toRange A' n (TopPair.singularCohomologyMap c n x) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f h) n
        (toRange A n x) := by
  refine (TopPair.singularCohomologyMap_comp_apply (rangeIso A').inv c n x).symm.trans
    (Eq.trans ?_ (TopPair.singularCohomologyMap_comp_apply _ (rangeIso A).inv n x))
  refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ n x) ?_
  refine TopPair.hom_ext_of_fst _ ?_
  subst hf
  exact (congrArg (· ≫ TopPair.Hom.fst c) (TopPair.isoOfSubsetRange_inv_fst (pair A'))).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _).symm
        (TopPair.isoOfSubsetRange_inv_fst (pair A)).symm)))

/-- Naturality of `fromRange`. -/
theorem fromRange_naturality {K Y : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {A : SubMulAction G X}
    {A' : SubMulAction K Y} (c : pair A' ⟶ pair A) (f : of (Space K Y) ⟶ of (Space G X))
    (hf : TopPair.Hom.fst c = f) (h : MapsTo f (subspaceRange A') (subspaceRange A)) {n : ℕ}
    (x : PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) n) :
    fromRange A' n (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f h) n x) =
      TopPair.singularCohomologyMap c n (fromRange A n x) := by
  rw [← toRange_fromRange A x, ← toRange_naturality c f hf h, fromRange_toRange, toRange_fromRange]

end Transport

/-! ### The product -/

section Product

variable {A B C D E F : SubMulAction G X}

/-- **The relative cup product** `Hᵖ_G(X, A; k) × H^q_G(X, B; k) → Hⁿ_G(X, D; k)`, `p + q = n`
(T. tom Dieck, *Transformation Groups*, III.(1.5)), for an excisive triad. -/
def relativeCup (h : IsExcisive k A B D) {p q n : ℕ} (hn : p + q = n) :
    PairCohomology.Group k (pair A) p →ₗ[k] PairCohomology.Group k (pair B) q →ₗ[k]
      PairCohomology.Group k (pair D) n :=
  ((excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom h p q n
    hn).compl₁₂ (toRange A p) (toRange B q)).compr₂ (fromRange D n)

/-- The formula for the relative cup product. -/
theorem relativeCup_apply (h : IsExcisive k A B D) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relativeCup h hn a b = fromRange D n (excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom h p q n hn (toRange A p a) (toRange B q b)) := rfl

/-- Naturality for maps of pairs with the same ambient map. -/
theorem relativeCup_naturality {K Y : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {A' B' D' : SubMulAction K Y}
    (h : IsExcisive k A B D) (h' : IsExcisive k A' B' D') (f : of (Space K Y) ⟶ of (Space G X))
    (cA : pair A' ⟶ pair A) (cB : pair B' ⟶ pair B) (cD : pair D' ⟶ pair D)
    (hA : TopPair.Hom.fst cA = f) (hB : TopPair.Hom.fst cB = f) (hD : TopPair.Hom.fst cD = f)
    (mA : MapsTo f (subspaceRange A') (subspaceRange A))
    (mB : MapsTo f (subspaceRange B') (subspaceRange B))
    (mD : MapsTo f (subspaceRange D') (subspaceRange D)) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relativeCup h' hn (TopPair.singularCohomologyMap cA p a)
        (TopPair.singularCohomologyMap cB q b) =
      TopPair.singularCohomologyMap cD n (relativeCup h hn a b) := by
  rw [relativeCup_apply, relativeCup_apply, toRange_naturality cA f hA mA,
    toRange_naturality cB f hB mB]
  exact (congrArg (fromRange D' n)
    (excisiveCup_naturality k _ _ h' h f mA mB mD p q n hn _ _)).trans
    (fromRange_naturality cD f hD mD _)

/-- **Naturality** of the relative cup product along a homomorphism `φ : K → G` and a map `f` with
`f (k y) = φ(k) f(y)`; in particular for equivariant maps (`φ` the identity) and for the restriction
to a subgroup (T. tom Dieck, *Transformation Groups*, III.(1.7)). -/
theorem relativeCup_change {K Y : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {A' B' D' : SubMulAction K Y}
    (h : IsExcisive k A B D) (h' : IsExcisive k A' B' D') (φ : K →ₜ* G) (f : C(Y, X))
    (hf : ∀ (a : K) y, f (a • y) = φ a • f y) (hA : ∀ y ∈ A', f y ∈ A) (hB : ∀ y ∈ B', f y ∈ B)
    (hD : ∀ y ∈ D', f y ∈ D) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relativeCup h' hn (TopPair.singularCohomologyMap (changePair A' A φ f hf hA) p a)
        (TopPair.singularCohomologyMap (changePair B' B φ f hf hB) q b) =
      TopPair.singularCohomologyMap (changePair D' D φ f hf hD) n (relativeCup h hn a b) := by
  have m {E : SubMulAction G X} {E' : SubMulAction K Y} (hE : ∀ y ∈ E', f y ∈ E) :
      MapsTo (ofHom (change φ f hf)) (subspaceRange E') (subspaceRange E) := by
    intro z hz
    induction z using Quotient.inductionOn with | _ z
    exact (mk_mem_range_incl E _).2 (hE _ ((mk_mem_range_incl E' z).1 hz))
  exact relativeCup_naturality h h' (ofHom (change φ f hf)) _ _ _ (changePair_fst A' A φ f hf hA)
    (changePair_fst B' B φ f hf hB) (changePair_fst D' D φ f hf hD) (m hA) (m hB) (m hD) hn a b

/-- The map `H*_G(X, D) → H*_G(X, A)` for `A ⊆ D`. -/
abbrev relOfLE (h : A ≤ D) (n : ℕ) :
    PairCohomology.Group k (pair D) n →ₗ[k] PairCohomology.Group k (pair A) n :=
  PairLocalization.rel (ModuleCat.of k k) (inducedPair A D (EquivariantMap.id G X) fun _ hx ↦ h hx)
    n

/-- The relative cup products are compatible with the maps to the relative cohomology of smaller
subsets. -/
theorem relativeCup_relOfLE {A' B' D' : SubMulAction G X} (h : IsExcisive k A B D)
    (h' : IsExcisive k A' B' D') (hA : A' ≤ A) (hB : B' ≤ B) (hD : D' ≤ D) {p q n : ℕ}
    (hn : p + q = n) (a : PairCohomology.Group k (pair A) p)
    (b : PairCohomology.Group k (pair B) q) :
    relativeCup h' hn (relOfLE hA p a) (relOfLE hB q b) = relOfLE hD n (relativeCup h hn a b) :=
  relativeCup_change h h' (ContinuousMonoidHom.id G) (ContinuousMap.id X) (fun _ _ ↦ rfl)
    (fun _ hx ↦ hA hx) (fun _ hx ↦ hB hx) (fun _ hx ↦ hD hx) hn a b

/-- The images of a relative class and of its transport in absolute cohomology agree. -/
theorem singularCohomologyπ_toRange (A : SubMulAction G X) {n : ℕ}
    (a : PairCohomology.Group k (pair A) n) :
    PairLocalization.forget (ModuleCat.of k k) (TopPair.ofSubset (subspaceRange A)) n
      (toRange A n a) = PairLocalization.forget (ModuleCat.of k k) (pair A) n a := by
  have h₁ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (rangeIso A).inv n) a
  let x : CohomologyGroup k (of (Space G X)) n :=
    PairLocalization.forget (ModuleCat.of k k) (pair A) n a
  have h₂ : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (TopPair.Hom.fst (rangeIso A).inv) n x = x :=
    (congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) f n x) (TopPair.isoOfSubsetRange_inv_fst (pair A))).trans
        (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (of (Space G X)) n) x)
  exact h₁.symm.trans h₂

/-- The images of a relative class and of its transport in absolute cohomology agree. -/
theorem singularCohomologyπ_fromRange (A : SubMulAction G X) {n : ℕ}
    (a : PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) n) :
    PairLocalization.forget (ModuleCat.of k k) (pair A) n (fromRange A n a) =
      PairLocalization.forget (ModuleCat.of k k) (TopPair.ofSubset (subspaceRange A)) n a := by
  rw [← singularCohomologyπ_toRange, toRange_fromRange]

/-- The transport is linear over the cohomology of `X_G`. -/
theorem fromRange_cup (A : SubMulAction G X) {p q n : ℕ} (h : p + q = n)
    (c : CohomologyGroup k (of (Space G X)) p)
    (a : PairCohomology.Group k (TopPair.ofSubset (subspaceRange A)) q) :
    fromRange A n (PairCohomology.cup (P := TopPair.ofSubset (subspaceRange A)) h c a) =
      PairCohomology.cup (P := pair A) h c (fromRange A q a) := by
  have hc : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (TopPair.Hom.fst (rangeIso A).hom) p c = c :=
    (congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) f p c) (TopPair.isoOfSubsetRange_hom_fst (pair A))).trans
        (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (of (Space G X)) p) c)
  refine (TopPair.singularCup_naturality k (rangeIso A).hom _ _ p q n h c a).symm.trans ?_
  exact congrArg (fun x ↦ PairCohomology.cup (P := pair A) h x (fromRange A q a)) hc

/-- The transport is linear over the cohomology of `X_G`. -/
theorem toRange_cup (A : SubMulAction G X) {p q n : ℕ} (h : p + q = n)
    (c : CohomologyGroup k (of (Space G X)) p) (a : PairCohomology.Group k (pair A) q) :
    toRange A n (PairCohomology.cup (P := pair A) h c a) =
      PairCohomology.cup (P := TopPair.ofSubset (subspaceRange A)) h c (toRange A q a) := by
  have h₁ := congrArg (toRange A n) (fromRange_cup A h c (toRange A q a))
  have h₂ := congrArg (fun x ↦ toRange A n (PairCohomology.cup (P := pair A) h c x))
    (fromRange_toRange A a)
  exact h₂.symm.trans (h₁.symm.trans (toRange_fromRange A _))

/-- **The relative and the absolute product**: the image of the relative product in `H*_G(X)` is the
cup product of the images of the factors. -/
theorem forget_relativeCup (h : IsExcisive k A B D) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    PairLocalization.forget (ModuleCat.of k k) (pair D) n (relativeCup h hn a b) =
      cohomologyCup (X := of (Space G X)) hn
        (PairLocalization.forget (ModuleCat.of k k) (pair A) p a)
        (PairLocalization.forget (ModuleCat.of k k) (pair B) q b) := by
  rw [relativeCup_apply, singularCohomologyπ_fromRange, ← singularCohomologyπ_toRange A a,
    ← singularCohomologyπ_toRange B b]
  exact singularCohomologyπ_excisiveCup k _ _ h p q n hn _ _

/-- The image of the relative product in `H*_G(X, B)` is the product of the image of the first
factor in `H*_G(X)` with the second factor. -/
theorem rel_relativeCup (h : IsExcisive k A B D) (hB : B ≤ D) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relOfLE hB n (relativeCup h hn a b) = PairCohomology.cup (P := pair B) hn
      (PairLocalization.forget (ModuleCat.of k k) (pair A) p a) b := by
  have hm : MapsTo (𝟙 (of (Space G X))) (subspaceRange B) (subspaceRange D) := subspaceRange_mono hB
  have h₁ := fromRange_naturality (k := k) (inducedPair B D (EquivariantMap.id G X)
    fun _ hx ↦ hB hx) (𝟙 _) ((inducedPair_fst B D _ _).trans (congrArg ofHom induced_id)) hm
    (excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom h p q n hn
      (toRange A p a) (toRange B q b))
  have h₂ := singularCohomologyMap_excisiveCup_eq_singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom h hm p q n hn (toRange A p a) (toRange B q b)
  have h₃ := fromRange_cup B hn (PairLocalization.forget (ModuleCat.of k k)
    (TopPair.ofSubset (subspaceRange A)) p (toRange A p a)) (toRange B q b)
  have h₄ := congrArg₂ (fun x y ↦ PairCohomology.cup (P := pair B) hn x y)
    (singularCohomologyπ_toRange A a) (fromRange_toRange B b)
  exact h₁.symm.trans ((congrArg (fromRange B n) h₂).trans (h₃.trans h₄))

/-- For `A ⊆ B` the relative product `H*_G(X, A) × H*_G(X, B) → H*_G(X, B)` is the product of the
image of the first factor in `H*_G(X)` with the second factor. For `A = B` this is the product of
the graded algebra `H*_G(X, A)`. -/
theorem relativeCup_of_le (h : A ≤ B) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relativeCup (isExcisive_of_le h) hn a b = PairCohomology.cup (P := pair B) hn
      (PairLocalization.forget (ModuleCat.of k k) (pair A) p a) b := by
  refine Eq.trans ?_ (rel_relativeCup (isExcisive_of_le h) le_rfl hn a b)
  refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (pair B) n) _).symm.trans ?_
  rw [← inducedPair_id]
  rfl

/-- **Linearity in the first factor** over `H*_G(X)`: `(c a) b = c (a b)`. -/
theorem relativeCup_cup_left (h : IsExcisive k A B D) {p q r m m' n : ℕ} (hpq : p + q = m)
    (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (c : CohomologyGroup k (of (Space G X)) p) (a : PairCohomology.Group k (pair A) q)
    (b : PairCohomology.Group k (pair B) r) :
    relativeCup h hmr (PairCohomology.cup (P := pair A) hpq c a) b =
      PairCohomology.cup (P := pair D) hpm c (relativeCup h hqr a b) := by
  rw [relativeCup_apply, relativeCup_apply, toRange_cup, ← fromRange_cup]
  exact congrArg (fromRange D n) (singularCup_excisiveCup k (by monoidal) (by monoidal) h h hpq hmr
    hqr hpm c _ _)

/-- **Graded commutativity**: `b a = (-1)^{pq} a b`. -/
theorem relativeCup_comm (h : IsExcisive k A B D) (h' : IsExcisive k B A D) {p q n : ℕ}
    (hn : p + q = n) (hn' : q + p = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q) :
    relativeCup h' hn' b a = ((-1 : ℤ) ^ (p * q)) • relativeCup h hn a b := by
  rw [relativeCup_apply, relativeCup_apply, ← map_zsmul]
  have hu : (λ_ (𝟙_ (ModuleCat.{0} k))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} k)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} k))).inv := (leftUnitor_inv_braiding _).trans unitors_inv_equal.symm
  exact congrArg (fromRange D n) (excisiveCup_gradedComm k hu
    (IsCommMonObj.mul_comm (𝟙_ (ModuleCat.{0} k))) h h' hn hn' _ _)

/-- **Associativity**: `(a b) c = a (b c)`. -/
theorem relativeCup_assoc (h₁₂ : IsExcisive k A B E) (h₁ : IsExcisive k E C D)
    (h₂₃ : IsExcisive k B C F) (h₂ : IsExcisive k A F D) (h₃ : IsExcisiveTriple k A B C D)
    {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (a : PairCohomology.Group k (pair A) p) (b : PairCohomology.Group k (pair B) q)
    (c : PairCohomology.Group k (pair C) r) :
    relativeCup h₁ hmr (relativeCup h₁₂ hpq a b) c =
      relativeCup h₂ hpm a (relativeCup h₂₃ hqr b c) := by
  rw [relativeCup_apply h₁, relativeCup_apply h₁₂, toRange_fromRange, relativeCup_apply h₂,
    relativeCup_apply h₂₃, toRange_fromRange]
  exact congrArg (fromRange D n) (excisiveCup_assoc k (by monoidal) (by monoidal) h₁₂ h₁ h₂₃ h₂ h₃
    hpq hmr hqr hpm _ _ _)

/-- **Linearity in the second factor** over `H*_G(X)`: `a (c b) = (-1)^{pq} c (a b)` for `c` of
degree `p` and `a` of degree `q`. -/
theorem relativeCup_cup_right (h : IsExcisive k A B D) {p q r m m' n : ℕ} (hpr : p + r = m)
    (hqm : q + m = n) (hqr : q + r = m') (hpm : p + m' = n)
    (c : CohomologyGroup k (of (Space G X)) p) (a : PairCohomology.Group k (pair A) q)
    (b : PairCohomology.Group k (pair B) r) :
    relativeCup h hqm a (PairCohomology.cup (P := pair B) hpr c b) =
      ((-1 : ℤ) ^ (p * q)) • PairCohomology.cup (P := pair D) hpm c (relativeCup h hqr a b) := by
  rw [relativeCup_comm h.symm h ((add_comm m q).trans hqm) hqm,
    relativeCup_cup_left h.symm hpr ((add_comm m q).trans hqm) ((add_comm r q).trans hqr) hpm,
    relativeCup_comm h h.symm hqr ((add_comm r q).trans hqr), map_zsmul, smul_smul, ← pow_add]
  congr 1
  refine (neg_one_pow_congr ?_)
  subst hpr
  rw [Nat.even_add, Nat.even_mul, Nat.even_mul, Nat.even_mul, Nat.even_add]
  tauto

end Product

/-! ### Open subsets -/

section Open

variable {D : SubMulAction G X}

/-- The trace of an invariant subset `A` on the invariant subset `D`, as a subset of the `G`-space
`D`. -/
def traceIn (D A : SubMulAction G X) : SubMulAction G D where
  carrier := Subtype.val ⁻¹' (A : Set X)
  smul_mem' g _ hx := A.smul_mem g hx

omit [ContinuousSMul G X] [TopologicalSpace X] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The points of the trace. -/
theorem mem_traceIn {D A : SubMulAction G X} {x : D} : x ∈ traceIn D A ↔ x.1 ∈ A := Iff.rfl

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The preimage of `A_G` under `D_G → X_G` is the subspace of the trace of `A` on `D`. -/
theorem preimage_incl_subspaceRange (D A : SubMulAction G X) :
    incl D ⁻¹' subspaceRange A = subspaceRange (traceIn D A) := by
  ext z
  induction z using Quotient.inductionOn with | _ z
  exact (mk_mem_range_incl A _).trans (mk_mem_range_incl (traceIn D A) z).symm

/-- **Open invariant subsets** `A_i` of their union `D` give an excisive family in `X_G`. -/
theorem isExcisiveFamily_subspaceRange_of_isOpen {ι : Type} {C : Type*} [Category C] [Abelian C]
    [Limits.HasCoproducts.{0} C] (T : C) (A : ι → SubMulAction G X)
    (hD : (D : Set X) = ⋃ i, (A i : Set X))
    (hA : ∀ i, IsOpen (Subtype.val ⁻¹' (A i : Set X) : Set D)) :
    IsExcisiveFamily T (fun i ↦ subspaceRange (A i)) (subspaceRange D) := by
  refine isExcisiveFamily_of_isOpen T _ ?_ fun i ↦ ?_
  · ext z
    induction z using Quotient.inductionOn with | _ z
    rw [mem_iUnion]
    refine (mk_mem_range_incl D z).trans (Iff.trans ?_
      (exists_congr fun i ↦ (mk_mem_range_incl (A i) z).symm))
    exact (Set.ext_iff.1 hD z.2).trans mem_iUnion
  · have h : IsOpen (incl D ⁻¹' subspaceRange (A i)) := by
      rw [preimage_incl_subspaceRange]
      exact (isOpenEmbedding_incl (traceIn D (A i)) (hA i)).isOpen_range
    exact ((isEmbedding_incl D).toHomeomorph.isOpen_preimage
      (s := (Subtype.val ⁻¹' subspaceRange (A i) : Set (subspaceRange D)))).1 h

/-- **Open triads**: if `D = A ∪ B` and `A` and `B` are open in `D`, then the triad is excisive. -/
theorem isExcisive_of_isOpen {A B : SubMulAction G X} (hD : (D : Set X) = (A : Set X) ∪ B)
    (hA : IsOpen (Subtype.val ⁻¹' (A : Set X) : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' (B : Set X) : Set D)) : IsExcisive k A B D := by
  have h := isExcisiveFamily_subspaceRange_of_isOpen (D := D) (ModuleCat.of k k) ![A, B]
    (hD.trans (by ext; simp [Fin.exists_fin_two])) (Fin.forall_fin_two.2 ⟨hA, hB⟩)
  exact h.reindex _ id (Fin.forall_fin_two.2 ⟨Subset.rfl, Subset.rfl⟩) id
    (Fin.forall_fin_two.2 ⟨Subset.rfl, Subset.rfl⟩)

/-- The condition for associativity holds for three subsets which are open in their union. -/
theorem isExcisiveTriple_of_isOpen {A B C : SubMulAction G X}
    (hD : (D : Set X) = (A : Set X) ∪ B ∪ C)
    (hA : IsOpen (Subtype.val ⁻¹' (A : Set X) : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' (B : Set X) : Set D))
    (hC : IsOpen (Subtype.val ⁻¹' (C : Set X) : Set D)) : IsExcisiveTriple k A B C D := by
  have h := isExcisiveFamily_subspaceRange_of_isOpen (D := D) (ModuleCat.of k k) ![A, B, C]
    (hD.trans (by ext; simp [Fin.exists_fin_succ, or_assoc]))
    (Fin.forall_fin_succ.2 ⟨hA, Fin.forall_fin_two.2 ⟨hB, hC⟩⟩)
  exact h.reindex _ id (Fin.forall_fin_succ.2 ⟨Subset.rfl, Fin.forall_fin_two.2
    ⟨Subset.rfl, Subset.rfl⟩⟩) id (Fin.forall_fin_succ.2 ⟨Subset.rfl, Fin.forall_fin_two.2
    ⟨Subset.rfl, Subset.rfl⟩⟩)

end Open

end TopComb.JoinBorel
