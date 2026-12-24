module

public import TopComb.BorelGeneralGroups.RelativeProducts
public import TopComb.ProjectiveCohomologyBorel.ComparisonCharts
public import TopComb.SerreSecondPageNatural.BorelNaturality

/-!
# The spectral sequence of two invariant subsets

Let `G` be a topological group, `X` a `G`-space and let `A`, `B ⊆ D` be invariant subsets of `X`.
The singular simplices of `X_G` that lie in `A_G` or in `B_G` form a subcomplex of the singular
simplices of `D_G`. If the pair `A`, `B` is excisive for `D`, that is, if the chains of `X` modulo
the sum of the chains of `A` and of `B` have the homology of `(X, D)`, then the spectral sequence of
the relative cochains of this subcomplex has the same pages `E_r`, `r ≥ 1`, as the Leray–Serre
spectral sequence of `(X, D)`.

* `TopComb.JoinBorel.IsFibreExcisive`: the condition on `A`, `B` and `D`;
* `TopComb.JoinBorel.smallBorelPair`, `TopComb.JoinBorel.smallFibrePair`: the pairs of simplicial
  sets for the Borel construction and for the fibre;
* `TopComb.JoinBorel.smallComparison`: the comparison of the charts;
* `TopComb.JoinBorel.smallPageEquiv`: the isomorphisms of the pages.

The condition concerns the subsets of `X` and not those of `X_G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

/-- A singular simplex belongs to the subcomplex of a family if and only if it lies in a member of
the family. -/
theorem mem_pairSub_smallPair {X : TopCat.{0}} {ι : Type} {F : ι → Set X} {n : ℕ}
    {x : (TopCat.toSSet.obj X) _⦋n⦌} : x ∈ (pairSub (smallPair F)).obj (op ⦋n⦌) ↔
      ∃ i, ∀ t, singularSimplex x t ∈ F i := by
  refine mem_pairSub.trans (Iff.trans ?_ ((TopCat.mem_smallSingularSubcomplex_iff X F x).trans
    (exists_congr fun i ↦ Set.range_subset_iff)))
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A B : SubMulAction G X)
  {D : SubMulAction G X}

variable (k : Type) [CommRing k]

/-- **Excisive pairs of invariant subsets**, with coefficients in `k`: `A` and `B` lie in `D`, and
the chains of `X` modulo the sum of the chains of `A` and of `B` have the homology of `(X, D)`. For
`D = A ∪ B` this says that `(X; A, B)` is an excisive triad. -/
def IsFibreExcisive (A B D : SubMulAction G X) : Prop :=
  IsExcisiveFamily (X := TopCat.of X) (ModuleCat.of k k) ![(A : Set X), (B : Set X)] (D : Set X)

section Criteria

variable {k A B}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]

theorem IsFibreExcisive.left_le (h : IsFibreExcisive k A B D) : A ≤ D := h.1 0

theorem IsFibreExcisive.right_le (h : IsFibreExcisive k A B D) : B ≤ D := h.1 1

/-- The condition is symmetric. -/
theorem IsFibreExcisive.symm (h : IsFibreExcisive k A B D) : IsFibreExcisive k B A D :=
  IsExcisiveFamily.pair_symm h

/-- For `A ⊆ B` the pair `A`, `B` is excisive for `B`. -/
theorem isFibreExcisive_of_le (h : A ≤ B) : IsFibreExcisive k A B B :=
  (isExcisiveFamily_single (X := TopCat.of X) (ModuleCat.of k k) (B : Set X)).reindex _ ![1]
    (Fin.forall_fin_one.2 Set.Subset.rfl) ![0, 0] (Fin.forall_fin_two.2 ⟨h, Set.Subset.rfl⟩)

/-- Two invariant subsets which are open in their union `D` are excisive for `D`. -/
theorem isFibreExcisive_of_isOpen (hD : (D : Set X) = (A : Set X) ∪ B)
    (hA : IsOpen (Subtype.val ⁻¹' (A : Set X) : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' (B : Set X) : Set D)) : IsFibreExcisive k A B D :=
  isExcisiveFamily_of_isOpen (X := TopCat.of X) _ _
    (hD.trans (Set.ext fun x ↦ by simp)) (Fin.forall_fin_two.2 ⟨hA, hB⟩)

end Criteria

/-- The singular simplices of `X_G` and those that lie in `A_G` or in `B_G`. -/
abbrev smallBorelPair : SSetPair.{0} :=
  smallPair (X := TopCat.of (Space G X)) ![subspaceRange A, subspaceRange B]

/-- The singular simplices of `X` and those that lie in `A` or in `B`. -/
abbrev smallFibrePair : SSetPair.{0} :=
  smallPair (X := TopCat.of X) ![(A : Set X), (B : Set X)]

/-- The projection of `X_G` to `BG` on singular simplices. -/
abbrev smallProj : (smallBorelPair A B).right ⟶
    TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G)) := TopCat.toSSet.map (projHom G X)

/-- The operation of a group element on the pair `TopComb.JoinBorel.smallFibrePair`. -/
def smallFibreSmul (g : G) : smallFibrePair A B ⟶ smallFibrePair A B :=
  smallPairMap _ _ (TopCat.ofHom ⟨fun x : X ↦ g • x, continuous_const_smul g⟩) id
    (Fin.forall_fin_two.2 ⟨fun _ h ↦ A.smul_mem g h, fun _ h ↦ B.smul_mem g h⟩)

/-- The chart `(t, y) ↦ [e(t), y]` for the pair `TopComb.JoinBorel.smallBorelPair`. -/
def smallChart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    SimplexChart (smallFibrePair A B) (smallProj A B) ((singularQuotient G).app _ e) where
  toHom := (borelChart A e).toHom
  over := (borelChart A e).over
  mem n z hz := by
    obtain ⟨i, hi⟩ := mem_pairSub_smallPair.1 hz
    refine mem_pairSub_smallPair.2 ⟨i, fun t ↦ ?_⟩
    fin_cases i
    · exact (mk_mem_range_incl A (singularSimplex e (affineMap z.1 t), _)).2 (hi t)
    · exact (mk_mem_range_incl B (singularSimplex e (affineMap z.1 t), _)).2 (hi t)

theorem isPullback_smallChart {p : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    (smallChart A B e).IsPullback where
  mem_iff n z hz := by
    obtain ⟨i, hi⟩ := mem_pairSub_smallPair.1 hz
    refine mem_pairSub_smallPair.2 ⟨i, fun t ↦ ?_⟩
    fin_cases i
    · exact (mk_mem_range_incl A (singularSimplex e (affineMap z.1 t),
        singularSimplex (X := TopCat.of X) z.2 t)).1 (hi t)
    · exact (mk_mem_range_incl B (singularSimplex e (affineMap z.1 t),
        singularSimplex (X := TopCat.of X) z.2 t)).1 (hi t)
  injective := (isPullback_borelChart A e).injective
  surjective := (isPullback_borelChart A e).surjective

variable {A B}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem pair_subset (hA : A ≤ D) (hB : B ≤ D) :
    ∀ i, ![(A : Set X), (B : Set X)] i ⊆ (D : Set X) := Fin.forall_fin_two.2 ⟨hA, hB⟩

/-- The map from the pair for `A` and `B` to the pair `(X_G, D_G)`. -/
def smallToBorel (hA : A ≤ D) (hB : B ≤ D) : smallBorelPair A B ⟶ singularPair D :=
  smallPairTo _ (S := subspaceRange D)
      (Fin.forall_fin_two.2 ⟨subspaceRange_mono hA, subspaceRange_mono hB⟩) ≫
    TopPair.toSSetPair.map (rangeIso D).inv

/-- The map from the pair for `A` and `B` to the pair `(X, D)`. -/
abbrev smallToFibre (hA : A ≤ D) (hB : B ≤ D) : smallFibrePair A B ⟶ singularFibre D :=
  smallPairTo (X := TopCat.of X) _ (pair_subset hA hB)

/-- The ambient component of `TopComb.JoinBorel.smallToBorel` is the identity. -/
theorem smallToBorel_right (hA : A ≤ D) (hB : B ≤ D) :
    (smallToBorel hA hB).right = 𝟙 (TopCat.toSSet.obj (TopCat.of (Space G X))) :=
  (Category.id_comp _).trans ((congrArg TopCat.toSSet.map (TopCat.ext fun x ↦
    TopPair.isoOfSubsetRange_inv_fst_apply (pair D) x)).trans (TopCat.toSSet.map_id _))

variable {k}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- For an excisive pair `A`, `B` the cohomology of `(X, D)` is that of the relative cochains for
`A` and `B`. -/
theorem bijective_relPullback_smallToFibre
    (h : IsFibreExcisive k A B D) (q : ℕ) :
    Function.Bijective (relPullback k (smallToFibre h.left_le h.right_le) q) :=
  (ConcreteCategory.isIso_iff_bijective _).1 (isIso_homologyMap_of_isExcisiveFamily h k _ q)

/-- **The comparison of the charts** of the pair for `A` and `B` with the charts of `(X_G, D_G)`. -/
def smallComparison (h : IsFibreExcisive k A B D) :
    (chartSystem D k).Comparison (smallToBorel h.left_le h.right_le)
      (smallToFibre h.left_le h.right_le) (smallProj A B) (smallFibreSmul A B) where
  comp_eq := by
    rw [smallToBorel_right]
    exact Category.id_comp _
  bijective := bijective_relPullback_smallToFibre h
  comm g := SSetPair.hom_ext_right <| (Category.comp_id _).trans <|
    (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst _ _)).symm.trans (Category.id_comp _).symm
  chart := smallChart A B
  isPullback := isPullback_smallChart A B
  chart_comp e := by
    rw [smallToBorel_right]
    refine (Category.comp_id _).trans (Eq.trans ?_
      (congrArg (· ≫ (borelChart D e).toHom) (MonoidalCategory.whiskerLeft_id _ _)).symm)
    exact (Category.id_comp _).symm
  chart_map := (chartSystem A k).chart_map
  translate g e := by
    obtain ⟨e', he'⟩ := (chartSystem A k).translate g e
    exact ⟨e', fun n f ↦ (he' n f).trans (congrArg (fun φ ↦ (borelChart A e).toHom.app (op ⦋n⦌)
      (stdSimplex.const 0 0 _, (TopCat.toSSet.map φ).app _ f)) (TopPair.ofSubsetMap_fst _ _))⟩

variable (r : ℕ) (hr : 1 ≤ r) (p q : ℕ)

/-- **The isomorphisms of the pages** `E_r^{p,q}(X, D) ≅ E_r^{p,q}`, `r ≥ 1`, onto the pages of the
spectral sequence for an excisive pair `A`, `B`. -/
def smallPageEquiv (h : IsFibreExcisive k A B D) :
    ((serreTower D k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      ((skeletalTower k (smallProj A B)).spectralSequence.page r (by exact_mod_cast hr)).X
        ((p : ℤ), (q : ℤ)) :=
  LinearEquiv.ofBijective (((skeletalSequenceMap k (smallToBorel h.left_le h.right_le)
      (smallComparison h).comp_eq).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ))).hom
    ((ConcreteCategory.isIso_iff_bijective _).1
      ((smallComparison h).isIso_skeletalSequenceMap r (by exact_mod_cast hr) _))

/-- The element represented by `x` is mapped to the element represented by `x`. -/
theorem smallPageEquiv_filteredPageClass (h : IsFibreExcisive k A B D) {n : ℕ} (hn : p + q = n)
    (x : filteredCochains k (singularProj D) r p n) :
    smallPageEquiv r hr p q h (filteredPageClass k (singularProj D) r hr p q n hn x) =
      filteredPageClass k (smallProj A B) r hr p q n hn
        (filteredPull (smallToBorel h.left_le h.right_le) (smallComparison h).comp_eq r p n x) :=
  skeletalSequenceMap_filteredPageClass _ _ r hr p q n hn x

end JoinBorel

end TopComb
