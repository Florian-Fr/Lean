module

public import TopComb.ProjectiveCohomologyBorel.ExcisiveSecondPage

/-!
# Relative cup products in terms of the values of cochains

Let `U`, `V ⊆ Z` be subsets of a space `X` which form an excisive pair for `Z`. The relative cup
product `H^p(X, U; k) × H^q(X, V; k) → H^{p + q}(X, Z; k)` of `TopComb.excisiveCup` is defined by
a diagonal of chain complexes. On the cochains that vanish on the simplices of `U` or of `V` it is
given by the products of the values on front and back faces
(`TopComb.cup_familyDiagonal_eq_relProduct`). Therefore the product in the cohomology of the fibres
in the spectral sequence of the Borel construction is the relative cup product
(`TopComb.JoinBorel.excisiveFibreProduct_eq_excisiveCup`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- The values of a relative cochain of a pair of simplicial sets are those of its pullback to the
chains of the ambient simplicial set. -/
theorem relValues_eq_cochainValuesEquiv_π (P : SSetPair.{0}) {n : ℕ}
    (x : (P.chainComplex kk).X n ⟶ kk) :
    relValues (k := k) P n x =
      cochainValuesEquiv k kk P.right n ((P.chainComplexπ kk).f n ≫ x) := by
  funext σ
  have h : simplexGen kk P σ ≫ x = P.right.ιChainComplex σ ≫ (P.chainComplexπ kk).f n ≫ x :=
    Category.assoc _ _ _
  exact (congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) h).trans
    (cochainValuesEquiv_apply k kk P.right n ((P.chainComplexπ kk).f n ≫ x) σ).symm

section Family

variable {X : TopCat.{0}} {U V : Set X}

/-- The values of the product of two relative cochains. -/
theorem relValues_cupCochain_familyDiagonal {p q n : ℕ} (h : p + q = n)
    (x : (relCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset U))).X p)
    (y : (relCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset V))).X q) :
    relValues (k := k) (smallPair ![U, V]) n (TauCeti.ChainComplex.cupCochain k
        (familyDiagonal ![U, V] (vanishOn_pair U V) (λ_ kk).inv) (λ_ kk).hom p q n h x y) =
      faceProduct p q n h (relValues (TopPair.toSSetPair.obj (TopPair.ofSubset U)) p x)
        (relValues (TopPair.toSSetPair.obj (TopPair.ofSubset V)) q y) := by
  refine (relValues_eq_cochainValuesEquiv_π _ _).trans ?_
  have hc := TauCeti.ChainComplex.cupCochain_naturality (k := k)
    (familyDiagonal ![U, V] (vanishOn_pair U V) (λ_ kk).inv) (λ_ kk).hom
    (X.alexanderWhitneyDiagonal (λ_ kk).inv) ((smallPair ![U, V]).chainComplexπ kk)
    ((TopPair.ofSubset U).singularChainComplexπ kk) ((TopPair.ofSubset V).singularChainComplexπ kk)
    (familyDiagonal_comp ![U, V] (vanishOn_pair U V) (λ_ kk).inv) p q n h x y
  refine (congrArg (cochainValuesEquiv k kk (TopCat.toSSet.obj X) n) hc.symm).trans ?_
  funext σ
  refine (SimplexCochains.values_cupCochain (λ_ kk).hom h _ _ σ).trans ?_
  refine (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans ?_
  exact congrArg₂ (· * ·)
    (congrFun (relValues_eq_cochainValuesEquiv (P := TopPair.ofSubset U) x) _).symm
    (congrFun (relValues_eq_cochainValuesEquiv (P := TopPair.ofSubset V) y) _).symm

/-- **The product for the diagonal of the pair `U`, `V` in terms of values**: the product of the
classes of two relative cocycles `x` and `y` is the class of the function
`σ ↦ x (front face of σ) · y (back face of σ)`. -/
theorem cup_familyDiagonal_eq_relProduct {p q n : ℕ} (h : p + q = n)
    (m : PairProduct (TopPair.toSSetPair.obj (TopPair.ofSubset U))
      (TopPair.toSSetPair.obj (TopPair.ofSubset V)) (smallPair ![U, V]))
    (hm₁ : m.fst = 𝟙 (TopCat.toSSet.obj X)) (hm₂ : m.snd = 𝟙 (TopCat.toSSet.obj X))
    (v : (relCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset U))).homology p)
    (w : (relCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset V))).homology q) :
    TauCeti.ChainComplex.cup k (familyDiagonal ![U, V] (vanishOn_pair U V) (λ_ kk).inv)
      (λ_ kk).hom p q n h v w = m.relProduct h v w := by
  obtain ⟨x, rfl⟩ := surjective_relClass v
  obtain ⟨y, rfl⟩ := surjective_relClass w
  refine Eq.trans ?_ (m.relProduct_relClass h x y).symm
  obtain ⟨a, ha⟩ := exists_relValues_eq x.2.1
  obtain ⟨b, hb⟩ := exists_relValues_eq y.2.1
  have ha' := (relValues_mem_relCocycles_iff a).1 (ha ▸ x.2)
  have hb' := (relValues_mem_relCocycles_iff b).1 (hb ▸ y.2)
  have hx : relClass k _ p x = kerClass a ha' :=
    (congrArg _ (Subtype.ext ha.symm)).trans (relClass_relValues a ha')
  have hy : relClass k _ q y = kerClass b hb' :=
    (congrArg _ (Subtype.ext hb.symm)).trans (relClass_relValues b hb')
  let D := familyDiagonal ![U, V] (vanishOn_pair U V) (λ_ kk).inv
  let K := relCochains k (smallPair ![U, V])
  let C := TauCeti.ChainComplex.cupCycles k D (λ_ kk).hom p q n h
    ((relCochains k _).moduleCatCyclesMk a (p + 1) (CochainComplex.next ℕ p) ha')
    ((relCochains k _).moduleCatCyclesMk b (q + 1) (CochainComplex.next ℕ q) hb')
  have hC : K.iCycles n C = TauCeti.ChainComplex.cupCochain k D (λ_ kk).hom p q n h a b :=
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ _ _).trans
      (congrArg₂ (fun v w ↦ TauCeti.ChainComplex.cupCochain k D (λ_ kk).hom p q n h v w)
        (iCycles_moduleCatCyclesMk _ _ _ _ _ _) (iCycles_moduleCatCyclesMk _ _ _ _ _ _))
  have hC' : K.d n (n + 1) (K.iCycles n C) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) C
  rw [hx, hy]
  refine (TauCeti.ChainComplex.cup_homologyπ D (λ_ kk).hom p q n h _ _).trans ?_
  refine (homologyπ_eq_kerClass C hC').trans ((relClass_relValues _ hC').symm.trans ?_)
  refine congrArg _ (Subtype.ext ((congrArg (relValues (smallPair ![U, V]) n) hC).trans
    ((relValues_cupCochain_familyDiagonal h a b).trans ?_)))
  rw [ha, hb]
  change _ = faceProduct p q n h (x.1 ∘ m.fst.app _) (y.1 ∘ m.snd.app _)
  rw [hm₁, hm₂]
  rfl

end Family

namespace JoinBorel

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  {A B D : SubMulAction G X}

/-- **The product in the cohomology of the fibres is the relative cup product.** For invariant
subsets `A`, `B ⊆ D` of `X` such that `A`, `B` is an excisive pair for `D` the product
`H^q(X, A; k) × H^{q'}(X, B; k) → H^{q + q'}(X, D; k)` is `TopComb.excisiveCup`. -/
theorem excisiveFibreProduct_eq_excisiveCup (h : IsFibreExcisive k A B D) {q q' Q : ℕ}
    (hQ : q + q' = Q) (v : pairCohomology A k q) (w : pairCohomology B k q') :
    excisiveFibreProduct (EquivariantMap.id G X) (EquivariantMap.id G X) (fun _ hx ↦ hx)
        (fun _ hx ↦ hx) h hQ v w =
      excisiveCup (X := TopCat.of X) k (λ_ kk).inv (λ_ kk).hom h q q' Q hQ v w := by
  refine (bijective_relPullback_smallToFibre h Q).1 ?_
  refine (relPullback_excisiveFibreProduct _ _ _ _ h hQ v w).trans ?_
  refine Eq.trans ?_ (toSmallCohomology_excisiveCup (X := TopCat.of X) k (λ_ kk).inv (λ_ kk).hom h
    q q' Q hQ v w).symm
  exact (cup_familyDiagonal_eq_relProduct (X := TopCat.of X) hQ _ (TopCat.toSSet.map_id _)
    (TopCat.toSSet.map_id _) v w).symm

end JoinBorel

end TopComb
