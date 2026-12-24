module

public import TopComb.SerreGeneralGroups.NormalizedCochains
public import TopComb.Cohomology.AnnihilatorLocalization.SimplexCochains
public import TopComb.SerrePages.LerayHirschBasis

/-!
# Cup products of classes of the base with relative classes, by functions on simplices

Let `P` be a pair of spaces, `g` a map from its ambient space to `Y` and `k` a commutative ring. A
class `u ∈ Hᵖ(Y; k)` is given by a function `a` on the singular `p`-simplices
(`TopComb.IsClassOfValues`), which can be chosen normalized. The product `g^* u ⌣ [z]` with the
class of a relative cocycle `z` is the class of the product of functions `TopComb.baseProduct`
(`TopComb.pullbackCup_relClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {Y : TopCat.{0}} {p : ℕ}

local notation "kk" => ModuleCat.of k k

/-- The class `u ∈ Hᵖ(Y; k)` is the class of the singular cocycle with the values `a`. -/
def IsClassOfValues (u : Y.singularCohomology kk k kk p) (a : (TopCat.toSSet.obj Y) _⦋p⦌ → k) :
    Prop :=
  ∃ (x : (Y.singularCochainComplex kk k kk).X p)
    (hx : (Y.singularCochainComplex kk k kk).d p (p + 1) x = 0),
      cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x = a ∧ kerClass x hx = u

theorem values_singularCochain_d (x : (Y.singularCochainComplex kk k kk).X p) :
    cochainValuesEquiv k kk (TopCat.toSSet.obj Y) (p + 1)
      ((Y.singularCochainComplex kk k kk).d p (p + 1) x) =
        simplexCobd _ p (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x) :=
  SimplexCochains.values_d (M := kk) x

/-- Every cocycle has a class. -/
theorem exists_isClassOfValues {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (ha : simplexCobd _ p a = 0) :
    ∃ u : Y.singularCohomology kk k kk p, IsClassOfValues u a := by
  let x : (Y.singularCochainComplex kk k kk).X p :=
    (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p).symm a
  have hx : cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x = a :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨_, x, (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) (p + 1)).injective ?_, hx, rfl⟩
  refine (values_singularCochain_d x).trans ?_
  rw [hx, ha]
  exact (map_zero (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) (p + 1))).symm

/-- A class is zero if its cocycle is a coboundary. -/
theorem IsClassOfValues.eq_zero {u : Y.singularCohomology kk k kk p}
    {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a)
    (ha : IsRelCobd (⊥ : (TopCat.toSSet.obj Y).Subcomplex) a) : u = 0 := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  refine (kerClass_eq_zero_iff _ _).2 ?_
  cases p with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact ((cochainValuesEquiv k kk (TopCat.toSSet.obj Y) 0).injective
      (ha.trans (map_zero _).symm)).symm
  | succ p =>
    obtain ⟨w, -, hw⟩ := ha
    refine ⟨(cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p).symm w, ?_⟩
    refine (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) (p + 1)).injective ?_
    refine (values_singularCochain_d _).trans ?_
    rw [← hw]
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- If a class is zero, its cocycles are coboundaries. -/
theorem IsClassOfValues.isRelCobd {u : Y.singularCohomology kk k kk p}
    {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a) (hu : u = 0) :
    IsRelCobd (⊥ : (TopCat.toSSet.obj Y).Subcomplex) a := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨w, hw⟩ := (kerClass_eq_zero_iff _ _).1 hu
  cases p with
  | zero =>
    have h₀ : x = 0 := by
      rw [← hw, (Y.singularCochainComplex kk k kk).shape _ _ (by simp)]
      rfl
    rw [h₀]
    exact map_zero (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) 0)
  | succ p =>
    refine ⟨cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p w, fun _ h' ↦ h'.elim, ?_⟩
    exact (values_singularCochain_d w).symm.trans (congrArg _ hw)

theorem IsClassOfValues.sub {u u' : Y.singularCohomology kk k kk p}
    {a a' : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a) (h' : IsClassOfValues u' a') :
    IsClassOfValues (u - u') (a - a') := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨x', hx', rfl, rfl⟩ := h'
  have hs : (Y.singularCochainComplex kk k kk).d p (p + 1) (x - x') = 0 := by
    rw [map_sub, hx, hx', sub_zero]
  refine ⟨x - x', hs, map_sub (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p) x x', ?_⟩
  refine eq_sub_of_add_eq ((kerClass_add hs hx' ?_).symm.trans (kerClass_congr ?_ _))
  · rw [map_add, hs, hx', add_zero]
  · exact sub_add_cancel x x'

/-- Every class is the class of a normalized cocycle. -/
theorem exists_values_of_class (u : Y.singularCohomology kk k kk p) :
    ∃ a : (TopCat.toSSet.obj Y) _⦋p⦌ → k, IsNormalizedCochain a ∧ simplexCobd _ p a = 0 ∧
      IsClassOfValues u a := by
  obtain ⟨x, hx, rfl⟩ := exists_kerClass u
  have ha : simplexCobd _ p (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x) = 0 := by
    rw [← values_singularCochain_d, hx]
    exact map_zero (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) (p + 1))
  obtain ⟨a, h₁, h₂, h₃⟩ := exists_isNormalizedCochain ha
  obtain ⟨u', hu'⟩ := exists_isClassOfValues h₂
  have h₄ : IsClassOfValues (kerClass x hx) (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x) :=
    ⟨x, hx, rfl, rfl⟩
  exact ⟨a, h₁, h₂, sub_eq_zero.1 ((h₄.sub hu').eq_zero h₃) ▸ hu'⟩

variable {P : TopPair.{0}} (g : P.fst ⟶ Y)

theorem relValues_eq_cochainValuesEquiv {n : ℕ} (x : (P.singularChainComplex kk).X n ⟶ kk) :
    relValues (k := k) (TopPair.toSSetPair.obj P) n x =
      cochainValuesEquiv k kk (TopCat.toSSet.obj P.fst) n
        ((P.singularChainComplexπ kk).f n ≫ x) := by
  funext σ
  have h : simplexGen kk (TopPair.toSSetPair.obj P) σ ≫ x =
      (TopCat.toSSet.obj P.fst).ιChainComplex σ ≫ (P.singularChainComplexπ kk).f n ≫ x :=
    Category.assoc _ _ _
  exact (congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) h).trans
    (cochainValuesEquiv_apply k kk (TopCat.toSSet.obj P.fst) n
      ((P.singularChainComplexπ kk).f n ≫ x) σ).symm

/-- The class of a cycle is the class of the underlying cochain. -/
theorem homologyπ_eq_kerClass {K : CochainComplex (ModuleCat.{0} k) ℕ} {n : ℕ} (c : K.cycles n)
    (hc : K.d n (n + 1) (K.iCycles n c) = 0) : K.homologyπ n c = kerClass (K.iCycles n c) hc :=
  congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _
    (iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm)

/-- The values of the product of an absolute and a relative cochain. -/
theorem relValues_cupCochain {q n : ℕ} (h : p + q = n) (x : (Y.singularCochainComplex kk k kk).X p)
    (y : (P.singularChainComplex kk).X q ⟶ kk) :
    relValues (k := k) (TopPair.toSSetPair.obj P) n (TauCeti.ChainComplex.cupCochain k
      (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (ρ_ kk).hom p q n h
        ((TopCat.singularCochainComplexMap (R := kk) (k := k) (M := kk) g).f p x) y) =
      baseProduct (P := TopPair.toSSetPair.obj P) (TopCat.toSSet.map g) p q n h
        (cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x)
          (relValues (TopPair.toSSetPair.obj P) q y) := by
  let x' : ((TopCat.toSSet.obj P.fst).chainComplex kk).X p ⟶ kk :=
    (TopCat.singularCochainComplexMap (R := kk) (k := k) (M := kk) g).f p x
  have hx' : cochainValuesEquiv k kk (TopCat.toSSet.obj P.fst) p x' =
      cochainValuesEquiv k kk (TopCat.toSSet.obj Y) p x ∘ (TopCat.toSSet.map g).app (op ⦋p⦌) :=
    funext fun σ ↦ cochainValuesEquiv_chainComplexMap k kk (TopCat.toSSet.obj P.fst)
      (TopCat.toSSet.map g) p x σ
  refine (relValues_eq_cochainValuesEquiv _).trans ?_
  refine (congrArg (cochainValuesEquiv k kk (TopCat.toSSet.obj P.fst) n)
    (TopPair.singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal
      P _ _ p q n h x' y)).trans ?_
  funext σ
  refine (SimplexCochains.values_cupCochain (ρ_ kk).hom h x'
    ((P.singularChainComplexπ kk).f q ≫ y) σ).trans ?_
  refine (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _).trans ?_
  refine (mul_comm _ _).trans ?_
  exact congrArg₂ (· * ·) (congrFun hx' _)
    (congrFun (relValues_eq_cochainValuesEquiv (P := P) y) _).symm

/-- **Products of classes.** The product `g^* u ⌣ [z]` is the class of the function
`ρ ↦ a (g ∘ front face of ρ) · z (back face of ρ)`, where `a` are the values of a cocycle of the
class `u`. -/
theorem pullbackCup_relClass {q n : ℕ} (h : p + q = n) {u : Y.singularCohomology kk k kk p}
    {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (hu : IsClassOfValues u a)
    (ha : simplexCobd _ p a = 0) (z : relCocycles k (TopPair.toSSetPair.obj P) q) :
    P.pullbackCup kk g q p n h (relClass k _ q z) u = relClass k _ n
      ⟨_, baseProduct_mem_relCocycles (P := TopPair.toSSetPair.obj P)
        (π := TopCat.toSSet.map g) h ha z.2⟩ := by
  obtain ⟨x, hx, rfl, rfl⟩ := hu
  obtain ⟨y, hy⟩ := exists_relValues_eq z.2.1
  have hy' : (relCochains k (TopPair.toSSetPair.obj P)).d q (q + 1) y = 0 :=
    (relValues_mem_relCocycles_iff y).1 (hy ▸ z.2)
  have hz : relClass k _ q z = kerClass y hy' :=
    (congrArg _ (Subtype.ext hy.symm)).trans (relClass_relValues y hy')
  let f := TopCat.singularCochainComplexMap (R := kk) (k := k) (M := kk) g
  have hfx : (P.fst.singularCochainComplex kk k kk).d p (p + 1) (f.f p x) = 0 := d_f_eq_zero f hx
  have hg : TopCat.singularCohomologyMap g p (kerClass x hx) = kerClass (f.f p x) hfx :=
    homologyMap_kerClass f x hx
  let c := TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (ρ_ kk).hom p q n h (f.f p x) y
  let C := TauCeti.ChainComplex.cupCycles k (P.rightAlexanderWhitneyDiagonal
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (ρ_ kk).hom p q n h
      ((P.fst.singularCochainComplex kk k kk).moduleCatCyclesMk (f.f p x) (p + 1)
        (CochainComplex.next ℕ p) hfx)
      ((relCochains k (TopPair.toSSetPair.obj P)).moduleCatCyclesMk y (q + 1)
        (CochainComplex.next ℕ q) hy')
  have hC : (relCochains k (TopPair.toSSetPair.obj P)).iCycles n C = c :=
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ _ _).trans
      (congrArg₂ (fun v w ↦ TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal
        (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (ρ_ kk).hom p q n h v w)
          (iCycles_moduleCatCyclesMk _ _ _ _ _ _) (iCycles_moduleCatCyclesMk _ _ _ _ _ _))
  have hC' : (relCochains k (TopPair.toSSetPair.obj P)).d n (n + 1)
      ((relCochains k (TopPair.toSSetPair.obj P)).iCycles n C) = 0 :=
    ConcreteCategory.congr_hom ((relCochains k (TopPair.toSSetPair.obj P)).iCycles_d n (n + 1)) C
  refine (TopPair.pullbackCup_apply _ _ _ _ _).trans ((congrArg₂ (fun v w ↦
    P.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ kk).hom p q n h v w) hg hz).trans ?_)
  refine (TopPair.singularCup_homologyπ k P _ _ p q n h _ _).trans ?_
  refine (homologyπ_eq_kerClass C hC').trans ((relClass_relValues _ hC').symm.trans ?_)
  refine congrArg _ (Subtype.ext
    ((congrArg (relValues (TopPair.toSSetPair.obj P) n) hC).trans ?_))
  exact (relValues_cupCochain g h x y).trans (congrArg _ hy)

end TopComb
