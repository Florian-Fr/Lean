module

public import TopComb.Homology.CrossChains
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.CrossProduct
public import TopComb.Expansion.Cochain
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Intersections by a diagonal cocycle

A relative cocycle on a product, supported on the diagonal, gives an intersection
pairing by composing with the shuffle product on singular chains. The Leibniz rule
gives the chain-cochain identity used in the overlap argument. This definition does
not require counting intersections in general position.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TensorProduct
open scoped Simplicial

namespace TopComb.TopologicalPach

open RelativeProduct

/-- The coefficient module with two elements. -/
abbrev coeffTwo := ModuleCat.of (ZMod 2) (ZMod 2)

/-- The singular chain complex with mod-two coefficients. -/
abbrev schains (X : TopCat.{0}) := (singularChains (ZMod 2)).obj X

/-- The product of two singular chains, viewed as generalized elements, projected
to a specified total degree (zero in other degrees). -/
def shufflePair {X Y : TopCat.{0}} {p q : ℕ}
    (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q)
    (n : ℕ) : coeffTwo ⊗ coeffTwo ⟶ (schains (X ⊗ Y)).X n :=
  tensorChain (schains X) (schains Y) a b n ≫
    (singularCrossProduct (ZMod 2) X Y).f n

theorem shufflePair_sum_left {X Y : TopCat.{0}} {p q : ℕ}
    {ι : Type*} (s : Finset ι) (a : ι → (coeffTwo ⟶ (schains X).X p))
    (b : coeffTwo ⟶ (schains Y).X q) (n : ℕ) :
    shufflePair (∑ i ∈ s, a i) b n = ∑ i ∈ s, shufflePair (a i) b n := by
  classical
  unfold shufflePair tensorChain
  split_ifs <;> simp [sum_tensor, Preadditive.sum_comp]

theorem shufflePair_sum_right {X Y : TopCat.{0}} {p q : ℕ}
    {ι : Type*} (s : Finset ι) (a : coeffTwo ⟶ (schains X).X p)
    (b : ι → (coeffTwo ⟶ (schains Y).X q)) (n : ℕ) :
    shufflePair a (∑ i ∈ s, b i) n = ∑ i ∈ s, shufflePair a (b i) n := by
  classical
  unfold shufflePair tensorChain
  split_ifs <;> simp [tensor_sum, Preadditive.sum_comp]

theorem shufflePair_d {X Y : TopCat.{0}} {p q i j n : ℕ}
    (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (hn : p + q = n+1)
    (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q) :
    shufflePair a b (n+1) ≫ (schains (X ⊗ Y)).d (n+1) n =
      shufflePair (a ≫ (schains X).d p i) b n +
        (-1 : ℤ)^p • shufflePair a (b ≫ (schains Y).d q j) n := by
  unfold shufflePair
  erw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
    tensorChain_d hi hj hn a b, Preadditive.add_comp, Preadditive.zsmul_comp]

theorem shufflePair_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q)
    (n : ℕ) :
    shufflePair a b n ≫ ((singularChains (ZMod 2)).map (f ⊗ₘ g)).f n =
      shufflePair (a ≫ ((singularChains (ZMod 2)).map f).f p)
        (b ≫ ((singularChains (ZMod 2)).map g).f q) n := by
  unfold shufflePair
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← singularCrossProduct_naturality,
    HomologicalComplex.comp_f, ← Category.assoc]
  exact congrArg (· ≫ _) (tensorChain_map ((singularChains (ZMod 2)).map f)
    ((singularChains (ZMod 2)).map g) a b n)

/-- Evaluation of a cochain on a shuffle product of unit chains. -/
def intersectionEval {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q) : ZMod 2 :=
  (shufflePair a b d ≫ U) ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2))

theorem intersectionEval_sum_left {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    {ι : Type*} (s : Finset ι) (a : ι → (coeffTwo ⟶ (schains X).X p))
    (b : coeffTwo ⟶ (schains Y).X q) :
    intersectionEval U (∑ i ∈ s, a i) b = ∑ i ∈ s, intersectionEval U (a i) b := by
  unfold intersectionEval
  rw [shufflePair_sum_left, Preadditive.sum_comp]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]

theorem intersectionEval_sum_right {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    {ι : Type*} (s : Finset ι) (a : coeffTwo ⟶ (schains X).X p)
    (b : ι → (coeffTwo ⟶ (schains Y).X q)) :
    intersectionEval U a (∑ i ∈ s, b i) = ∑ i ∈ s, intersectionEval U a (b i) := by
  unfold intersectionEval
  rw [shufflePair_sum_right, Preadditive.sum_comp]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- The intersections of the boundary in either argument agree over F₂.
This is the chain-cochain identity, directly from the cocycle identity and the
shuffle boundary formula. -/
theorem intersectionEval_boundary {X Y : TopCat.{0}} {p q d : ℕ}
    (hpq : p + q = d+1) (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (hU : (schains (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q) :
    intersectionEval U (a ≫ (schains X).d p ((ComplexShape.down ℕ).next p)) b =
      intersectionEval U a (b ≫ (schains Y).d q ((ComplexShape.down ℕ).next q)) := by
  have h := congrArg (· ≫ U) (shufflePair_d rfl rfl hpq a b)
  rw [Category.assoc, hU, comp_zero, Preadditive.add_comp, Preadditive.zsmul_comp] at h
  have h' := congrArg (fun g : coeffTwo ⊗ coeffTwo ⟶ coeffTwo =>
    g ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2))) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h'
  change 0 = intersectionEval U (a ≫ (schains X).d p _) b +
    (-1 : ℤ)^p • intersectionEval U a (b ≫ (schains Y).d q _) at h'
  have hsign : ∀ z : ZMod 2, (-1 : ℤ)^p • z = z := by
    intro z
    rw [zsmul_eq_mul, Int.cast_pow]
    have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [hneg, one_pow, one_mul]
  rw [hsign] at h'
  have hsum := add_eq_zero_iff_eq_neg.mp h'.symm
  have hneg (z : ZMod 2) : -z = z := by
    exact (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero z)).symm
  rwa [hneg] at hsum

/-- The complement of the diagonal in the topological product. -/
def diagonalComplement (M : TopCat.{0}) : Set (M ⊗ M : TopCat) := {z | z.1 ≠ z.2}

/-- The square of a space relative to the complement of its diagonal. -/
abbrev diagPair (M : TopCat.{0}) := TopPair.ofSubset (diagonalComplement M)

/-- The inclusion of the complement of the diagonal in the square. -/
abbrev diagIncl (M : TopCat.{0}) :
    TopCat.of (diagonalComplement M) ⟶ M ⊗ M :=
  TopCat.ofHom (ContinuousMap.subtypeVal (diagonalComplement M))

/-- The relative mod-two cochains of the square and the complement of its diagonal. -/
abbrev diagCochains (M : TopCat.{0}) :=
  ((diagPair M).singularChainComplex coeffTwo).linearYonedaObj (ZMod 2) coeffTwo

/-- A representative of a relative diagonal cohomology class, viewed as an absolute
cochain. -/
def diagonalRepresentative (M : TopCat.{0}) (d : ℕ)
    (u : (diagCochains M).cycles d) : (schains (M ⊗ M)).X d ⟶ coeffTwo :=
  ((diagPair M).singularChainComplexπ coeffTwo).f d ≫ (diagCochains M).iCycles d u

theorem diagonalRepresentative_cocycle (M : TopCat.{0}) (d : ℕ)
    (u : (diagCochains M).cycles d) :
    (schains (M ⊗ M)).d (d+1) d ≫ diagonalRepresentative M d u = 0 := by
  have h := (diagCochains M).moduleCat_d_iCycles_apply d (d+1) u
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply] at h
  unfold diagonalRepresentative
  erw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, h, comp_zero]

theorem diagonalRepresentative_relative (M : TopCat.{0}) (d : ℕ)
    (u : (diagCochains M).cycles d) :
    ((singularChains (ZMod 2)).map (diagIncl M)).f d ≫ diagonalRepresentative M d u = 0 := by
  unfold diagonalRepresentative
  have h := (TopPair.toSSetPair.obj (diagPair M)).chainComplex_condition_f coeffTwo d
  erw [← Category.assoc, h, zero_comp]

/-- The shuffle pairing vanishes whenever both chains are supported in disjoint
subspaces. The vanishing follows from the relative cocycle condition, not from any
general-position assumption. -/
theorem intersectionEval_of_disjoint_maps {M X Y : TopCat.{0}} {p q d : ℕ}
    (f : X ⟶ M) (g : Y ⟶ M) (hdis : Disjoint (Set.range f) (Set.range g))
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl M)).f d ≫ U = 0)
    (a : coeffTwo ⟶ (schains X).X p) (b : coeffTwo ⟶ (schains Y).X q) :
    intersectionEval U (a ≫ ((singularChains (ZMod 2)).map f).f p)
      (b ≫ ((singularChains (ZMod 2)).map g).f q) = 0 := by
  let l : X ⊗ Y ⟶ TopCat.of (diagonalComplement M) :=
    TopCat.ofHom ⟨fun z => ⟨(f z.1, g z.2), by
      intro h
      exact Set.disjoint_left.1 hdis ⟨z.1, rfl⟩ ⟨z.2, h.symm⟩⟩, by fun_prop⟩
  have hl : l ≫ diagIncl M = f ⊗ₘ g := by
    ext z <;> rfl
  unfold intersectionEval
  rw [← shufflePair_map, Category.assoc, ← hl, Functor.map_comp,
    HomologicalComplex.comp_f, Category.assoc, hU, comp_zero, comp_zero]
  rfl

/-- In particular, the relative diagonal pairing can be nonzero only if the
images of the two singular simplices meet. -/
theorem intersectionEval_simplex_support {M : TopCat.{0}} {p q d : ℕ}
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl M)).f d ≫ U = 0)
    (a : (TopCat.toSSet.obj M) _⦋p⦌) (b : (TopCat.toSSet.obj M) _⦋q⦌)
    (hnz : intersectionEval U ((TopCat.toSSet.obj M).ιChainComplex a)
      ((TopCat.toSSet.obj M).ιChainComplex b) ≠ 0) :
    (Set.range (M.toSSetObjEquiv _ a) ∩ Set.range (M.toSSetObjEquiv _ b)).Nonempty := by
  classical
  let A := Set.range (M.toSSetObjEquiv _ a)
  let B := Set.range (M.toSSetObjEquiv _ b)
  change (A ∩ B).Nonempty
  by_contra h
  have hd : Disjoint A B := Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 h)
  let f : TopCat.of A ⟶ M := TopCat.ofHom (ContinuousMap.subtypeVal A)
  let g : TopCat.of B ⟶ M := TopCat.ofHom (ContinuousMap.subtypeVal B)
  obtain ⟨a', ha'⟩ : a ∈ Set.range ((TopCat.toSSet.map f).app _) :=
    (TopCat.mem_range_toSSet_subtypeVal_iff A _ a).2 (by exact Set.Subset.rfl)
  obtain ⟨b', hb'⟩ : b ∈ Set.range ((TopCat.toSSet.map g).app _) :=
    (TopCat.mem_range_toSSet_subtypeVal_iff B _ b).2 (by exact Set.Subset.rfl)
  have ha : ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex a') ≫
      ((singularChains (ZMod 2)).map f).f p = (TopCat.toSSet.obj M).ιChainComplex a := by
    rw [← ha']
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  have hb : ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex b') ≫
      ((singularChains (ZMod 2)).map g).f q = (TopCat.toSSet.obj M).ιChainComplex b := by
    rw [← hb']
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  have hd' : Disjoint (Set.range f) (Set.range g) := hd.mono
    (by rintro x ⟨z, rfl⟩; exact z.property)
    (by rintro x ⟨z, rfl⟩; exact z.property)
  exact hnz (ha ▸ hb ▸ intersectionEval_of_disjoint_maps f g hd' U hU
    ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex a')
    ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex b'))

end TopComb.TopologicalPach
