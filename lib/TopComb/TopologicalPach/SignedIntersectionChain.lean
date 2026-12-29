module

public import TopComb.TopologicalPach.IntersectionChain
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.CrossProduct
public import TopComb.Expansion.Cochain
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-! # Signed singular intersections over an arbitrary coefficient ring
The shuffle boundary identity retains its Koszul sign. The relative diagonal
representative and all support arguments work over arbitrary commutative rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TensorProduct
open scoped Simplicial

namespace TopComb.TopologicalPach

open RelativeProduct

/-- The ring `R` as a module over itself: the coefficients of the chains below. -/
abbrev fieldCoeff (R : Type) [CommRing R] := ModuleCat.of R R

/-- The singular chain complex of `X` with coefficients in `R`. -/
abbrev fieldChains (R : Type) [CommRing R] (X : TopCat.{0}) := (singularChains R).obj X

variable {R : Type} [CommRing R]

set_option backward.isDefEq.respectTransparency false

/-- The product of two singular chains, viewed as generalized elements, projected
to a specified total degree (zero in other degrees). -/
def fieldShufflePair {X Y : TopCat.{0}} {p q : ℕ}
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q)
    (n : ℕ) : (fieldCoeff R) ⊗ (fieldCoeff R) ⟶ (fieldChains R (X ⊗ Y)).X n :=
  tensorChain (fieldChains R X) (fieldChains R Y) a b n ≫
    (singularCrossProduct R X Y).f n

theorem fieldShufflePair_sum_left {X Y : TopCat.{0}} {p q : ℕ}
    {ι : Type*} (s : Finset ι) (a : ι → ((fieldCoeff R) ⟶ (fieldChains R X).X p))
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) (n : ℕ) :
    fieldShufflePair (∑ i ∈ s, a i) b n = ∑ i ∈ s, fieldShufflePair (a i) b n := by
  classical
  unfold fieldShufflePair tensorChain
  split_ifs <;> simp [sum_tensor, Preadditive.sum_comp]

theorem fieldShufflePair_sum_right {X Y : TopCat.{0}} {p q : ℕ}
    {ι : Type*} (s : Finset ι) (a : (fieldCoeff R) ⟶ (fieldChains R X).X p)
    (b : ι → ((fieldCoeff R) ⟶ (fieldChains R Y).X q)) (n : ℕ) :
    fieldShufflePair a (∑ i ∈ s, b i) n = ∑ i ∈ s, fieldShufflePair a (b i) n := by
  classical
  unfold fieldShufflePair tensorChain
  split_ifs <;> simp [tensor_sum, Preadditive.sum_comp]

theorem fieldShufflePair_d {X Y : TopCat.{0}} {p q i j n : ℕ}
    (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (hn : p + q = n+1)
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) :
    fieldShufflePair a b (n+1) ≫ (fieldChains R (X ⊗ Y)).d (n+1) n =
      fieldShufflePair (a ≫ (fieldChains R X).d p i) b n +
        (-1 : ℤ)^p • fieldShufflePair a (b ≫ (fieldChains R Y).d q j) n := by
  unfold fieldShufflePair
  erw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
    tensorChain_d hi hj hn a b, Preadditive.add_comp, Preadditive.zsmul_comp]

theorem fieldShufflePair_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q)
    (n : ℕ) :
    fieldShufflePair a b n ≫ ((singularChains R).map (f ⊗ₘ g)).f n =
      fieldShufflePair (a ≫ ((singularChains R).map f).f p)
        (b ≫ ((singularChains R).map g).f q) n := by
  unfold fieldShufflePair
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← singularCrossProduct_naturality,
    HomologicalComplex.comp_f, ← Category.assoc]
  exact congrArg (· ≫ _) (tensorChain_map ((singularChains R).map f)
    ((singularChains R).map g) a b n)

/-- Evaluation of a cochain on a shuffle product of unit chains. -/
def fieldIntersectionEval {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) : R :=
  (fieldShufflePair a b d ≫ U) ((1 : R) ⊗ₜ[R] (1 : R))

theorem fieldIntersectionEval_sum_left {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    {ι : Type*} (s : Finset ι) (a : ι → ((fieldCoeff R) ⟶ (fieldChains R X).X p))
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) :
    fieldIntersectionEval U (∑ i ∈ s, a i) b = ∑ i ∈ s, fieldIntersectionEval U (a i) b := by
  unfold fieldIntersectionEval
  rw [fieldShufflePair_sum_left, Preadditive.sum_comp]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]

theorem fieldIntersectionEval_sum_right {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    {ι : Type*} (s : Finset ι) (a : (fieldCoeff R) ⟶ (fieldChains R X).X p)
    (b : ι → ((fieldCoeff R) ⟶ (fieldChains R Y).X q)) :
    fieldIntersectionEval U a (∑ i ∈ s, b i) = ∑ i ∈ s, fieldIntersectionEval U a (b i) := by
  unfold fieldIntersectionEval
  rw [fieldShufflePair_sum_right, Preadditive.sum_comp]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- Scaling the first singular chain scales its intersection evaluation. -/
theorem fieldIntersectionEval_smul_left {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ fieldCoeff R) (c : R)
    (a : fieldCoeff R ⟶ (fieldChains R X).X p) (b : fieldCoeff R ⟶ (fieldChains R Y).X q) :
    fieldIntersectionEval U (c • a) b = c * fieldIntersectionEval U a b := by
  unfold fieldIntersectionEval fieldShufflePair tensorChain
  split_ifs
  · rename_i h
    let T := ιTensorObj (fieldChains R X) (fieldChains R Y) p q d h ≫
      (singularCrossProduct R X Y).f d ≫ U
    change T ((c • a) 1 ⊗ₜ[R] b 1) = c * T (a 1 ⊗ₜ[R] b 1)
    rw [show (c • a) 1 = c • a 1 by rfl, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  · simp

/-- Scaling the second singular chain scales its intersection evaluation. -/
theorem fieldIntersectionEval_smul_right {X Y : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ fieldCoeff R) (c : R)
    (a : fieldCoeff R ⟶ (fieldChains R X).X p) (b : fieldCoeff R ⟶ (fieldChains R Y).X q) :
    fieldIntersectionEval U a (c • b) = c * fieldIntersectionEval U a b := by
  unfold fieldIntersectionEval fieldShufflePair tensorChain
  split_ifs
  · rename_i h
    let T := ιTensorObj (fieldChains R X) (fieldChains R Y) p q d h ≫
      (singularCrossProduct R X Y).f d ≫ U
    change T (a 1 ⊗ₜ[R] (c • b) 1) = c * T (a 1 ⊗ₜ[R] b 1)
    rw [show (c • b) 1 = c • b 1 by rfl, TensorProduct.tmul_smul, map_smul, smul_eq_mul]
  · simp

/-- The signed relation between boundary intersections.
This is the chain-cochain identity, directly from the cocycle identity and the
shuffle boundary formula. -/
theorem fieldIntersectionEval_boundary {X Y : TopCat.{0}} {p q d : ℕ}
    (hpq : p + q = d+1) (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) :
    fieldIntersectionEval U (a ≫ (fieldChains R X).d p ((ComplexShape.down ℕ).next p)) b =
      (-1 : ℤ)^(p+1) • fieldIntersectionEval U a (b ≫ (fieldChains R Y).d q ((ComplexShape.down ℕ).next q)) := by
  have h := congrArg (· ≫ U) (fieldShufflePair_d rfl rfl hpq a b)
  rw [Category.assoc, hU, comp_zero, Preadditive.add_comp, Preadditive.zsmul_comp] at h
  have h' := congrArg (fun g : (fieldCoeff R) ⊗ (fieldCoeff R) ⟶ (fieldCoeff R) =>
    g ((1 : R) ⊗ₜ[R] (1 : R))) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h'
  change 0 = fieldIntersectionEval U (a ≫ (fieldChains R X).d p _) b +
    (-1 : ℤ)^p • fieldIntersectionEval U a (b ≫ (fieldChains R Y).d q _) at h'
  rw [pow_succ, mul_zsmul, neg_one_zsmul, smul_neg]
  exact add_eq_zero_iff_eq_neg.mp h'.symm

/-- The relative singular cochains of `M × M` modulo the complement of the diagonal. -/
abbrev fieldDiagCochains (R : Type) [CommRing R] (M : TopCat.{0}) :=
  ((diagPair M).singularChainComplex (fieldCoeff R)).linearYonedaObj R (fieldCoeff R)

/-- A representative of a relative diagonal cohomology class, viewed as an absolute
cochain. -/
def fieldDiagonalRepresentative (M : TopCat.{0}) (d : ℕ)
    (u : (fieldDiagCochains R M).cycles d) : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R) :=
  ((diagPair M).singularChainComplexπ (fieldCoeff R)).f d ≫ (fieldDiagCochains R M).iCycles d u

theorem fieldDiagonalRepresentative_cocycle (M : TopCat.{0}) (d : ℕ)
    (u : (fieldDiagCochains R M).cycles d) :
    (fieldChains R (M ⊗ M)).d (d+1) d ≫ fieldDiagonalRepresentative M d u = 0 := by
  have h := (fieldDiagCochains R M).moduleCat_d_iCycles_apply d (d+1) u
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply] at h
  unfold fieldDiagonalRepresentative
  erw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, h, comp_zero]

theorem fieldDiagonalRepresentative_relative (M : TopCat.{0}) (d : ℕ)
    (u : (fieldDiagCochains R M).cycles d) :
    ((singularChains R).map (diagIncl M)).f d ≫ fieldDiagonalRepresentative M d u = 0 := by
  unfold fieldDiagonalRepresentative
  have h := (TopPair.toSSetPair.obj (diagPair M)).chainComplex_condition_f (fieldCoeff R) d
  erw [← Category.assoc, h, zero_comp]

/-- The shuffle pairing vanishes whenever both chains are supported in disjoint
subspaces. The vanishing follows from the relative cocycle condition, not from any
general-position assumption. -/
theorem fieldIntersectionEval_of_disjoint_maps {M X Y : TopCat.{0}} {p q d : ℕ}
    (f : X ⟶ M) (g : Y ⟶ M) (hdis : Disjoint (Set.range f) (Set.range g))
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (hU : ((singularChains R).map (diagIncl M)).f d ≫ U = 0)
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X p) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X q) :
    fieldIntersectionEval U (a ≫ ((singularChains R).map f).f p)
      (b ≫ ((singularChains R).map g).f q) = 0 := by
  let l : X ⊗ Y ⟶ TopCat.of (diagonalComplement M) :=
    TopCat.ofHom ⟨fun z => ⟨(f z.1, g z.2), by
      intro h
      exact Set.disjoint_left.1 hdis ⟨z.1, rfl⟩ ⟨z.2, h.symm⟩⟩, by fun_prop⟩
  have hl : l ≫ diagIncl M = f ⊗ₘ g := by
    ext z <;> rfl
  unfold fieldIntersectionEval
  rw [← fieldShufflePair_map, Category.assoc, ← hl, Functor.map_comp,
    HomologicalComplex.comp_f, Category.assoc, hU, comp_zero, comp_zero]
  rfl

/-- In particular, the relative diagonal pairing can be nonzero only if the
images of the two singular simplices meet. -/
theorem fieldIntersectionEval_simplex_support {M : TopCat.{0}} {p q d : ℕ}
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (hU : ((singularChains R).map (diagIncl M)).f d ≫ U = 0)
    (a : (TopCat.toSSet.obj M) _⦋p⦌) (b : (TopCat.toSSet.obj M) _⦋q⦌)
    (hnz : fieldIntersectionEval U ((TopCat.toSSet.obj M).ιChainComplex a)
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
      ((singularChains R).map f).f p = (TopCat.toSSet.obj M).ιChainComplex a := by
    rw [← ha']
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  have hb : ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex b') ≫
      ((singularChains R).map g).f q = (TopCat.toSSet.obj M).ιChainComplex b := by
    rw [← hb']
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  have hd' : Disjoint (Set.range f) (Set.range g) := hd.mono
    (by rintro x ⟨z, rfl⟩; exact z.property)
    (by rintro x ⟨z, rfl⟩; exact z.property)
  exact hnz (ha ▸ hb ▸ fieldIntersectionEval_of_disjoint_maps f g hd' U hU
    ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex a')
    ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex b'))

end TopComb.TopologicalPach
