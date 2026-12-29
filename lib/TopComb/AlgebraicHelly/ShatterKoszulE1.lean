module

public import TopComb.AlgebraicHelly.ShatterSupportHomology

/-! # First page of the fixed-degree Koszul bicomplex

Each vertical column is the product over exterior slots and exponent
vectors of the cochain complexes on the corresponding supports.
The comparison is given by coordinate evaluation, which is bijective
in each degree. Thus its cohomology, and the first page, identify
with the product of the support cohomology spaces.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex TopComb.Leray.ShatterKoszul

universe u v w z
namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type w} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F] [CharP F 2]
    (C : ShatterRestrictionCochains.{w,v,w} ι F)
    {J : Type w} [DecidableEq J] [Fintype J]

/-- The exterior-clique and exponent coordinate labels. -/
abbrev KoszulCoefficientIndex (J : Type w) (ι : Type w) (e k : ℕ) :=
  {I : Finset J // I.card=e} × RestrictionDiagram.DegreeExponent (ι := ι) k

/-- The value in a Koszul coefficient group at a single exterior
slot and exponent. -/
def groupEval (e k : ℕ) (q : ℤ) (s : KoszulCoefficientIndex J ι e k) :
    (C.D q).LinearKoszulGroup J e k →ₗ[F] (C.D q).V s.2.1.support where
  toFun x := x.1 s.1.1 s.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [CharP F 2] [DecidableEq J] [Fintype J] in
omit [DecidableEq ι] in
/-- The joint evaluation of a homogeneous Koszul group is bijective:
extend by zero on exterior subsets of the wrong size. -/
theorem groupEval_bijective (e k : ℕ) (q : ℤ) :
    Function.Bijective (fun x : (C.D q).LinearKoszulGroup J e k =>
      fun s : KoszulCoefficientIndex J ι e k => C.groupEval e k q s x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext I a
    by_cases hI : I.card=e
    · exact congrFun h (⟨I,hI⟩,a)
    · rw [x.2 I hI,y.2 I hI]
  · intro y
    let x : (C.D q).LinearKoszulArray J k := fun I a =>
      if hI : I.card=e then y (⟨I,hI⟩,a) else 0
    have hx : x ∈ (C.D q).LinearKoszulGroup J e k := by
      intro I hI
      funext a
      change (if h : I.card=e then y (⟨I,h⟩,a) else (0 : (C.D q).V a.1.support)) =
        (0 : (C.D q).V a.1.support)
      rw [dite_eq_right hI]
    refine ⟨⟨x,hx⟩,?_⟩
    funext s
    change x s.1.1 s.2 = y s
    simp [x,s.1.2]

/-- The coefficient evaluation from the fixed-degree vertical column. -/
def columnTermEval (b : J → ι → F) (N e k : ℕ) (hN : e+k=N)
    (q : ℤ) (s : KoszulCoefficientIndex J ι e k) :
    ((C.linearKoszulBicomplex b N).verticalColumn (-(e : ℤ))).X q →ₗ[F]
      (C.D q).V s.2.1.support :=
  (C.groupEval e k q s).comp ((C.fixedGroupEquiv N e k hN q).toLinearMap.comp
    ((C.linearKoszulBicomplex b N).columnEvalEquivAt (-(e : ℤ)) q (q-(e : ℤ)) (by omega)).toLinearMap)

/-- Joint evaluation is termwise bijective for the vertical column. -/
theorem columnTermEval_bijective (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ) :
    Function.Bijective (fun x : ((C.linearKoszulBicomplex b N).verticalColumn (-(e : ℤ))).X q =>
      fun s : KoszulCoefficientIndex J ι e k => C.columnTermEval b N e k hN q s x) := by
  let B := C.linearKoszulBicomplex b N
  let a := B.columnEvalEquivAt (-(e : ℤ)) q (q-(e : ℤ)) (by omega)
  let c := C.fixedGroupEquiv (J := J) N e k hN q
  exact (C.groupEval_bijective (J := J) e k q).comp (c.bijective.comp a.bijective)

/-- Chain map from a vertical Koszul column to one support complex. -/
def columnSupportEval (b : J → ι → F) (N e k : ℕ) (hN : e+k=N)
    (s : KoszulCoefficientIndex J ι e k) :
    (C.linearKoszulBicomplex b N).verticalColumn (-(e : ℤ)) ⟶ C.supportComplex s.2.1.support where
  f q := ModuleCat.ofHom (C.columnTermEval b N e k hN q s)
  comm' n m hn := by
    have he : n=m-1 := by change n+1=m at hn; omega
    subst n
    rw [supportComplex_d_prev]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let B := C.linearKoszulBicomplex b N
    let p : ℤ := -(e : ℤ)
    have hd := B.columnEvalEquivAt_d p m ((m-1)+p) (m+p) (by omega) (by omega) x
    have hh := congrArg (fun y : B.V p m => C.groupEval e k m s
      (C.fixedGroupEquiv N e k hN m y)) hd
    exact hh.symm

/-- Exact first-page identification with the product of support
cohomology groups for every homogeneous column p=-e. -/
def firstPageSupportEquiv (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ) :
    ((C.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X (-(e : ℤ),q) ≃ₗ[F]
      (∀ s : KoszulCoefficientIndex J ι e k, (C.supportComplex s.2.1.support).homology q) :=
  ((C.linearKoszulBicomplex b N).firstPageVerticalEquiv (-(e : ℤ)) q).trans
    (shatterHomologyProductEquiv (C.columnSupportEval b N e k hN)
      (C.columnTermEval_bijective b N e k hN) q)

variable {C} {C' : ShatterRestrictionCochains.{w,v,w} ι F}

/-- Coordinate evaluations commute with coefficient-stage maps. -/
theorem columnSupportEval_natural (f : ShatterRestrictionCochains.Hom C C')
    (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (s : KoszulCoefficientIndex J ι e k) :
    (f.linearKoszulMap b N).verticalColumnMap (-(e : ℤ)) ≫ C'.columnSupportEval b N e k hN s =
      C.columnSupportEval b N e k hN s ≫ f.supportMap s.2.1.support := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The first-page map is coordinatewise support cohomology. -/
theorem firstPageSupportEquiv_natural (f : ShatterRestrictionCochains.Hom C C')
    (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ)
    (x : ((C.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X (-(e : ℤ),q))
    (s : KoszulCoefficientIndex J ι e k) :
    C'.firstPageSupportEquiv b N e k hN q
      ((f.linearKoszulSpectralMap b N).hom 1 zero_le_one |>.f (-(e : ℤ),q) |>.hom x) s =
      homologyMap (f.supportMap s.2.1.support) q (C.firstPageSupportEquiv b N e k hN q x s) := by
  change homologyMap (C'.columnSupportEval b N e k hN s) q
    ((C'.linearKoszulBicomplex b N).firstPageVerticalEquiv (-(e : ℤ)) q
      (((f.linearKoszulMap b N).spectralMap.hom 1 zero_le_one).f (-(e : ℤ),q) x)) =
      homologyMap (f.supportMap s.2.1.support) q
        (homologyMap (C.columnSupportEval b N e k hN s) q
          ((C.linearKoszulBicomplex b N).firstPageVerticalEquiv (-(e : ℤ)) q x))
  rw [(f.linearKoszulMap b N).firstPageVerticalEquiv_natural,← ModuleCat.comp_apply,
    ← homologyMap_comp,columnSupportEval_natural,homologyMap_comp,ModuleCat.comp_apply]

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
