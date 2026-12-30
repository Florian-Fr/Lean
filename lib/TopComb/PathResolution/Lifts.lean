module

public import TopComb.PathResolution.Path

/-!
# The lifts and the correction in the path construction

The input data are the dimensions, staircases and facet lists of §2 of arXiv:2512.08652.
For each incidence the zeroth lift can use any available copy of the facet. The first
lift and the correction are obtained by filling the defects with paths as in §4.
-/

@[expose] public section

noncomputable section

namespace TopComb.PathResolution

open BigradedReduction (Grade)

variable {I : Type}

/-- The mod-two boundary matrix in the basis of cells. -/
def cellularBoundary (faces : I → Finset I) : Vec I →ₗ[K] Vec I :=
  columns fun σ ↦ ∑ τ ∈ faces σ, unit τ

/-- Bifiltered chain complex in the data representation of §2 of arXiv:2512.08652.
The facets are the support of the corresponding boundary column. -/
structure Bifiltration (I : Type) where
  /-- Dimensions and staircase data of the cells. -/
  shape : Staircase I
  /-- Nonzero entries of each boundary column over `ℤ/2`. -/
  faces : I → Finset I
  dimension (σ τ : I) : τ ∈ faces σ → shape.degree τ = shape.degree σ - 1
  filtered (σ τ : I) : τ ∈ faces σ → ∀ j, shape.present τ (shape.grade σ j)
  square (x : Vec I) : cellularBoundary faces (cellularBoundary faces x) = 0

namespace Bifiltration

variable (B : Bifiltration I)

/-- The input chain complex `C•`. -/
def chains : Chains (Vec I) where
  space := B.shape.cells
  mono := B.shape.cells_mono
  d := cellularBoundary B.faces
  lowers {i s x} hx := by
    refine map_supported _ (fun σ hσ ↦ ?_) hx
    obtain ⟨hd, j, hj⟩ := hσ
    rw [cellularBoundary, columns_unit]
    refine Submodule.sum_mem _ fun τ hτ ↦ ?_
    obtain ⟨k, hk⟩ := B.filtered σ τ hτ j
    exact Finsupp.single_mem_supported K _
      ⟨(B.dimension σ τ hτ).trans (congrArg (· - 1) hd), k, hk.trans hj⟩
  square := B.square

/-- The support of a cell in the input chain group of degree `i`. -/
def support (i : ℤ) (σ : {a // B.shape.degree a = i}) : Set Grade :=
  {s | B.shape.present σ.val s}

/-- Available coordinates are precisely the degree-`i` cells whose upsets contain `s`. -/
def cellLabels (i : ℤ) (s : Grade) :
    {σ // B.shape.degree σ = i ∧ B.shape.present σ s} ≃ {σ // s ∈ B.support i σ} where
  toFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  invFun σ := ⟨σ.1, σ.1.2, σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of the input at each grade. -/
def cellBasis (i : ℤ) (s : Grade) :
    Module.Basis {σ // s ∈ B.support i σ} K (B.shape.cells i s) :=
  (units {σ | B.shape.degree σ = i ∧ B.shape.present σ s}).reindex (B.cellLabels i s)

theorem cellBasis_val (i : ℤ) (s : Grade) (a : {σ // s ∈ B.support i σ}) :
    (B.cellBasis i s a).val = unit a.1.1 := by
  unfold cellBasis Staircase.cells
  rw [Module.Basis.reindex_apply, units_val]
  rfl

/-- Decomposition of the input as the direct sum of its upset modules, as in
§2 of arXiv:2512.08652. -/
def cellDecomposition (i : ℤ) :
    PersistenceModules.IntervalDecomposition (B.chains.group i) (B.support i) where
  basis s := B.cellBasis i s
  map_basis_of_mem {s t} _ a hs ht :=
    Subtype.ext ((B.cellBasis_val i s ⟨a, hs⟩).trans (B.cellBasis_val i t ⟨a, ht⟩).symm)
  map_basis_of_notMem h _ hs ht := by
    obtain ⟨j, hj⟩ := hs
    exact (ht ⟨j, hj.trans h⟩).elim

/-- A choice of copy for each facet in each generator column of `f⁰`. Only the
values on the listed facets enter the matrices. -/
structure Selection where
  /-- Index of the chosen copy of the facet. -/
  index (g : B.shape.Gen) (τ : I) : Fin (B.shape.last τ + 1)
  le (g : B.shape.Gen) (τ : I) : τ ∈ B.faces g.1 →
    B.shape.grade τ (index g τ) ≤ B.shape.birth g

/-- Selections exist by the support condition on facets. -/
def select : B.Selection where
  index g τ := B.shape.representative (B.shape.birth g) τ
  le g τ h := B.shape.representative_le (B.filtered g.1 τ h g.2)

namespace Selection

variable {B} (P : B.Selection)

/-- The zeroth lift `f⁰`. -/
def zeroth : Vec B.shape.Gen →ₗ[K] Vec B.shape.Gen :=
  columns fun g ↦ ∑ τ ∈ B.faces g.1, unit (I := B.shape.Gen) ⟨τ, P.index g τ⟩

theorem zeroth_unit (g : B.shape.Gen) :
    P.zeroth (unit g) = ∑ τ ∈ B.faces g.1, unit (I := B.shape.Gen) ⟨τ, P.index g τ⟩ :=
  columns_unit _ _

theorem zeroth_mem {i : ℤ} {s : Grade} {x : Vec B.shape.Gen}
    (hx : x ∈ B.shape.generators i s) : P.zeroth x ∈ B.shape.generators (i - 1) s := by
  refine map_supported _ (fun g hg ↦ ?_) hx
  rw [zeroth_unit]
  refine Submodule.sum_mem _ fun τ hτ ↦ ?_
  exact unit_mem_piece ((B.dimension _ _ hτ).trans (congrArg (· - 1) hg.1))
    ((P.le g τ hτ).trans hg.2)

theorem aug_zeroth (x : Vec B.shape.Gen) :
    B.shape.aug (P.zeroth x) = B.chains.d (B.shape.aug x) := by
  suffices B.shape.aug.comp P.zeroth = B.chains.d.comp B.shape.aug from
    LinearMap.congr_fun this x
  apply eq_of_unit
  intro g
  simp only [LinearMap.comp_apply, zeroth_unit, map_sum, Staircase.aug_unit, chains,
    cellularBoundary, columns_unit]

/-- The first lift `f¹` joins the lifted endpoints of each relation. -/
def first : Vec B.shape.Rel →ₗ[K] Vec B.shape.Rel :=
  B.shape.fill.comp (P.zeroth.comp B.shape.incidence)

/-- The correction `h⁰` fills the square of `f⁰`. -/
def correction : Vec B.shape.Gen →ₗ[K] Vec B.shape.Rel :=
  B.shape.fill.comp (P.zeroth.comp P.zeroth)

/-- Each summand of a first-lift column is the path in the corresponding facet. -/
theorem first_unit (r : B.shape.Rel) :
    P.first (unit r) = ∑ τ ∈ B.faces r.1, B.shape.path τ
      (P.index (B.shape.left r) τ) (P.index (B.shape.right r) τ) := by
  rw [first, LinearMap.comp_apply, LinearMap.comp_apply, Staircase.incidence_unit,
    map_add, zeroth_unit, zeroth_unit]
  change B.shape.fill ((∑ τ ∈ B.faces r.1,
    unit (I := B.shape.Gen) ⟨τ, P.index (B.shape.left r) τ⟩) +
    ∑ τ ∈ B.faces r.1, unit (I := B.shape.Gen) ⟨τ, P.index (B.shape.right r) τ⟩) = _
  rw [← Finset.sum_add_distrib, map_sum]
  rfl

theorem aug_square (x : Vec B.shape.Gen) :
    B.shape.aug (P.zeroth (P.zeroth x)) = 0 := by
  rw [aug_zeroth, aug_zeroth, Chains.square]

/-- In a correction column, connect every two-step image to one representative
of its cell. The terms at that representative cancel by `∂² = 0`. -/
theorem correction_unit (g : B.shape.Gen) :
    P.correction (unit g) = ∑ τ ∈ B.faces g.1, ∑ ρ ∈ B.faces τ,
      B.shape.path ρ (P.index ⟨τ, P.index g τ⟩ ρ)
        (B.shape.representative (B.shape.birth g) ρ) := by
  let S := B.shape.sectionAt (B.shape.birth g)
  let f := B.shape.fill.comp (LinearMap.id + S.comp B.shape.aug)
  have h : P.correction (unit g) = f (P.zeroth (P.zeroth (unit g))) := by
    simp only [f, correction, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      aug_square, map_zero, add_zero]
  rw [h, zeroth_unit, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [zeroth_unit, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [f, S, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    Staircase.aug_unit, Staircase.sectionAt, columns_unit, Staircase.path]

/-- For any expression of a defect as a sum of pairs, the correction is the
sum of the corresponding paths, as in step 3 of §4 of arXiv:2512.08652. -/
theorem correction_eq_of_pairs {J : Type} (S : Finset J) (σ : J → I)
    (j k : (a : J) → Fin (B.shape.last (σ a) + 1)) {x : Vec B.shape.Gen}
    (h : P.zeroth (P.zeroth x) = ∑ a ∈ S, (unit ⟨σ a, j a⟩ + unit ⟨σ a, k a⟩)) :
    P.correction x = ∑ a ∈ S, B.shape.path (σ a) (j a) (k a) := by
  rw [correction, LinearMap.comp_apply, LinearMap.comp_apply, h, map_sum]
  rfl

theorem first_mem {i : ℤ} {s : Grade} {r : Vec B.shape.Rel}
    (hr : r ∈ B.shape.relations i s) : P.first r ∈ B.shape.relations (i - 1) s := by
  refine B.shape.fill_mem (P.zeroth_mem (B.shape.incidence_mem hr)) ?_
  rw [LinearMap.comp_apply, aug_zeroth, Staircase.aug_incidence, map_zero]

theorem correction_mem {i : ℤ} {s : Grade} {x : Vec B.shape.Gen}
    (hx : x ∈ B.shape.generators i s) :
    P.correction x ∈ B.shape.relations (i - 1 - 1) s :=
  B.shape.fill_mem (P.zeroth_mem (P.zeroth_mem hx)) (P.aug_square x)

theorem incidence_first (r : Vec B.shape.Rel) :
    B.shape.incidence (P.first r) = P.zeroth (B.shape.incidence r) := by
  refine B.shape.incidence_fill ?_
  rw [LinearMap.comp_apply, aug_zeroth, Staircase.aug_incidence, map_zero]

theorem incidence_correction (x : Vec B.shape.Gen) :
    B.shape.incidence (P.correction x) = P.zeroth (P.zeroth x) :=
  B.shape.incidence_fill (P.aug_square x)

theorem correction_incidence (r : Vec B.shape.Rel) :
    P.correction (B.shape.incidence r) = P.first (P.first r) := by
  apply B.shape.incidence_injective
  rw [incidence_correction, incidence_first, incidence_first]

theorem correction_zeroth (x : Vec B.shape.Gen) :
    P.correction (P.zeroth x) = P.first (P.correction x) := by
  apply B.shape.incidence_injective
  rw [incidence_correction, incidence_first, incidence_correction]

end Selection

end Bifiltration

end TopComb.PathResolution
