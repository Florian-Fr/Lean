module

public import TopComb.Unknot.Cells
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

/-!
# Prisms over geometric simplices

Let `p : Fin (k+1) → F` be affinely independent, spanning the simplex `s = conv(p)`, and let
`β ≤ γ` be affine functions on `F`. The **prism** over `s` between `β` and `γ` is
`geomPrism p β γ = {(y, t) ∈ F × ℝ | y ∈ s, β y ≤ t ≤ γ y}`. Its **kept part** is the bottom
`t = β y` together with the walls over the facets of `s`. Under the barycentric map these are
images of the model prism of `TopComb.Unknot.Collapse`. So a prism with `β < γ` over the open
simplex is a collapse cell (`isCollapseCell_geomPrism`).

These are the cells of Zeeman's "prismwise" collapses.

## Main definitions

* `TopComb.simplexBaryMap p`: `x ↦ ∑ xᵢ • pᵢ`.
* `TopComb.geomPrism p β γ`, `TopComb.geomKept p β γ`.

## Main results

* `TopComb.mem_geomPrism`, `TopComb.mem_geomKept`: coordinates.
* `TopComb.isCollapseCell_geomPrism`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The barycentric map `x ↦ ∑ xᵢ • pᵢ` (linear, hence affine). -/
def simplexBaryMap (p : Fin (k + 1) → F) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] F :=
  (Fintype.linearCombination ℝ p).toAffineMap

theorem simplexBaryMap_apply (p : Fin (k + 1) → F) (x : Fin (k + 1) → ℝ) :
    simplexBaryMap p x = ∑ i, x i • p i := by
  simp [simplexBaryMap, Fintype.linearCombination_apply]

theorem simplexBaryMap_eq_affineCombination (p : Fin (k + 1) → F) {x : Fin (k + 1) → ℝ}
    (hx : ∑ i, x i = 1) : simplexBaryMap p x = Finset.univ.affineCombination ℝ p x := by
  rw [simplexBaryMap_apply, Finset.affineCombination_eq_linear_combination _ _ _ hx]

/-- The barycentric map carries the model simplex onto the convex hull. -/
theorem simplexBaryMap_image_modelSimplex (p : Fin (k + 1) → F) :
    simplexBaryMap p '' modelSimplex k = convexHull ℝ (range p) := by
  classical
  ext y
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨Finset.univ, x, fun i _ => hx0 i, hx1, (simplexBaryMap_eq_affineCombination p hx1).symm⟩
  · rintro ⟨t, w, hw0, hw1, rfl⟩
    -- extend `w` by zero outside `t`
    refine ⟨fun i => if i ∈ t then w i else 0, ⟨fun i => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hw0 i h
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · have hs : ∑ i, (if i ∈ t then w i else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
      rw [simplexBaryMap_eq_affineCombination p hs, Finset.affineCombination_eq_linear_combination _ _ _ hs,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Affine independence makes the barycentric map injective on the model simplex. -/
theorem injOn_simplexBaryMap {p : Fin (k + 1) → F} (hp : AffineIndependent ℝ p) :
    InjOn (simplexBaryMap p) (modelSimplex k) := by
  intro x hx y hy hxy
  rw [simplexBaryMap_eq_affineCombination p hx.2, simplexBaryMap_eq_affineCombination p hy.2] at hxy
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).1 hp x y hx.2 hy.2 hxy

/-- The prism map `(x, t) ↦ (∑ xᵢ • pᵢ, t)`. -/
def prismMap (p : Fin (k + 1) → F) : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] F × ℝ :=
  (((Fintype.linearCombination ℝ p).comp (LinearMap.fst ℝ _ ℝ)).prod
    (LinearMap.snd ℝ _ ℝ)).toAffineMap

theorem prismMap_apply (p : Fin (k + 1) → F) (q : (Fin (k + 1) → ℝ) × ℝ) :
    prismMap p q = (simplexBaryMap p q.1, q.2) := by
  simp [prismMap, simplexBaryMap]

/-- The prism over `conv p` between `β` and `γ`, as a model image. -/
def geomPrism (p : Fin (k + 1) → F) (β γ : F →ᵃ[ℝ] ℝ) : Set (F × ℝ) :=
  prismMap p '' prism (β.comp (simplexBaryMap p)) (γ.comp (simplexBaryMap p))

/-- Its kept part. -/
def geomKept (p : Fin (k + 1) → F) (β γ : F →ᵃ[ℝ] ℝ) : Set (F × ℝ) :=
  prismMap p '' prismKept (β.comp (simplexBaryMap p)) (γ.comp (simplexBaryMap p))

theorem mem_geomPrism {p : Fin (k + 1) → F} {β γ : F →ᵃ[ℝ] ℝ} {q : F × ℝ} :
    q ∈ geomPrism p β γ ↔ q.1 ∈ convexHull ℝ (range p) ∧ β q.1 ≤ q.2 ∧ q.2 ≤ γ q.1 := by
  rw [← simplexBaryMap_image_modelSimplex]
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, h1, h2⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hx, h1, h2⟩
  · rintro ⟨⟨x, hx, hxy⟩, h1, h2⟩
    refine ⟨(x, q.2), ⟨hx, ?_, ?_⟩, ?_⟩
    · simpa [hxy] using h1
    · simpa [hxy] using h2
    · rw [prismMap_apply, hxy]

/-- The walls: points over the facet opposite some vertex. -/
theorem mem_geomKept {p : Fin (k + 1) → F} (hp : AffineIndependent ℝ p) {β γ : F →ᵃ[ℝ] ℝ}
    {q : F × ℝ} :
    q ∈ geomKept p β γ ↔ q ∈ geomPrism p β γ ∧
      (q.2 = β q.1 ∨ ∃ i, q.1 ∈ simplexBaryMap p '' {x ∈ modelSimplex k | x i = 0}) := by
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hpr, h⟩, rfl⟩
    refine ⟨⟨_, hpr, rfl⟩, ?_⟩
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl (by simpa [prismMap_apply] using h)
    · exact Or.inr ⟨i, x, ⟨hpr.1, hi⟩, rfl⟩
  · rintro ⟨⟨⟨x, t⟩, hpr, rfl⟩, h⟩
    refine ⟨(x, t), ⟨hpr, ?_⟩, rfl⟩
    rcases h with h | ⟨i, x', ⟨hx', hi⟩, hx'x⟩
    · exact Or.inl (by simpa [prismMap_apply] using h)
    · have : x' = x := injOn_simplexBaryMap hp hx' hpr.1 hx'x
      exact Or.inr ⟨i, this ▸ hi⟩

/-- Positivity hypothesis on the open simplex, in barycentric coordinates. -/
def OpenSimplexLT (p : Fin (k + 1) → F) (β γ : F →ᵃ[ℝ] ℝ) : Prop :=
  ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → β (simplexBaryMap p x) < γ (simplexBaryMap p x)

/-- **Prisms are collapse cells.** If `p` is affinely independent, `β ≤ γ` on `conv p`, and
`β < γ` on the open simplex, the prism collapses from its top onto its kept part. -/
theorem isCollapseCell_geomPrism [FiniteDimensional ℝ F] {p : Fin (k + 1) → F}
    (hp : AffineIndependent ℝ p) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (range p), β y ≤ γ y) (hlt : OpenSimplexLT p β γ) :
    IsCollapseCell (geomPrism p β γ) (geomKept p β γ) := by
  refine isCollapseCell_image_prism (prismMap p) ⟨fun x hx => ?_, fun x hx hpos => ?_⟩ ?_
  · exact hle _ (simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx)
  · exact hlt x hx hpos
  · rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨x', t'⟩ ⟨hx', -⟩ h
    simp only [prismMap_apply, Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    exact ⟨injOn_simplexBaryMap hp hx hx' h.1, h.2⟩

end TopComb
