module

public import TopComb.ZigzagDistance.Endpoints
public import TopComb.PersistenceModules.Isometry
public import TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Stability of extended persistence from pairs

Section 4 of arXiv:1903.08298 compares metric graph diagrams using extended
persistence in degrees zero and one. With a common upper bound `R`, the first
part of the filtration uses sublevels of `f`, and the second part uses the
space relative to superlevels of `f` traversed in reverse order.
-/

@[expose] public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

universe u

namespace TopComb.ZigzagDistance

variable {X : Type u} [TopologicalSpace X] {R : ℝ}

/-- A function whose values do not exceed `R`. -/
structure Height (X : Type u) (R : ℝ) where
  /-- Function used in the filtration. -/
  val : X → ℝ
  bound : ∀ x, val x ≤ R

namespace Height

variable (f g : Height X R)

omit [TopologicalSpace X] in
/-- Inclusion of the relative subspace in the ambient space at scale `t`. -/
theorem subset (t : ℝ) : {x : X | 2 * R - f.val x ≤ t} ⊆ {x | f.val x ≤ t} := by
  intro x hx
  change 2 * R - f.val x ≤ t at hx
  change f.val x ≤ t
  linarith [f.bound x]

/-- Extended sublevel pair. -/
def stage (t : ℝ) := TopPair.ofInclusion (X := TopCat.of X) (f.subset t)

/-- Inclusion of two stages, possibly from different functions. -/
def includeStage {s t : ℝ} (h : ∀ x, |f.val x - g.val x| ≤ t - s) :
    f.stage s ⟶ g.stage t := by
  have H (x : {x | f.val x ≤ s}) : g.val x.val ≤ t := by
    have hx : f.val x.val ≤ s := x.property
    linarith [(abs_le.mp (h x.val)).1]
  refine TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X) (f.subset s) (g.subset t)
    ⟨fun x => ⟨x.val, H x⟩, continuous_subtype_val.subtype_mk H⟩ ?_
  intro x hx
  change 2 * R - f.val x.val ≤ s at hx
  change 2 * R - g.val x.val ≤ t
  linarith [(abs_le.mp (h x.val)).2]

/-- Diagram of pairs for extended persistence. -/
def filtration : ℝ ⥤ TopPair.{u} where
  obj := f.stage
  map h := f.includeStage f (fun x => by simpa using sub_nonneg.mpr (leOfHom h))
  map_id _ := by unfold includeStage; exact TopPair.ofInclusionMap_id
  map_comp _ _ := by unfold includeStage; erw [← TopPair.ofInclusionMap_comp]; rfl

/-- Uniform perturbations induce interleavings on pairs. -/
def interleaving {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, |f.val x - g.val x| ≤ δ) :
    Interleaving f.filtration g.filtration hδ where
  φ s := f.includeStage g (fun x => by rw [add_sub_cancel_left]; exact h x)
  ψ s := g.includeStage f (fun x => by rw [add_sub_cancel_left, abs_sub_comm]; exact h x)
  naturality_φ _ := by
    dsimp only [filtration, includeStage]
    exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ (fun _ => rfl)
  naturality_ψ _ := by
    dsimp only [filtration, includeStage]
    exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ (fun _ => rfl)
  φ_ψ _ := by dsimp only [filtration, includeStage]; erw [← TopPair.ofInclusionMap_comp]; rfl
  ψ_φ _ := by dsimp only [filtration, includeStage]; erw [← TopPair.ofInclusionMap_comp]; rfl

/-- Extended persistent homology in degree `i`. -/
abbrev extended (k : Type u) [Field k] (i : ℕ) :=
  f.filtration ⋙ TopPair.singularHomologyFunctor (ModuleCat.of k k) i

end Height

/-- A finite extended persistence diagram in the increasing parameter
of the filtration of pairs. -/
structure Extended (f : Height X R) (k : Type u) [Field k] (i : ℕ) where
  /-- A label for each bar, with multiplicity. -/
  Label : Type u
  finite : Finite Label
  /-- Birth and death in increasing time. -/
  point : Label → Point
  active : ∀ a, (point a).birth < (point a).death
  /-- Pointwise compatible decompositions on the corresponding intervals. -/
  decomposition : IntervalDecomposition (f.extended k i) (fun a => (point a).bar)

namespace Extended

variable {f g : Height X R} {k : Type u} [Field k] {i : ℕ}
  (D : Extended f k i) (E : Extended g k i)

include D in
theorem pointwise : IsPointwiseFinite (f.extended k i) := by
  have := D.finite
  exact fun t => Module.Finite.of_basis (D.decomposition.basis t)

theorem matching {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, |f.val x - g.val x| ≤ δ) :
    ∃ m : D.Label ≃. E.Label,
      IsBarMatching δ (fun a => (D.point a).bar) (fun b => (E.point b).bar) m := by
  have hD := D.pointwise
  have hE := E.pointwise
  exact exists_isBarMatching_of_interleaving
    ((f.interleaving g hδ h).whiskerRight (TopPair.singularHomologyFunctor (ModuleCat.of k k) i))
    D.decomposition E.decomposition

end Extended

end TopComb.ZigzagDistance
