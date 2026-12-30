module

public import TopComb.ZigzagDistance.LevelSets

/-!
# Diamonds of closed height bands

The four spaces in an elementary step of the Mayer–Vietoris pyramid
of §3 of arXiv:1903.08298 are the bands [b,c], [a,c], [b,d] and [a,d].
All four arrows are induced by inclusions. The two maps into and out
of the direct sum use the signs of the Mayer–Vietoris sequence.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] (k : Type u) [Field k] (p : ℕ) (f : X → ℝ)
  {a b c d : ℝ}

/-- Closed interlevel set. -/
abbrev space (f : X → ℝ) (a d : ℝ) := {x | f x ∈ Icc a d}

/-- Singular homology of the band, with the same coefficients as the level-set zigzag. -/
abbrev H (a d : ℝ) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).obj
    (TopCat.of (space f a d))

/-- Inclusion of a smaller band. -/
abbrev inc (ha : a ≤ b) (hd : c ≤ d) : H k p f b c →ₗ[k] H k p f a d :=
  (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).map
    (TopCat.ofHom (ContinuousMap.inclusion
      (preimage_mono (f := f) (Icc_subset_Icc ha hd))))).hom

/-- Signed map from the intersection. -/
def lower (ha : a ≤ b) (hd : c ≤ d) :=
  (inc k p f ha (le_refl c)).prod (-(inc k p f (le_refl b) hd))

/-- Sum of the two inclusion maps into the union. -/
def upper (ha : a ≤ b) (hd : c ≤ d) :=
  (inc k p f (le_refl a) hd).coprod (inc k p f ha (le_refl d))

/-- Exactness throughout the diamond, including the degree shift at an isolated bar. -/
structure Diamond (ha : a ≤ b) (hd : c ≤ d) : Prop where
  middle (p : ℕ) : Function.Exact (lower k p f ha hd) (upper k p f ha hd)
  last : Function.Surjective (upper k 0 f ha hd)
  next (p : ℕ) : ∃ δ : H k (p+1) f a d →ₗ[k] H k p f b c,
    Function.Exact (upper k (p+1) f ha hd) δ ∧ Function.Exact δ (lower k p f ha hd)

theorem inc_id (a b : ℝ) :
    inc k p f (le_refl a) (le_refl b) = LinearMap.id := by
  change (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).map
    (𝟙 (TopCat.of (space f a b)))).hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem inc_comp {i j : ℝ} (ha : a ≤ b) (hd : c ≤ d) (hi : b ≤ i) (hj : j ≤ c) :
    (inc k p f ha hd).comp (inc k p f hi hj) = inc k p f (ha.trans hi) (hj.trans hd) := by
  let F := (singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)
  let l := TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := f) (Icc_subset_Icc hi hj)))
  let r := TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := f) (Icc_subset_Icc ha hd)))
  exact congrArg ModuleCat.Hom.hom (F.map_comp l r).symm

end TopComb.BandDiamonds
