module

public import TopComb.BandDiamonds.Coordinates
public import TopComb.ZigzagDistance.Extended

/-!
# Exact sequence of a pair of nested bands

Keep the full band [a,d] fixed and let the upper band [b,d] grow
downwards. These pairs implement the relative side of extended
persistence in §4 of arXiv:1903.08298.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandPairs

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] (k : Type u) [Field k] (p : ℕ) (f : X → ℝ)
  {a b c : ℝ} (hab : a ≤ b) (d : ℝ)

/-- Full band relative to the upper band. -/
abbrev pair (hab : a ≤ b) (d : ℝ) := TopPair.ofInclusion (X := TopCat.of X)
  (preimage_mono (f := f) (Icc_subset_Icc hab (le_refl d)))

/-- Relative singular homology of the two bands. -/
abbrev Rel := (pair f hab d).singularHomology (C := ModuleCat.{u} k) (ModuleCat.of k k) p

/-- From full-band homology to relative homology. -/
abbrev fromFull : H k p f a d →ₗ[k] Rel k p f hab d :=
  ((pair f hab d).singularHomologyπ (ModuleCat.of k k) p).hom

/-- The connecting map to homology of the upper band. -/
abbrev connect : Rel k (p+1) f hab d →ₗ[k] H k p f b d :=
  ((pair f hab d).singularHomologyδ (ModuleCat.of k k) (p+1) p).hom

/-- Enlarging the relative subspace while fixing the ambient band. -/
abbrev expand (hab : a ≤ b) (h : b ≤ c) (d : ℝ) :
    pair f (hab.trans h) d ⟶ pair f hab d :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
    (fun _ hx => Icc_subset_Icc h (le_refl d) hx)

/-- The relative persistence map. -/
abbrev grow (hab : a ≤ b) (h : b ≤ c) (d : ℝ) :
    Rel k p f (hab.trans h) d →ₗ[k] Rel k p f hab d :=
  (TopPair.singularHomologyMap (expand f hab h d) (ModuleCat.of k k) p).hom

theorem exact_full : Function.Exact (inc k p f hab (le_refl d)) (fromFull k p f hab d) :=
  exact_linear ((pair f hab d).singularHomology_exact_space (ModuleCat.of k k) p)

theorem exact_upper : Function.Exact (connect k p f hab d) (inc k p f hab (le_refl d)) :=
  exact_linear ((pair f hab d).singularHomology_exact_subspace (ModuleCat.of k k) (p+1) p)

theorem exact_rel : Function.Exact (fromFull k (p+1) f hab d) (connect k p f hab d) :=
  exact_linear ((pair f hab d).singularHomology_exact_relative (ModuleCat.of k k) (p+1) p)

theorem surj : Function.Surjective (fromFull k 0 f hab d) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

end TopComb.BandPairs
