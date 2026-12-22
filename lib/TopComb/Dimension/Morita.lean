module

public import TopComb.Cech.DiskProduct
public import TopComb.Cech.TopDegreeBasic
public import TopComb.Dimension.PaperLib
public import TopComb.Dimension.CechSeparation
public import TopComb.Dimension.ManifoldDimension

/-!
# Product dimension from relative Čech cohomology

A nonzero relative Čech group in degree `n` gives a lower bound of `n + d`
for the covering dimension of the product with `ℝᵈ`. Suspend the class
over a closed interval and use the embedding of the interval into the line.
This proves Morita's product formula whenever such a class witnesses the
covering dimension. The coefficient module is arbitrary.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

universe u v

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ} {A : Set X}

/-- A nonzero relative Čech group gives a lower bound for covering dimension. -/
theorem le_coveringDim_of_nontrivial_cohomology [ParacompactSpace X] [T2Space X]
    (h : Nontrivial (Cech.cohomology PUnit.{1} X A M n)) :
    (n : WithBot ℕ∞) ≤ coveringDim X := by
  refine le_of_not_gt fun hlt => ?_
  have hd := coveringDim_lt_iff.mp hlt
  apply not_subsingleton (Cech.cohomology PUnit.{1} X A M n)
  cases n with
  | zero =>
    have := hasCoveringDimLT_zero_iff.mp hd
    exact Cech.subsingleton_cohomology_of_isEmpty A .rel M 0
  | succ m =>
    exact Cech.subsingleton_cohomology_of_coveringDimLE
      (coveringDimLE_iff_hasCoveringDimLE.mpr hd) A M (Nat.lt_succ_self m)

variable [MetrizableSpace X]

/-- Iterate the relative suspension isomorphism to bound the dimension of
a product from below. The closed set in the next pair consists of the old
closed set times the segment together with the two ends. -/
theorem le_coveringDim_prod_euclidean_of_nontrivial_cohomology (hA : IsClosed A)
    (h : Nontrivial (Cech.cohomology PUnit.{1} X A M n)) (d : ℕ) :
    ((n + d : ℕ) : WithBot ℕ∞) ≤ coveringDim (X × EuclideanSpace ℝ (Fin d)) := by
  induction d generalizing X n with
  | zero =>
    exact (le_coveringDim_of_nontrivial_cohomology h).trans
      (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin 0))).coveringDim_le
  | succ d ih =>
    have hs := (Cech.segSuspensionEquiv hA M n).toEquiv.symm.nontrivial
    have hd := ih (Cech.isClosed_segRel hA) hs
    let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := by
      apply ContinuousLinearEquiv.ofFinrankEq
      simp [add_comm]
    have he : IsEmbedding (fun z : (X × Cech.Seg) × EuclideanSpace ℝ (Fin d) =>
        (z.1.1, e (z.1.2.val, z.2))) :=
      (IsEmbedding.id.prodMap (e.toHomeomorph.isEmbedding.comp
        (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))).comp
        (Homeomorph.prodAssoc X Cech.Seg _).isEmbedding
    rw [show n + (d + 1) = n + 1 + d by omega]
    exact hd.trans he.coveringDim_le

/-- Morita's product formula for a metrizable space whose dimension is
detected by a relative Čech group of a closed pair. -/
theorem coveringDim_prod_euclidean_eq_of_nontrivial_cohomology
    (hd : HasCoveringDimLE X n) (hA : IsClosed A)
    (h : Nontrivial (Cech.cohomology PUnit.{1} X A M n)) (d : ℕ) :
    coveringDim (X × EuclideanSpace ℝ (Fin d)) = coveringDim X + d := by
  refine le_antisymm (coveringDim_prod_euclideanSpace_le d)
    ((add_le_add_left (coveringDim_le_iff.mpr hd) _).trans ?_)
  rw [← Nat.cast_add]
  exact le_coveringDim_prod_euclidean_of_nontrivial_cohomology hA h d

/-- Morita's formula in dimension at most one, without requiring an
embedded interval. When the dimension is one, separation supplies the
nonzero class with coefficients in the two-element field. -/
theorem coveringDim_prod_euclidean_eq_of_dim_le_one (hd : HasCoveringDimLE X 1) (d : ℕ) :
    coveringDim (X × EuclideanSpace ℝ (Fin d)) = coveringDim X + d := by
  by_cases h₀ : HasCoveringDimLE X 0
  · refine le_antisymm (coveringDim_prod_euclideanSpace_le d) ?_
    rcases isEmpty_or_nonempty X with h | h
    · rw [coveringDim_of_isEmpty X, WithBot.bot_add]
      exact bot_le
    obtain ⟨x⟩ := h
    refine (add_le_add_left (coveringDim_le_iff.mpr h₀) _).trans ?_
    rw [Nat.cast_zero, zero_add]
    exact (isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin d)))
      |>.le_coveringDim_of_isEmbedding (isEmbedding_prodMkRight x)
  obtain ⟨A, hA, h⟩ := Cech.exists_nontrivial_cohomology_one h₀
  exact coveringDim_prod_euclidean_eq_of_nontrivial_cohomology hd hA h d

/-- An infinite-dimensional factor stays infinite-dimensional. -/
theorem coveringDim_prod_euclidean_eq_of_top (hd : coveringDim X = ⊤) (d : ℕ) :
    coveringDim (X × EuclideanSpace ℝ (Fin d)) = coveringDim X + d := by
  refine le_antisymm (coveringDim_prod_euclideanSpace_le d) (le_top.trans ?_)
  rw [← hd]
  exact (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin d))).coveringDim_le

/-- A product with Euclidean space has dimension at most that of the
Euclidean factor precisely when the first factor is at most zero-dimensional.
The first factor may a priori have any dimension. -/
theorem hasCoveringDimLE_prod_euclidean_iff_zero (d : ℕ) :
    HasCoveringDimLE (X × EuclideanSpace ℝ (Fin d)) d ↔ HasCoveringDimLE X 0 := by
  constructor
  · intro hd
    by_contra h₀
    obtain ⟨A, hA, h⟩ := Cech.exists_nontrivial_cohomology_one h₀
    have hle := (le_coveringDim_prod_euclidean_of_nontrivial_cohomology hA h d).trans
      (coveringDim_le_iff.mpr hd)
    have : 1 + d ≤ d := by exact_mod_cast hle
    omega
  · intro h₀
    refine coveringDim_le_iff.mp ((coveringDim_prod_euclideanSpace_le d).trans ?_)
    simpa using add_le_add_left (coveringDim_le_iff.mpr h₀) (d : WithBot ℕ∞)

end TopComb
