module

public import Youden.CoverAffine
public import Youden.CoverLinear
public import Youden.CoverRadon
public import Youden.CoverUnordered

@[expose] public section

/-! # Theorem 7 of Frick–Newman–Pegden (Cover–Eckhoff) -/

noncomputable section

namespace Youden.Cover

open Finset Module
open scoped Classical

variable {n d : ℕ} {x : Fin n → Pt d}

/-- Every subfamily of at most d point vectors is linearly independent relative
to the origin. Homogeneous hyperplanes require this version of general position. -/
def LinearGeneralPosition (x : Fin n → Pt d) : Prop :=
  ∀ {m : ℕ} (e : Fin m ↪ Fin n), m ≤ d → LinearIndependent ℝ (fun j => x (e j))

/-- The positive side of a strict homogeneous separator of a point configuration. -/
def StrictLinearSeparation (x : Fin n → Pt d) (A : Finset (Fin n)) : Prop :=
  ∃ u : Dual ℝ (Pt d), (∀ j ∈ A, 0 < u (x j)) ∧ ∀ j ∉ A, u (x j) < 0

/-- Theorem 7, homogeneous separations, counted up to exchanging sides. -/
theorem thm7_linear (i : Fin n) (h : LinearGeneralPosition x) :
    (unorderedCuts n i (StrictLinearSeparation x)).card = ∑ j ∈ range d, (n-1).choose j := by
  let f := fun j => Dual.eval ℝ (Pt d) (x j)
  have hdim : finrank ℝ (Dual ℝ (Pt d)) = d := by simp [Subspace.dual_finrank_eq]
  have hf : GeneralPosition f := by
    intro m e hm
    rw [hdim] at hm
    exact (h e hm).map' _ (Module.eval_ker ℝ (Pt d))
  change (unorderedCuts n i (StrictSeparation f)).card = _
  apply card_unorderedCuts_of_ordered i _ (fun _ hA => hA.compl)
  change (strictSeparations f).card = _
  rw [count_strictSeparations i.pos hf, hdim]

/-- Theorem 7, affine separations, counted up to exchanging sides. -/
theorem thm7_affine (i : Fin n) (h : AffineGeneralPosition x) :
    (unorderedCuts n i (StrictAffineSeparation x)).card = ∑ j ∈ range (d+1), (n-1).choose j := by
  apply card_unorderedCuts_of_ordered i _ (fun _ hA => hA.compl)
  change (affineSeparations x).card = _
  simpa using count_affineSeparations i.pos h

/-- Theorem 7, unordered Radon partitions, the complementary tail of the binomial row. -/
theorem thm7_radon (i : Fin n) (h : AffineGeneralPosition x) :
    (unorderedCuts n i (IsRadonPartition x)).card = ∑ j ∈ Ico (d+1) n, (n-1).choose j := by
  apply card_unorderedCuts_tail i d (StrictAffineSeparation x) (IsRadonPartition x) _ (thm7_affine i h)
  intro A
  exact (not_iff_comm.mp (not_radon_iff_affineSeparation x A)).symm

end Youden.Cover
