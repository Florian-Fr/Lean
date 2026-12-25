module

public import Mathlib.Basic.Real.Basic
public import TopComb.RegularMaps.AffineIndependenceOver

/-!
# Affinely independent affine subspaces

Affine subspaces `L₁, …, L_n` of a real vector space are affinely independent if the dimension of
their affine hull is as large as possible, that is, `dim aff(⋃ Lᵢ) = ∑ (dim Lᵢ + 1) - 1`
(`RegularMaps.AffineIndependentSubspaces`). For example, two lines in `ℝ³` are affinely independent
if and only if they are skew.

`RegularMaps.affineIndependentSubspaces_mk'_iff`: the subspaces `pᵢ + Sᵢ` are affinely independent
if and only if `∑ aᵢ = 0` and `∑ (aᵢ pᵢ + sᵢ) = 0` with `sᵢ ∈ Sᵢ` imply that all `aᵢ` and all `sᵢ`
are zero. It is the case `𝕜 = ℝ` of `RegularMaps.affineIndependentOver_mk'_iff`.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.RegularMaps

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- **Affinely independent subspaces**: `dim aff(⋃ Lᵢ) + 1 = ∑ (dim Lᵢ + 1)`. -/
def AffineIndependentSubspaces (L : ι → AffineSubspace ℝ W) : Prop :=
  finrank ℝ (⨆ i, L i).direction + 1 = ∑ i, (finrank ℝ (L i).direction + 1)

theorem affineIndependentOver_real {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    {L : ι → AffineSubspace ℝ W} : AffineIndependentOver ℝ L ↔ AffineIndependentSubspaces L :=
  Iff.rfl

/-- **The criterion in coordinates.** The affine subspaces `pᵢ + Sᵢ` are affinely independent if and
only if `∑ aᵢ = 0`, `∑ (aᵢ pᵢ + sᵢ) = 0` and `sᵢ ∈ Sᵢ` imply that all `aᵢ` and `sᵢ` are zero. -/
theorem affineIndependentSubspaces_mk'_iff [FiniteDimensional ℝ W] [Nonempty ι] (p : ι → W)
    (S : ι → Submodule ℝ W) :
    AffineIndependentSubspaces (fun i => AffineSubspace.mk' (p i) (S i)) ↔
      ∀ (a : ι → ℝ) (s : ι → W), (∀ i, s i ∈ S i) → ∑ i, a i = 0 → ∑ i, (a i • p i + s i) = 0 →
        a = 0 ∧ s = 0 :=
  affineIndependentOver_mk'_iff p S

end TopComb.RegularMaps
