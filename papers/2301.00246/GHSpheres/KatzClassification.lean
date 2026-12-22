module

public import GHSpheres.KatzCommon
public import GHSpheres.KatzJoinModel
public import GHSpheres.KatzOpenFlag
public import GHSpheres.KatzUnorderedEquiv
public import GHSpheres.KatzUpper
public import TopComb.Rips.Critical.SimplexLower

/-!
# The homotopy classification cited in Remark 5.7 of arXiv:2301.00246

Between the regular tetrahedron angle and the supplementary angle of the
five-line packing, the weak realization of the Vietoris–Rips complex of
the two-sphere has the homotopy type of the join of the sphere with
`SO(3)/A₄`. The angular inequalities are strict at both ends of the interval.
The result holds for both conventions on the diameter of a simplex.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz

open TopComb TopComb.Rips
open scoped ContinuousMap

/-- The topology of the unordered tetrahedra is recovered from their finite
compatible families. -/
theorem compat_equiv {q : ℝ} (hq : 1 / 3 < q) (hb : q < cutoff) :
    Nonempty ((compatComplex q hb).Realization ≃ₕ Unordered q) := by
  apply open_flag (compatRefl q hb) (isOpen_compatible q)
  exact fun S hS => contractible_common hq hb S hS.1 hS.2

/-- The upper factor of the join is the rotation quotient of the tetrahedron. -/
theorem upper_rotation {r : ℝ} (hr : r < Real.pi) (h0 : 0 < r)
    (hq : 1 / 3 < -Real.cos r) (hb : -Real.cos r < cutoff) :
    Nonempty ((upperPart (strictVR hr h0)).Realization ≃ₕ Gram.rotationOrbit) :=
  ⟨(upper_equiv hr h0 hb).some.trans
    ((compat_equiv hq hb).some.trans (unorderedEquiv hq hb))⟩

/-- The rotation subgroup in the quotient is a copy of the alternating group
on the four vertices. -/
def Gram.tetrahedralGroup : alternatingGroup (Fin 4) ≃* Gram.rotations.range :=
  MonoidHom.ofInjective Gram.rotations_injective

/-- The join of the two-sphere and the orbit of regular tetrahedra. -/
abbrev ModelSpace := QuotientJoin (S 2) Gram.rotationOrbit

/-- Katz's homotopy type in the strict convention `diam σ < r`, as stated by Lim, Mémoli
and Okutan for the open Vietoris–Rips complex. -/
theorem classification_strict {r : ℝ} (hr : r < Real.pi) (h0 : 0 < r)
    (hl : Real.arccos (-1 / 3) < r) (hu : r < Real.arccos (-cutoff)) :
    Nonempty ((strictVR hr h0).Realization ≃ₕ ModelSpace) := by
  have ha : Real.pi / 2 ≤ r := by
    rw [← Real.arccos_zero]
    exact (Real.arccos_le_arccos (by norm_num : (-1:ℝ) / 3 ≤ 0)).trans hl.le
  have hd : r ≤ Real.arccos (-1 / 2) :=
    hu.le.trans (Real.arccos_le_arccos (by linarith [cutoff_lt_half]))
  rw [← Real.arccos_cos h0.le hr.le] at hl hu
  have hlo : Real.cos r < -1 / 3 := lt_of_not_ge fun he => hl.not_ge (Real.arccos_le_arccos he)
  have hup : -cutoff < Real.cos r := lt_of_not_ge fun he => hu.not_ge (Real.arccos_le_arccos he)
  exact join_of_upper (decomposition_strict hr.le h0 ha hd)
    (upper_rotation hr h0 (by linarith) (by linarith)).some

/-- The Katz classification cited in Remark 5.7 of arXiv:2301.00246, in the convention of
Remark 5.7: the weak realization with the closed diameter bound `diam σ ≤ r`. -/
theorem classification {r : ℝ} (hl : simplexAngle 2 < r)
    (hu : r < Real.arccos (-1 / Real.sqrt 5)) :
    Nonempty ((vr (whole 2) (hu.trans_le (Real.arccos_le_pi _))
      ((Real.arccos_nonneg _).trans hl.le)).Realization ≃ₕ
        QuotientJoin (S 2) Gram.rotationOrbit) := by
  have hr := hu.trans_le (Real.arccos_le_pi _)
  have h0 : 0 < r := (Real.arccos_nonneg _).trans_lt hl
  have h₁ : Real.arccos (-1 / 3) < r := by
    norm_num [simplexAngle] at hl ⊢
    exact hl
  have h₂ : r < Real.arccos (-cutoff) := by rwa [cutoff, ← neg_div]
  obtain ⟨e, -⟩ := strict_equivalence hr h0 h₁ h₂
  exact ⟨e.symm.trans (classification_strict hr h0 h₁ h₂).some⟩

end GHSpheres.Katz
