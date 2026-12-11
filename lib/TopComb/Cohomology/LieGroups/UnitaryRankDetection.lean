module

public import TopComb.Cohomology.LieGroups.SpecialUnitaryBlocks
public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TopComb.Cohomology.LieGroups.UnitaryDetection
public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Cohomology.LieGroups.UnitaryLowDegrees
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular

public section

/-!
# Detection of operations by rank

The unitary bounds only need one operation on a degree-three class
at each rank `2^a+1`. Block restriction detects the same operation in
larger ranks, and the determinant retraction compares both groups.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryRankDetection.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov
attribute [local instance 1500] ModuleCat.instLinear

/-- A natural mod-two cohomology operation with source degree three. -/
structure DegreeThreeOperation (d : ℕ) where
  eval (X : Type) [TopologicalSpace X] : Class X (ZMod 2) 3 → Class X (ZMod 2) d
  natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (x : Class Y (ZMod 2) 3) :
    pull f _ _ (eval Y x) = eval X (pull f _ _ x)

namespace DegreeThreeOperation
variable {d : ℕ} (θ : DegreeThreeOperation d)

/-- The operation takes a nonzero value on this space. -/
@[expose] def Detected (X : Type) [TopologicalSpace X] := ∃ x, θ.eval X x ≠ 0

private theorem detected_iff_of_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (sur : Function.Surjective (pull f (co (ZMod 2)) 3))
    (inj : Function.Injective (pull f (co (ZMod 2)) d)) : θ.Detected X ↔ θ.Detected Y := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := sur x
    exact ⟨y,fun h => hx (by rw [←θ.natural,h,map_zero])⟩
  · rintro ⟨y,hy⟩
    refine ⟨pull f _ _ y,fun h => hy (inj ?_)⟩
    rwa [θ.natural,map_zero]

/-- On $SU(m)$ with $m≥2$, block restriction detects any such operation in
output degree at most $2m$, including the endpoint of the stable range. -/
theorem special_unitary_block_test {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ 2*m) :
    θ.Detected (SU m) ↔ θ.Detected (SU n) := by
  let r := n-m
  have e : r+m=n := by dsimp [r]; omega
  rw [←e]
  let f := specialUnitaryBlockMap r m
  have : IsIso (pull f (co (ZMod 2)) 3) := special_unitary_block_cohomology r m 3 (by omega) _
  exact θ.detected_iff_of_pull f ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ((ModuleCat.mono_iff_injective _).mp ((special_unitary_blocks_connected r m (by omega)).mono_singularCohomologyMap ℤ ℤ _ hd))

/-- Degree-three operations detect exactly the same output degrees on the
unitary and special unitary groups, with no upper restriction on the degree. -/
theorem unitary_iff_special {n : ℕ} (hn : 0<n) : θ.Detected (Unitary n) ↔ θ.Detected (SU n) := by
  let i : Fin n := ⟨0,hn⟩
  let f := specialUnitaryRetraction i
  apply θ.detected_iff_of_pull f (unitary_degree_three_from_special i _)
  have sec : f.comp (suInclusion n) = ContinuousMap.id _ := ContinuousMap.ext (specialPart_inclusion i)
  intro x y h
  have same := congrArg (pull (suInclusion n) (co (ZMod 2)) d) h
  rw [←pull_comp,←pull_comp,sec] at same
  simpa [pull] using same

/-- At the first rank the identity operation passes the test on the three-sphere. -/
theorem dyadic_base : ∃ θ : DegreeThreeOperation (degree (seq 0)), θ.Detected (SU (seq 0)) := by
  let θ : DegreeThreeOperation 3 := ⟨fun _ _ x => x,fun _ _ => rfl⟩
  obtain ⟨e⟩ := special_unitary_degree_three 2 (by decide) (co (ZMod 2))
  exact ⟨θ,e.symm 1,(map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero⟩

end DegreeThreeOperation

end TopComb.Geometry
