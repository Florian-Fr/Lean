import RandomThresholds.Pruning
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Oriented edge/face boundary accounting for simultaneous cap exchange.
These lemmas use the concrete rational boundary columns, and derive the
cap coefficients from cancellation on interior edges. They do not assert
the geometric existence of planar disks. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

section Boundaries

variable {F E : Type*} [Fintype F] [DecidableEq F]

/-- Rational edge-chain of an oriented patch with coefficients c. -/
def patchBoundary (B : F → E → ℚ) (D : Finset F) (c : F → ℚ) : E → ℚ :=
  ∑ f ∈ D, c f • B f

omit [Fintype F] [DecidableEq F] in
theorem patchBoundary_apply (B : F → E → ℚ) (D : Finset F) (c : F → ℚ) (e : E) :
    patchBoundary B D c e = ∑ f ∈ D, c f * B f e := by
  simp [patchBoundary]

omit [Fintype F] in
/-- Every interior edge cancels: exactly two contributing oriented incidences
of opposite weights, with all other patch incidences zero. -/
theorem patchBoundary_interior_zero (B : F → E → ℚ) (D : Finset F) (c : F → ℚ)
    (e : E) {f g : F} (hf : f ∈ D) (hg : g ∈ D) (hfg : f ≠ g)
    (hcancel : c f * B f e + c g * B g e = 0)
    (hother : ∀ h ∈ D, h ≠ f → h ≠ g → c h * B h e = 0) :
    patchBoundary B D c e = 0 := by
  rw [patchBoundary_apply, ← Finset.sum_erase_add _ _ hf]
  have hg' : g ∈ D.erase f := Finset.mem_erase.mpr ⟨hfg.symm,hg⟩
  rw [← Finset.sum_erase_add _ _ hg']
  have hz : ∑ h ∈ (D.erase f).erase g, c h * B h e = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    have hh' := Finset.mem_erase.mp hh
    have hh'' := Finset.mem_erase.mp hh'.2
    exact hother h hh''.2 hh''.1 hh'.1
  rw [hz, zero_add, add_comm]
  exact hcancel

omit [Fintype F] [DecidableEq F] in
/-- A boundary edge with one contributing face has exactly its signed weight. -/
theorem patchBoundary_boundary_apply (B : F → E → ℚ) (D : Finset F) (c : F → ℚ)
    (e : E) {f : F} (hf : f ∈ D)
    (hother : ∀ h ∈ D, h ≠ f → c h * B h e = 0) :
    patchBoundary B D c e = c f * B f e := by
  rw [patchBoundary_apply]
  exact Finset.sum_eq_single_of_mem f hf hother

/-- Nonzero chains supported on disjoint independent patches cannot have
the same boundary, even up to any nonzero scalar. In particular a common
triangular cap would produce a forbidden rational two-cycle. -/
theorem disjoint_patch_boundary_ne (B : F → E → ℚ)
    (hB : LinearIndependent ℚ B) (D₁ D₂ : Finset F) (c₁ c₂ : F → ℚ)
    (hdis : Disjoint D₁ D₂) (f : F) (hf : f ∈ D₁) (hc : c₁ f ≠ 0) (a : ℚ) :
    patchBoundary B D₁ c₁ ≠ a • patchBoundary B D₂ c₂ := by
  classical
  intro heq
  rw [linearIndependent_iff'] at hB
  let w : F → ℚ := fun i => (if i ∈ D₁ then c₁ i else 0) -
    a * (if i ∈ D₂ then c₂ i else 0)
  have hh : ∑ i, w i • B i = 0 := by
    simp only [w, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h₁ : ∑ i : F, (if i ∈ D₁ then c₁ i else 0) • B i =
        patchBoundary B D₁ c₁ := by
      simp [patchBoundary]
    have h₂ : ∑ i : F, (if i ∈ D₂ then c₂ i else 0) • B i =
        patchBoundary B D₂ c₂ := by
      simp [patchBoundary]
    rw [h₁,h₂,heq,sub_self]
  have hz := hB Finset.univ w hh f (Finset.mem_univ f)
  have hn : f ∉ D₂ := fun hf₂ => Finset.disjoint_left.mp hdis hf hf₂
  exact hc (by simpa [w,hf,hn] using hz)

/-- The concrete replacement indexed by old faces: each designated pivot
represents a cap, all other face indices retain their original boundary. -/
def cappedBoundaries (B : F → E → ℚ) (P : Finset F)
    (D : F → Finset F) (c : F → F → ℚ) (i : F) : E → ℚ :=
  if i ∈ P then patchBoundary B (D i) (c i) else B i

/-- Distinct disjoint patches give diagonal pivot coefficients automatically. -/
theorem cappedBoundaries_linearIndependent (B : F → E → ℚ) (P : Finset F)
    (D : F → Finset F) (c : F → F → ℚ)
    (hB : LinearIndependent ℚ B)
    (hdis : (P : Set F).PairwiseDisjoint D)
    (hpivot : ∀ i ∈ P, i ∈ D i ∧ c i i ≠ 0) :
    LinearIndependent ℚ (cappedBoundaries B P D c) := by
  classical
  let a : F → F → ℚ := fun i j => if j ∈ D i then c i j else 0
  have hdiag (i : F) (hi : i ∈ P) : a i i ≠ 0 := by
    simp [a,(hpivot i hi).1,(hpivot i hi).2]
  have hoff (i : F) (hi : i ∈ P) (j : F) (hj : j ∈ P) (hne : i ≠ j) :
      a i j = 0 := by
    have hD : Disjoint (D i) (D j) := hdis hi hj hne
    have hn : j ∉ D i := fun h => Finset.disjoint_left.mp hD h (hpivot j hj).1
    simp [a,hn]
  have heq : cappedBoundaries B P D c = exchanged B P a := by
    funext i
    by_cases hi : i ∈ P
    · simp only [cappedBoundaries,hi,ite_true,exchanged,exchangeCoeff,a]
      simp [patchBoundary]
    · rw [cappedBoundaries,ite_eq_right hi,exchanged_of_notMem B P a hi]
  rw [heq]
  exact exchanged_linearIndependent B P a hB hdiag hoff

/-- For a genuine two-dimensional cellular chain complex, its second
boundary is this linear combination, and its rational H₂ vanishes exactly
when its columns are independent. There are no 3-cells in this model. -/
noncomputable def faceBoundaryMap (B : F → E → ℚ) :
    (F →₀ ℚ) →ₗ[ℚ] (E → ℚ) := Finsupp.linearCombination ℚ B

omit [Fintype F] [DecidableEq F] in
theorem faceBoundaryMap_ker_bot_iff (B : F → E → ℚ) :
    LinearMap.ker (faceBoundaryMap B) = ⊥ ↔ LinearIndependent ℚ B := by
  exact linearIndependent_iff_ker.symm

/-- Zero rational 2-cycle space is preserved by the simultaneous cap swap. -/
theorem cappedBoundaries_ker_bot (B : F → E → ℚ) (P : Finset F)
    (D : F → Finset F) (c : F → F → ℚ)
    (hB : LinearMap.ker (faceBoundaryMap B) = ⊥)
    (hdis : (P : Set F).PairwiseDisjoint D)
    (hpivot : ∀ i ∈ P, i ∈ D i ∧ c i i ≠ 0) :
    LinearMap.ker (faceBoundaryMap (cappedBoundaries B P D c)) = ⊥ := by
  apply (faceBoundaryMap_ker_bot_iff _).mpr
  exact cappedBoundaries_linearIndependent B P D c
    ((faceBoundaryMap_ker_bot_iff _).mp hB) hdis hpivot

end Boundaries

#print axioms patchBoundary_interior_zero
#print axioms patchBoundary_boundary_apply
#print axioms disjoint_patch_boundary_ne
#print axioms cappedBoundaries_linearIndependent
#print axioms cappedBoundaries_ker_bot

end RandomThresholds.Pruning
