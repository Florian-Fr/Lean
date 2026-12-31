import RandomThresholds.LocalGlobalNearSurfaceProbability
import RandomThresholds.LocalGlobalAmbientCompression

/-! Literal integer size cutoffs connecting bad support cardinalities
with the sharp entropy sums. A single finite weighted exclusion event
can then imply the uniform ambient support-size condition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

def smallBoundaryCoefficient (ρ L : ℝ) : ℕ :=
  ⌈7*L/(-Real.log ρ)⌉₊

theorem smallBoundaryCut_of_size_violation {ρ L : ℝ} (_hρ : 0<ρ) (_hρ1 : ρ<1)
    {q j : ℕ} (h : smallBoundaryCoefficient ρ L*(j+1)<q) :
    smallBoundaryCut ρ L q j := by
  have ht := Nat.le_ceil (7*L/(-Real.log ρ))
  have ht' := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ)≤(j:ℝ)+1)
  have h' : (smallBoundaryCoefficient ρ L:ℝ)*((j:ℝ)+1) < (q:ℝ) := by exact_mod_cast h
  unfold smallBoundaryCut
  exact (show 7/(-Real.log ρ)*((j:ℝ)+1)*L ≤ (q:ℝ) from by
    have he : 7 / (-Real.log ρ) * ((j:ℝ)+1)*L = (7*L/(-Real.log ρ))*((j:ℝ)+1) := by ring
    rw [he]
    exact ht'.trans (le_of_lt h'))

theorem smallBoundaryCoefficient_pos {ρ L : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (hL : 0<L) :
    1 ≤ smallBoundaryCoefficient ρ L := by
  have hp : 0 < 7*L/(-Real.log ρ) := div_pos (by positivity) (neg_pos.mpr (Real.log_neg hρ hρ1))
  have h := hp.trans_le (Nat.le_ceil _)
  change 0 < (smallBoundaryCoefficient ρ L:ℝ) at h
  exact_mod_cast h

namespace Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)

/-- Exact local-support boundedness from absence of a witnessed bad
size bin. A caller supplies an actual certificate event that covers
each violation; this lemma does not assume that coverage. -/
theorem ambientPureLabelBound_of_no_bad_bin (M : ℕ) (ρ L : ℝ)
    (hρ : 0<ρ) (hρ1 : ρ<1) (clean : Set F→ℕ→Prop)
    (exclude : ∀ (P : Set F) (j : ℕ),
      letI : Fintype P := Fintype.ofFinite _
      letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
      0<j → Nat.card (X.SupportVertex P)≤M →
      (X.supportComplex P).DualConnected → (X.supportComplex P).normalizedChi≤1 →
      (X.supportComplex P).freeEdges.card≤j → clean P j →
      ¬smallBoundaryCut ρ L (Nat.card (X.SupportVertex P)) j) :
    AmbientPureLabelBound X M (smallBoundaryCoefficient ρ L) clean := by
  intro P j hj hM hdual hchi hfree hclean
  by_contra! h
  exact (exclude P j hj hM hdual hchi hfree hclean)
    (smallBoundaryCut_of_size_violation hρ hρ1 h)

end Pruning
#print axioms smallBoundaryCut_of_size_violation
#print axioms Pruning.ambientPureLabelBound_of_no_bad_bin
end RandomThresholds
