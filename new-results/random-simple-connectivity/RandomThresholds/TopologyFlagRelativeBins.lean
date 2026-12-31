import RandomThresholds.TopologyFlagRelativeCoverage
import RandomThresholds.LocalGlobalRelativeEventEntropy

/-! Exact integer atlas budgets and weighted scalar bin consumption for
the actual flag near-surface and small-boundary models. -/
namespace RandomThresholds
open Finset Pruning PlanarEnumeration TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def flagSmallCodeBudget (q j H : ℕ) : ℕ :=
  126000*nearSurfaceRoleBound q (H+j+1)+2*j

def flagNearCodeBudget (q r R L0 : ℕ) : ℕ :=
  126000*nearSurfaceRoleBound q ((r-3*q)+2*(8*q/R)+9)+4*q/(L0+1)+8*q/R

def flagNearCodeFree (q R L0 : ℕ) : ℕ := 3*(8*q/R)+9+4*q/(L0+1)

theorem flagSmallCodeBudget_le (q j H : ℕ) :
    flagSmallCodeBudget q j H≤mergerRoleBudget 126002 q (H+j+1) := by
  unfold flagSmallCodeBudget mergerRoleBudget nearSurfaceRoleBound
  omega

theorem flagSmallCodeBudget_pos (q j H : ℕ) : 1≤flagSmallCodeBudget q j H := by
  unfold flagSmallCodeBudget nearSurfaceRoleBound
  omega

theorem flagNearCodeBudget_pos (q r R L0 : ℕ) : 1≤flagNearCodeBudget q r R L0 := by
  unfold flagNearCodeBudget nearSurfaceRoleBound
  generalize 8*q/R=a
  generalize 4*q/(L0+1)=b
  omega

theorem flagNearCodeBudget_le {q r H R L0 : ℕ} (hr : r≤3*q+H) :
    flagNearCodeBudget q r R L0≤mergerRoleBudget 126001 q (H+flagNearCodeFree q R L0) := by
  unfold flagNearCodeBudget flagNearCodeFree mergerRoleBudget nearSurfaceRoleBound
  generalize 8*q/R=a
  generalize 4*q/(L0+1)=b
  have h : (r-3*q)+2*a+9≤H+(3*a+9+b) := by omega
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right q h)
  omega

theorem nearSurfaceBudget_le_three (q : ℕ) {β t : ℝ} (hβ : 0≤β) (ht : 0<t) :
    nearSurfaceBudget 3 β t q≤3*q := by
  unfold nearSurfaceBudget
  apply Nat.ceil_le.mpr
  push_cast
  have h := div_nonneg hβ ht.le
  nlinarith [mul_nonneg h (Nat.cast_nonneg (α:=ℝ) q)]

theorem flagAtlasMarkLimit_code {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (S : Finset (FlagQFace G P)) (R L0 : ℕ) :
    flagAtlasMarkLimit G P S R L0=
    flagNearCodeBudget (flagSupportLabelCount G P S) (flagActualTests G P S).card R L0 := rfl

variable {n q D L b : ℕ} {κ : Type*}
variable (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))

theorem flag_relative_small_weight (j H r : ℕ) {ν ν' c E U : ℝ}
    (hn : 1≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hbudget : r+j+3=3*q+H)
    (hcut : smallBoundaryCut (ν'*c^3) (Real.log (n:ℝ)) q j)
    (hTop : (Nat.card (RelativeMarkedAtlas q D L b):ℝ)≤ν^q*Real.exp (E*((j:ℝ)+H+1)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 3 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    (∑ x∈flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F C r,
      (scaledParam 3 c n:ℝ)^(flagRelativeCodeTests C x).card)≤
        smallBoundaryTerm 3 (ν'*c^3) c E (Real.log (n:ℝ)) U q j H := by
  have h := flag_relative_good_weighted_sum F C (scaledParam 3 c n) r hν hν'
    (Real.exp_nonneg _) hTop hchild
  unfold smallBoundaryTerm
  rw [ite_eq_left hcut]
  exact h.trans_eq (by simpa using (smallBoundaryWeight_eq_actual (C:=E) (U:=U) (by decide : 0<(3:ℕ)) hn (hν.trans_le hν') hc hc1 hbudget))

theorem flag_relative_near_weight (H : ℕ) {ν ν' c E A β B U : ℝ}
    (hn : 2≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hcut : B*Real.log (n:ℝ)≤q)
    (hTop : (Nat.card (RelativeMarkedAtlas q D L b):ℝ)≤ν^q*
        Real.exp (A*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 3 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    (∑ x∈flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F C
      (nearSurfaceBudget 3 β (Real.log (n:ℝ)) q+H),
      (scaledParam 3 c n:ℝ)^(flagRelativeCodeTests C x).card)≤
        nearSurfaceTerm 3 (ν'*c^3) c E A β B (Real.log (n:ℝ)) U q H := by
  have h := flag_relative_good_weighted_sum F C (scaledParam 3 c n)
    (nearSurfaceBudget 3 β (Real.log (n:ℝ)) q+H) hν hν' (Real.exp_nonneg _) hTop hchild
  unfold nearSurfaceTerm
  rw [ite_eq_left hcut]
  exact h.trans (nearSurfaceWeight_ge_actual (by decide : 0<(3:ℕ)) hn (hν.trans_le hν') hc hc1)

end
end RandomThresholds
