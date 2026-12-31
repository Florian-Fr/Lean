import RandomThresholds.LocalGlobal

/-! The local-to-global arithmetic allows an additive perimeter cost in
minimum-area subdiagram replacement. This is useful for strict simplicial
domains, where a private rim collar prevents accidental identification
of nonboundary diagonals when gluing. The collar topology and diagram
replacement remain geometric obligations; this file formalizes precisely
how the additive loss propagates to the global constants. -/

namespace RandomThresholds.LocalGlobal
variable {Diagram : Type*}

/-- Region certificate allowing replacement cost at most lambda times
its boundary length. The listed diagrams are minimum-area fillings of
the respective hole and outer cycles. -/
structure ApproxRegionHull (area perimeter : Diagram → ℕ) (original : Diagram) (lam : ℝ) where
  regionArea : ℕ
  regionPerimeter : ℕ
  holes : List Diagram
  hull : Diagram
  properHole : ∀ h ∈ holes, area h < area original
  holePerimeter : (holes.map perimeter).sum ≤ regionPerimeter
  hullPerimeter : perimeter hull ≤ regionPerimeter
  hullAreaUpper : (area hull : ℝ) ≤ regionArea + (holes.map area).sum + lam*(holes.map perimeter).sum
  regionAreaUpper : (regionArea : ℝ) ≤ area hull + lam*perimeter hull

structure ApproxRegionDivision (area perimeter : Diagram → ℕ) (original : Diagram)
    (m : ℕ) (lam delta : ℝ) where
  regions : List (ApproxRegionHull area perimeter original lam)
  smallRegion : ∀ R ∈ regions, R.regionArea ≤ m
  areaPartition : (regions.map ApproxRegionHull.regionArea).sum = area original
  perimeterBudget : ((regions.map ApproxRegionHull.regionPerimeter).sum : ℝ) ≤
    perimeter original + delta * area original

/-- The local inequality on minimum-area fillings implies the region
inequality with precisely the collar loss lam added to its coefficient. -/
theorem approx_region_bound (area perimeter : Diagram → ℕ) (original : Diagram)
    (lam : ℝ) (R : ApproxRegionHull area perimeter original lam) (m : ℕ) (c K : ℝ)
    (hc : 0 < c) (hlam : 0 ≤ lam) (hK : 0 ≤ K) (hsmall : R.regionArea ≤ m)
    (hholes : ∀ h ∈ R.holes, (area h : ℝ) ≤ K*perimeter h)
    (hlocal : ∀ d : Diagram, (area d : ℝ) ≤ m*(1+(K+lam)/(c+lam)) → (area d : ℝ) ≤ c*perimeter d) :
    (R.regionArea : ℝ) ≤ (c+lam)*R.regionPerimeter := by
  by_contra! hbad
  have hcl : 0 < c+lam := by linarith
  have hP : (R.regionPerimeter : ℝ) ≤ m/(c+lam) := by
    apply (le_div_iff₀ hcl).2
    have hm : (R.regionArea : ℝ) ≤ m := by exact_mod_cast hsmall
    nlinarith
  have hh := list_sum_linear_bound R.holes area perimeter K hholes
  have hp : ((R.holes.map perimeter).sum : ℝ) ≤ R.regionPerimeter := by exact_mod_cast R.holePerimeter
  have hH : ((R.holes.map area).sum : ℝ) + lam*((R.holes.map perimeter).sum : ℝ) ≤ (K+lam)*(m/(c+lam)) := by
    calc
      _ ≤ (K+lam)*((R.holes.map perimeter).sum : ℝ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp.trans hP) (by linarith)
  have hR : (R.regionArea : ℝ) ≤ m := by exact_mod_cast hsmall
  have hHull : (area R.hull : ℝ) ≤ m*(1+(K+lam)/(c+lam)) := by
    have hEq : (K+lam)*((m:ℝ)/(c+lam)) = m*((K+lam)/(c+lam)) := by ring
    rw [hEq] at hH
    have hhull := R.hullAreaUpper
    rw [mul_add,mul_one]
    linarith
  have hL := hlocal R.hull hHull
  have hper : (perimeter R.hull : ℝ) ≤ R.regionPerimeter := by exact_mod_cast R.hullPerimeter
  have h := R.regionAreaUpper
  have h' := mul_le_mul_of_nonneg_left hper hcl.le
  nlinarith

/-- Global linear bound from small-area regions and the exact additive
replacement estimate. The separator and actual geometric certificates
remain independently required. -/
theorem local_to_global_with_collar (area perimeter : Diagram → ℕ)
    (m : ℕ) (c K lam delta : ℝ) (hc : 0 < c) (hlam : 0 ≤ lam) (hK : 2*(c+lam) ≤ K)
    (hdelta : (c+lam)*delta ≤ 1/2)
    (hlocal : ∀ d : Diagram, (area d : ℝ) ≤ m*(1+(K+lam)/(c+lam)) → (area d : ℝ) ≤ c*perimeter d)
    (hdivide : ∀ d : Diagram, m < area d → Nonempty (ApproxRegionDivision area perimeter d m lam delta)) :
    ∀ d : Diagram, (area d : ℝ) ≤ K*perimeter d := by
  classical
  have hcl : 0 < c+lam := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hKc : c ≤ K := by linarith
  intro d
  by_contra! hbad
  let P : ℕ → Prop := fun n => ∃ e : Diagram, area e = n ∧ K*perimeter e < (area e : ℝ)
  have hP : ∃ n, P n := ⟨area d,d,rfl,hbad⟩
  obtain ⟨e,he,hebad⟩ := Nat.find_spec hP
  have hsmaller : ∀ u : Diagram, area u < area e → (area u : ℝ) ≤ K*perimeter u := by
    intro u hu
    by_contra! hb
    exact Nat.find_min hP (by rwa [← he]) (show P (area u) from ⟨u,rfl,hb⟩)
  have hKdiv : 0 ≤ (K+lam)/(c+lam) := div_nonneg (by linarith) hcl.le
  have hmval : (m:ℝ) ≤ m*(1+(K+lam)/(c+lam)) := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hKdiv]
  have hlarge : m < area e := by
    by_contra! hsmall
    have hsmall' : (area e : ℝ) ≤ m := by exact_mod_cast hsmall
    have hL := hlocal e (hsmall'.trans hmval)
    exact (not_lt_of_ge (hL.trans (mul_le_mul_of_nonneg_right hKc (Nat.cast_nonneg _)))) hebad
  obtain ⟨division⟩ := hdivide e hlarge
  have hR : ∀ R ∈ division.regions, (R.regionArea : ℝ) ≤ (c+lam)*R.regionPerimeter := by
    intro R hR
    exact approx_region_bound area perimeter e lam R m c K hc hlam hK₀ (division.smallRegion R hR)
      (fun u hu => hsmaller u (R.properHole u hu)) hlocal
  have hsum := list_sum_linear_bound division.regions ApproxRegionHull.regionArea ApproxRegionHull.regionPerimeter (c+lam) hR
  rw [division.areaPartition] at hsum
  have hmain := hsum.trans (mul_le_mul_of_nonneg_left division.perimeterBudget hcl.le)
  have haux := mul_le_mul_of_nonneg_right hdelta (Nat.cast_nonneg (area e) : (0:ℝ) ≤ area e)
  have hL : (area e : ℝ) ≤ 2*(c+lam)*perimeter e := by nlinarith
  exact (not_lt_of_ge (hL.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)))) hebad

end RandomThresholds.LocalGlobal
