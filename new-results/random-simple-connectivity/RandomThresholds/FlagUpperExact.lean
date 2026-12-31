import RandomThresholds.PlanarEnumerationDecorationBijection
import RandomThresholds.IrredFormalSingularity
import RandomThresholds.IrredSubcriticalValue
import RandomThresholds.FlagUpperAssembly

open PowerSeries
open scoped Classical
noncomputable section

namespace RandomThresholds
open PlanarEnumeration IrredFormalSingularity

/-- Exact formal composition of the genuine rooted irreducible sphere
counting series, not a numerical approximation or abstract alphabet
hypothesis. The degree-zero term is the bare triangular disk. -/
theorem actual_root_composition :
    brownSeries 1=1+brownSeries 1*actualI.subst (X*(brownSeries 1)^2) := by
  apply PowerSeries.ext
  intro n
  rw [map_add,coeff_one]
  cases n with
  | zero =>
    simp only [ite_true]
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,map_mul]
    have hX : (X*(brownSeries 1)^2 : PS).constantCoeff=0 := by rw [map_mul,constantCoeff_X,zero_mul]
    have hi : actualI.constantCoeff=0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [actualI]
    have hc : constantCoeff (R:=ℚ) (actualI.subst (X*(brownSeries 1)^2):PS)=0 := by
      rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hX,hi,map_zero]
    rw [hc,mul_zero,add_zero]
    have hb := brownCoeff_zero 0
    change (brownSeries 1).coeff 0=brownBoundary 0 0 at hb
    rw [coeff_zero_eq_constantCoeff_apply,brownBoundary_triangle] at hb
    simpa using hb
  | succ n =>
    have hne : n+1≠0 := Nat.succ_ne_zero n
    rw [ite_eq_right hne,zero_add]
    let W := Fin (n+1+5)
    have hsize : n+1+5≤Nat.card W := by simp [W]
    have hb := rootedDisk_count_brown (V:=W) 0 (n+1) (by simpa using hsize)
    have hcount := rootDecoration_actual_count (V:=W) (show 0<n+1 by omega) hsize
    have hc := rootDecoration_count_stable W (n+1) hsize
    change (rootedDiskCount W 0 (n+1):ℚ)=(brownSeries 1).coeff (n+1) at hb
    rw [hcount] at hb
    exact hb.symm.trans hc

/-- The genuine sharp flag-complex simple-connectivity upper threshold,
with no assumed template, entropy, or geometric catalogue result. -/
theorem flag_sharp_upper : FlagUpperThreshold :=
  flag_upper_of_catalogues (catalogue_of_formal_composition actual_root_composition)

/-- Exact irreducible enumeration and marked derivative at the critical
parameter and below, for the actual finite rooted sphere classes. -/
theorem actual_irred_series_values {t : ℝ} (ht : 0<t) (ht' : t≤1/2) :
    Summable (fun n => classCoeff n*(Pruning.fuseZ t)^(n+1)) ∧
    Pruning.rootSeries classCoeff (Pruning.fuseZ t)=Pruning.fuseC t ∧
    Summable (Pruning.rootDerivTerm classCoeff (Pruning.fuseZ t)) ∧
    (∑' n, Pruning.rootDerivTerm classCoeff (Pruning.fuseZ t) n)=FusySupercritical.parameterSlope t :=
  IrredSubcriticalValue.exact_irred_values actual_root_composition ht ht'

end RandomThresholds
