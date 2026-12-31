import RandomThresholds.PlanarEnumerationCatalanAlgebra
namespace RandomThresholds.PlanarEnumeration
open Finset PowerSeries

noncomputable def brownChange : PowerSeries ℚ := X*(1-X)^3

theorem brownChange_constant : brownChange.constantCoeff=0 := by simp [brownChange]

theorem brownChange_unit : IsUnit (brownChange.coeff 1) := by
  unfold brownChange
  rw [coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff_apply]
  simp

noncomputable def brownU : PowerSeries ℚ := brownChange.substInvOfIsUnit brownChange_unit

theorem brownU_constant : brownU.constantCoeff=0 := by simp [brownU]

theorem brownU_hasSubst : HasSubst brownU := HasSubst.substInvOfIsUnit _ _

theorem brownU_equation : brownU*(1-brownU)^3=X := by
  have h := subst_substInvOfIsUnit_right brownChange brownChange_constant brownChange_unit
  change brownChange.subst brownU=X at h
  unfold brownChange at h
  rw [subst_mul brownU_hasSubst,subst_pow brownU_hasSubst,subst_sub brownU_hasSubst,subst_X brownU_hasSubst] at h
  have h1 : (1 : PowerSeries ℚ).subst brownU=1 := by
    rw [← coe_substAlgHom (R:=ℚ) brownU_hasSubst]
    exact map_one _
  rwa [h1] at h

noncomputable def brownV : PowerSeries ℚ := (1-brownU)⁻¹

theorem brownUV : (1-brownU)*brownV=1 := by
  unfold brownV
  apply PowerSeries.mul_inv_cancel
  simp [brownU_constant]

noncomputable def brownSeries (j : ℕ) : PowerSeries ℚ := brown brownU brownV j

theorem brownSeries_zero : brownSeries 0=1 := brown_zero brownUV

theorem brownSeries_tutte (m : ℕ) :
    brownSeries (m+1)+X*brownSeries 1*brownSeries (m+1) =
      X*brownSeries (m+2) + ∑ i : Fin (m+1),brownSeries i.val*brownSeries (m-i.val) := by
  have h := brown_tutte brownUV m
  rw [brownU_equation] at h
  exact h

/-- Actual ordinary disk candidate coefficients (m+3 boundary vertices). -/
noncomputable def brownCoeff (m n : ℕ) : ℚ := coeff n (brownSeries (m+1))

noncomputable def brownConv (l r n : ℕ) : ℚ :=
  ∑ i : Fin (n+1), brownCoeff l i.val * brownCoeff r (n-i.val)

theorem brownCoeff_mul (l r n : ℕ) :
    coeff n (brownSeries (l+1)*brownSeries (r+1)) = brownConv l r n := by
  unfold brownConv brownCoeff
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (brownSeries (l+1))*coeff j (brownSeries (r+1))),sum_range]

noncomputable def brownBoundary (m n : ℕ) : ℚ :=
  coeff n (∑ i : Fin (m+1),brownSeries i.val*brownSeries (m-i.val))

theorem brownBoundary_triangle (n : ℕ) : brownBoundary 0 n=if n=0 then 1 else 0 := by
  simp [brownBoundary,brownSeries_zero,coeff_one]

theorem brownBoundary_quad (n : ℕ) : brownBoundary 1 n=2*brownCoeff 0 n := by
  unfold brownBoundary brownCoeff
  rw [Fin.sum_univ_two]
  simp [brownSeries_zero,two_mul]

theorem brownBoundary_large (m n : ℕ) :
    brownBoundary (m+2) n=2*brownCoeff (m+1) n+∑ i : Fin (m+1),brownConv (m-i.val) i.val n := by
  unfold brownBoundary
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [Fin.val_zero,Nat.sub_zero,brownSeries_zero,one_mul,Fin.val_last,Fin.val_succ,Nat.sub_self,mul_one,map_add,map_sum]
  have hsum : (∑ x : Fin (m+1), coeff n (brownSeries (x.castSucc.val+1)*brownSeries (m+2-(x.castSucc.val+1)))) =
      ∑ i : Fin (m+1),brownConv (m-i.val) i.val n := by
    apply sum_congr rfl
    intro i _
    have hi := i.isLt
    have he : m+2-(i.val+1)=m-i.val+1 := by omega
    rw [Fin.val_castSucc,he,mul_comm,brownCoeff_mul]
  rw [hsum]
  unfold brownCoeff
  ring

theorem brownCoeff_zero (m : ℕ) : brownCoeff m 0=brownBoundary m 0 := by
  have h := congrArg (coeff 0) (brownSeries_tutte m)
  rw [mul_assoc X] at h
  simp only [map_add,coeff_zero_X_mul,add_zero,zero_add] at h
  exact h

theorem brownCoeff_recursion (m n : ℕ) :
    brownCoeff m (n+1)+brownConv 0 m n=brownCoeff (m+1) n+brownBoundary m (n+1) := by
  have h := congrArg (coeff (n+1)) (brownSeries_tutte m)
  rw [mul_assoc X] at h
  simp only [map_add,coeff_succ_X_mul,brownCoeff_mul] at h
  exact h

#print axioms brownSeries_tutte
#print axioms brownCoeff_recursion
end RandomThresholds.PlanarEnumeration
