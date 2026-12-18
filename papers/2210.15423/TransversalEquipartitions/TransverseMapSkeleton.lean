module

public import TransversalEquipartitions.TransverseMapBase
public import TopComb.Index.Dihedral.OddOrbits

@[expose] public section

/-! # The lower skeleton in product coordinates -/

noncomputable section

open Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {n m e : ℕ}

/-- The product sphere points on the walls of the signed, ordered chamber. -/
def productSkeleton (n : ℕ) : Set (Amb n) :=
  {z | sphereConstraints n z = 0 ∧ z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) = 0}

theorem isCompact_productSkeleton (n : ℕ) : IsCompact (productSkeleton n) := by
  refine (isCompact_sphereConstraints n).inter_right (isClosed_eq ?_ continuous_const)
  fun_prop

theorem free_of_notMem_productSkeleton {z : Amb n} (hz : sphereConstraints n z = 0)
    (h : z ∉ productSkeleton n) : (dihedralCrdAct n m e).Free z := by
  have heq₀ : z 0 ≠ 0 := fun h₀ => h ⟨hz, by simp [h₀]⟩
  have heq₁ : z 1 ≠ 0 := fun h₁ => h ⟨hz, by simp [h₁]⟩
  have heq : z 1 ≠ z 0 := fun h₁ => h ⟨hz, by simp [h₁]⟩
  have hneg : z 1 ≠ -z 0 := fun h₁ => h ⟨hz, by rw [h₁]; simp⟩
  exact (free_of_ne (m := m) (e := e) heq₀ heq₁ heq hneg : (dihedralAct n m e).Free z)

/-- An equivariant map is nonzero on the entire skeleton if it is nonzero on the walls in the
chamber with nonnegative ordered leading coordinates. -/
theorem not_zero_on_productSkeleton {f : Amb n → Crd m e}
    (hf : (dihedralCrdAct n m e).Equivariant (fun p : ℝ × Amb n => f p.2))
    (hwall : ∀ z, sphereConstraints n z = 0 → 0 ≤ z 0 0 → z 0 0 ≤ z 1 0 →
      (z 0 0 = 0 ∨ z 0 0 = z 1 0) → f z ≠ 0) :
    ∀ z ∈ productSkeleton n, f z ≠ 0 := by
  have hneg (i : Fin 2) {z : Amb n} (hz : sphereConstraints n z = 0) :
      sphereConstraints n (ambNeg n i z) = 0 := by
    simpa [sphereConstraints, ambNeg_apply, norm_update_neg] using hz
  have hswap {z : Amb n} (hz : sphereConstraints n z = 0) :
      sphereConstraints n (ambSwap n z) = 0 := by
    rw [sphereConstraints_eq_zero_iff] at hz ⊢
    simpa [ambSwap_apply, and_comm] using hz
  have fneg (i : Fin 2) {z : Amb n} (hz : f z = 0) : f (ambNeg n i z) = 0 := by
    fin_cases i
    · simpa [dihedralCrdAct, hz] using hf.map_A₀ 0 z
    · simpa [dihedralCrdAct, hz] using hf.map_A₁ 0 z
  have fswap {z : Amb n} (hz : f z = 0) : f (ambSwap n z) = 0 := by
    simpa [dihedralCrdAct, hz] using hf.map_Aτ 0 z
  have hzero {z : Amb n} (hs : sphereConstraints n z = 0) (hz : f z = 0)
      (h₀ : z 0 0 = 0) : False := by
    by_cases h₁ : 0 ≤ z 1 0
    · exact hwall z hs h₀.ge (h₀ ▸ h₁) (Or.inl h₀) hz
    · have h₀' : ambNeg n 1 z 0 0 = 0 := by simpa [ambNeg_apply] using h₀
      have h₁' : 0 ≤ ambNeg n 1 z 1 0 := by simpa [ambNeg_apply] using (lt_of_not_ge h₁).le
      exact hwall _ (hneg 1 hs) h₀'.ge (h₀' ▸ h₁') (Or.inl h₀') (fneg 1 hz)
  have hequal {z : Amb n} (hs : sphereConstraints n z = 0) (hz : f z = 0)
      (h₀ : z 0 0 = z 1 0) : False := by
    by_cases h₁ : 0 ≤ z 0 0
    · exact hwall z hs h₁ h₀.le (Or.inr h₀) hz
    · let w := ambNeg n 1 (ambNeg n 0 z)
      have hw₀ : w 0 0 = -z 0 0 := by simp [w, ambNeg_apply]
      have hw₁ : w 1 0 = -z 1 0 := by simp [w, ambNeg_apply]
      have hw : w 0 0 = w 1 0 := by rw [hw₀, hw₁, h₀]
      exact hwall w (hneg 1 (hneg 0 hs)) (by rw [hw₀]; linarith) hw.le
        (Or.inr hw) (fneg 1 (fneg 0 hz))
  intro z h hz
  rcases h with ⟨hs, h⟩
  rcases mul_eq_zero.mp h with hxy | hsq
  · rcases mul_eq_zero.mp hxy with h₀ | h₁
    · exact hzero hs hz h₀
    · exact hzero (hswap hs) (fswap hz) (by simpa [ambSwap_apply] using h₁)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with h₀ | h₁
    · exact hequal hs hz h₀
    · exact hequal (hneg 1 hs) (fneg 1 hz) (by simpa [ambNeg_apply] using h₁)

theorem radialProduct_mem_productSkeleton {z : Amb n} (hz : z ∈ joinSkeleton n)
    (hEq : ‖z 0‖ = ‖z 1‖) : radialProduct z ∈ productSkeleton n := by
  have h₀ : z 0 ≠ 0 := by
    intro h
    have h' : z 1 = 0 := norm_eq_zero.mp (hEq.symm.trans (by simp [h]))
    have hj : jn z = 1 := hz.1
    simp [jn, h, h'] at hj
  have h₁ : z 1 ≠ 0 := by
    intro h
    exact h₀ (norm_eq_zero.mp (hEq.trans (by simp [h])))
  have hpoint (i : Fin 2) : radialProduct z i 0 = ‖z 0‖⁻¹ * z i 0 := by
    fin_cases i <;> simp [radialProduct, ← hEq]
  refine ⟨?_, ?_⟩
  · rw [radialProduct_eq_pointsAmbient h₀ h₁, sphereConstraints_pointsAmbient]
  rw [hpoint 0, hpoint 1]
  calc
    _ = ‖z 0‖⁻¹ ^ 4 * (z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2)) := by ring
    _ = 0 := by rw [hz.2, mul_zero]

end TransversalEquipartitions
