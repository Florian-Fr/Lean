module

public import TopComb.Rips.Critical.SimplexLower
public import TopComb.Rips.Critical.ProjectivePacking
public import TopComb.Rips.Critical.RegularSimplex

@[expose] public section

/-! # The critical scale in the first dimension above the target sphere -/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Real

theorem half_pi_le_simplexAngle (n : ℕ) : π/2 ≤ simplexAngle n := by
  rw [← arccos_zero]
  exact arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem simplexAngle_lt_pi {n : ℕ} (hn : 1≤n) : simplexAngle n < π := by
  apply arccos_lt_pi.mpr
  rw [lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  linarith

/-- At the regular simplex scale the n+2 vertex lines span an antipodal
cross-polytope in the Rips complex, giving the required odd map on Sⁿ⁺¹. -/
theorem coindex_simplexAngle {n : ℕ} (hn : 1≤n) :
    CoindexGE (Rips.action (Rips.whole n) (simplexAngle_lt_pi hn)
      (show 0≤simplexAngle n from arccos_nonneg _)) (n+1) := by
  classical
  let p (i : Fin (n+2)) := projection n (RegularSimplex.vertex n i)
  have pair {i j : Fin (n+2)} (h : i ≠ j) : Rips.pdist (p i) (p j) = π-simplexAngle n := by
    unfold p
    rw [Rips.pdist_proj,Rips.sep,Rips.neg_right,RegularSimplex.angle_vertex_ne h]
    change min (simplexAngle n) (π-simplexAngle n) = _
    exact min_eq_right (by linarith [half_pi_le_simplexAngle n])
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have dist := pair h
    rw [eq] at dist
    linarith [Rips.pdist_self (p j),simplexAngle_lt_pi hn]
  let C := Finset.univ.image p
  have packed : Rips.Packed (π-simplexAngle n) C := by
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pair (fun eq => hxy (congrArg p eq))).ge
  have size : C.card = n+2 := by simp [C,Finset.card_image_of_injective _ inj]
  have large : n+2 ≤ Rips.packing n (π-simplexAngle n) :=
    le_csSup (Rips.packed_bdd n (sub_pos.mpr (simplexAngle_lt_pi hn))) ⟨C,packed,size⟩
  exact coindexGE_of_le (Rips.packing_coindex n (simplexAngle_lt_pi hn) (arccos_nonneg _)) (by omega)

/-- Theorem 5.2 of arXiv:2301.00246 in degree n+1. Both inequalities hold at the exact angular
radius. -/
theorem cnk_succ_eq_simplexAngle {n : ℕ} (hn : 1≤n) : cnk n (n+1) = simplexAngle n :=
  le_antisymm (cnk_le_of_coindex (arccos_nonneg _) (simplexAngle_lt_pi hn) (coindex_simplexAngle hn))
    (simplexAngle_le_cnk le_rfl)

end TopComb.Rips
