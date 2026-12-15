module

public import TopComb.Index.Dihedral.FixedTarget
public import TopComb.Index.Dihedral.NonfreeHomotopy
public import TopComb.Index.Dihedral.HomotopyData

@[expose] public section

/-!
# Equivariant homotopies on the non-free part of the join

The diagonal and antidiagonal of the join have conjugate fixed target subspaces,
each of dimension `2m + e`. Under `n + 1 < 2m + e`, two dihedral maps that are nonzero on the
diagonal admit an equivariant homotopy whose joined maps are nonzero on the non-free part.
This is Proposition 6.2(b) of arXiv:2210.15423 (Remark 6.3 for `e = 0`) for `n + 1 < 2m + e`.
Its diagonal step is Proposition 5.3 and Remark 5.4 there, for restrictions of maps defined on
the whole product.

The extension uses the coordinates `(x + y) / √2` and `(x − y) / √2`. A correction on the
diagonal and its antipodal translate on the antidiagonal are added to the linear homotopy.
The correction has zero first coordinate, so the homotopy remains nonzero on the two axes.
-/

noncomputable section

open Set Metric

namespace TopComb.Dihedral

variable {n m e : ℕ}

private def diagScale : ℝ := (Real.sqrt 2)⁻¹

private theorem diagScale_pos : 0 < diagScale := by
  unfold diagScale
  positivity

private theorem diagScale_sq : diagScale ^ 2 * 2 = 1 := by
  simp [diagScale, inv_pow, Real.sq_sqrt]

private def diagCoord (z : Amb n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  diagScale • (z 0 + z 1)

private def antiDiagCoord (z : Amb n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  diagScale • (z 0 - z 1)

private theorem diagCoord_neg_zero (z : Amb n) :
    diagCoord (ambNeg n 0 z) = -antiDiagCoord z := by
  simp [diagCoord, antiDiagCoord, ambNeg_apply]
  module

private theorem antiDiagCoord_neg_zero (z : Amb n) :
    antiDiagCoord (ambNeg n 0 z) = -diagCoord z := by
  simp [diagCoord, antiDiagCoord, ambNeg_apply]
  module

private theorem diagCoord_neg_one (z : Amb n) :
    diagCoord (ambNeg n 1 z) = antiDiagCoord z := by
  simp [diagCoord, antiDiagCoord, ambNeg_apply, sub_eq_add_neg]

private theorem antiDiagCoord_neg_one (z : Amb n) :
    antiDiagCoord (ambNeg n 1 z) = diagCoord z := by
  simp [diagCoord, antiDiagCoord, ambNeg_apply]

private theorem diagCoord_swap (z : Amb n) : diagCoord (ambSwap n z) = diagCoord z := by
  simp [diagCoord, ambSwap_apply, add_comm]

private theorem antiDiagCoord_swap (z : Amb n) :
    antiDiagCoord (ambSwap n z) = -antiDiagCoord z := by
  simp only [antiDiagCoord, ambSwap_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  module

private theorem diagScale_smul_diagCoord (v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagScale • diagCoord (fun _ => v) = v := by
  calc
    diagScale • diagCoord (fun _ => v) = (diagScale ^ 2 * 2) • v := by
      simp only [diagCoord]
      module
    _ = v := by rw [diagScale_sq, one_smul]

private theorem norm_diagCoord_diag {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ ^ 2 + ‖v‖ ^ 2 = 1) : ‖diagCoord (fun _ => v)‖ = 1 := by
  have hn : ‖v‖ = diagScale := by
    nlinarith [norm_nonneg v, diagScale_pos, diagScale_sq]
  rw [diagCoord, show v + v = (2 : ℝ) • v by module, norm_smul, norm_smul,
    Real.norm_of_nonneg diagScale_pos.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hn]
  nlinarith [diagScale_sq]

/-- Extend a correction on the diagonal by its translate on the antidiagonal. -/
private def diagCorrection
    (D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e) (p : ℝ × Amb n) : Tgt m e :=
  diagTgtIncl m e (D (p.1, diagCoord p.2)) +
    tgtNeg m e 1 (diagTgtIncl m e (D (p.1, antiDiagCoord p.2)))

private theorem continuous_diagCorrection
    {D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e} (hD : Continuous D) :
    Continuous (diagCorrection D) := by
  unfold diagCorrection
  exact ((diagTgtIncl m e).continuous.comp (hD.comp (by unfold diagCoord; fun_prop))).add
    ((tgtNeg m e 1).continuous.comp ((diagTgtIncl m e).continuous.comp
      (hD.comp (by unfold antiDiagCoord; fun_prop))))

private theorem diagCorrection_equivariant
    {D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e}
    (hD : ∀ t v, D (t, -v) = diagCrdNeg m e (D (t, v))) :
    (dihedralAct n m e).Equivariant (diagCorrection D) := by
  have h11 (y : Tgt m e) : tgtNeg m e 1 (tgtNeg m e 1 y) = y :=
    (dihedralAct n m e).T₁_T₁ y
  have h10 (y : Tgt m e) :
      tgtNeg m e 1 (tgtNeg m e 0 y) = tgtNeg m e 0 (tgtNeg m e 1 y) :=
    ((dihedralAct n m e).T₀_T₁ y).symm
  have hτ1 (y : Tgt m e) :
      tgtSwap m e (tgtNeg m e 1 y) = tgtNeg m e 0 (tgtSwap m e y) :=
    (dihedralAct n m e).Tτ_T₁ y
  constructor
  · intro t z
    change diagCorrection D (t, ambNeg n 0 z) = tgtNeg m e 0 (diagCorrection D (t, z))
    simp only [diagCorrection, diagCoord_neg_zero, antiDiagCoord_neg_zero, hD,
      ← tgtNeg_both_diagTgtIncl, map_add, h10, h11]
    abel
  · intro t z
    change diagCorrection D (t, ambNeg n 1 z) = tgtNeg m e 1 (diagCorrection D (t, z))
    simp only [diagCorrection, diagCoord_neg_one, antiDiagCoord_neg_one, map_add, h11]
    abel
  · intro t z
    change diagCorrection D (t, ambSwap n z) = tgtSwap m e (diagCorrection D (t, z))
    simp only [diagCorrection, diagCoord_swap, antiDiagCoord_swap, hD,
      tgtNeg_one_diagTgtIncl_neg, map_add, hτ1, tgtSwap_diagTgtIncl]

private theorem diagCorrection_fst
    (D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e) (p : ℝ × Amb n) :
    (diagCorrection D p).1 = 0 := by
  simp [diagCorrection, diagTgtIncl_apply, tgtNeg_apply]

private theorem diagCorrection_diag
    {D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e}
    (hD0 : ∀ t, D (t, 0) = 0) (t : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagCorrection D (t, fun _ => v) = diagTgtIncl m e (D (t, diagCoord (fun _ => v))) := by
  simp [diagCorrection, antiDiagCoord, hD0]

/-- **Homotopy on the non-free part of the join**, with the `W₂` coordinate of the joined maps:
the homotopy of `exists_joinHomotopy_unshielded` keeps the first coordinate
`‖z₀‖² − ‖z₁‖²` fixed. On the middle level `‖z₀‖ = ‖z₁‖` it is therefore a homotopy in
`U₂^{⊕m} ⊕ (ℝ^e)²` between the two product maps, nonzero on the non-free part (Proposition 5.3
and Remark 5.4 of arXiv:2210.15423 for maps on the whole product). -/
theorem exists_joinHomotopy_unshielded_fst
    {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (hφ : IsD4Map φ ψ) (hFG : IsD4Map F G)
    (hdim : n + 1 < 2 * m + e)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hFd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G) :
    ∃ H : ℝ × Amb n → Tgt m e, IsJoinHomotopy φ F ψ G H ∧
      ∀ t z, (H (t, z)).1 = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e :=
    fun v => diagJoinMap φ ψ (diagScale • v)
  let g : EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e :=
    fun v => diagJoinMap F G (diagScale • v)
  have hf : Continuous f :=
    (continuous_diagJoinMap hφ.continuous_F hφ.continuous_G).comp (by fun_prop)
  have hg : Continuous g :=
    (continuous_diagJoinMap hFG.continuous_F hFG.continuous_G).comp (by fun_prop)
  have hfe (v : EuclideanSpace ℝ (Fin (n + 1))) : f (-v) = diagCrdNeg m e (f v) := by
    simp only [f, smul_neg, diagJoinMap_neg hφ]
  have hge (v : EuclideanSpace ℝ (Fin (n + 1))) : g (-v) = diagCrdNeg m e (g v) := by
    simp only [g, smul_neg, diagJoinMap_neg hFG]
  have hf0 : f 0 = 0 := by simp [f, diagJoinMap_zero]
  have hg0 : g 0 = 0 := by simp [g, diagJoinMap_zero]
  have hfn (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ∈ sphere 0 1) : f v ≠ 0 := by
    apply diagJoinMap_ne_zero hφ hφd
    exact smul_ne_zero diagScale_pos.ne' (by intro h; simp [h] at hv)
  have hgn (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ∈ sphere 0 1) : g v ≠ 0 := by
    apply diagJoinMap_ne_zero hFG hFd
    exact smul_ne_zero diagScale_pos.ne' (by intro h; simp [h] at hv)
  obtain ⟨K, hKc, hKe, hK0, hK1, hKz, hKn⟩ :=
    AntipodalHomotopy.exists_nonzero_homotopy_zero
      (diagCrdNeg m e).toContinuousLinearMap diagCrdNeg_involutive
      (by simpa only [finrank_diagCrd] using hdim) hf hg hfe hge hf0 hg0 hfn hgn
  let D : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → DiagCrd m e :=
    fun p => K p - ((1 - p.1) • f p.2 + p.1 • g p.2)
  have hDc : Continuous D := by fun_prop
  have hDe (t : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
      D (t, -v) = diagCrdNeg m e (D (t, v)) := by
    simp only [D, hKe, hfe, hge, map_sub, map_add, map_smul,
      ContinuousLinearEquiv.coe_coe]
  have hDz (t : ℝ) : D (t, 0) = 0 := by simp [D, hKz, hf0, hg0]
  have hD0 (v : EuclideanSpace ℝ (Fin (n + 1))) : D (0, v) = 0 := by simp [D, hK0]
  have hD1 (v : EuclideanSpace ℝ (Fin (n + 1))) : D (1, v) = 0 := by simp [D, hK1]
  let L : ℝ × Amb n → Tgt m e :=
    fun p => (1 - p.1) • joinMap φ ψ p.2 + p.1 • joinMap F G p.2
  have hjφ := continuous_joinMap hφ.continuous_F hφ.continuous_G
  have hjFG := continuous_joinMap hFG.continuous_F hFG.continuous_G
  have hLc : Continuous L := by fun_prop
  have hLe : (dihedralAct n m e).Equivariant L := by
    constructor
    · intro t z
      simp only [L, dihedralAct, ambNeg_apply, joinMap_update_neg hφ,
        joinMap_update_neg hFG, map_add, map_smul, ContinuousLinearEquiv.coe_coe]
    · intro t z
      simp only [L, dihedralAct, ambNeg_apply, joinMap_update_neg hφ,
        joinMap_update_neg hFG, map_add, map_smul, ContinuousLinearEquiv.coe_coe]
    · intro t z
      simp only [L, dihedralAct, ambSwap_apply, joinMap_comp_swap hφ,
        joinMap_comp_swap hFG, map_add, map_smul, ContinuousLinearEquiv.coe_coe]
  let H : ℝ × Amb n → Tgt m e := fun p => L p + diagCorrection D p
  have hHc : Continuous H := hLc.add (continuous_diagCorrection hDc)
  have hHe : (dihedralAct n m e).Equivariant H :=
    (dihedralAct n m e).equivariant_add hLe (diagCorrection_equivariant hDe)
  have hHfst (t : ℝ) (z : Amb n) : (H (t, z)).1 = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := by
    simp only [H, L, Prod.fst_add, Prod.smul_fst, diagCorrection_fst, joinMap, smul_eq_mul]
    ring
  have hHdiag (t : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
      H (t, fun _ => v) = diagTgtIncl m e (K (t, diagCoord (fun _ => v))) := by
    rw [show H (t, fun _ => v) = L (t, fun _ => v) + diagCorrection D (t, fun _ => v) from rfl,
      diagCorrection_diag hDz, show L (t, fun _ => v) =
        (1 - t) • joinMap φ ψ (fun _ => v) + t • joinMap F G (fun _ => v) from rfl,
      joinMap_diag_eq hφ, joinMap_diag_eq hFG]
    change (1 - t) • diagTgtIncl m e (diagJoinMap φ ψ v) +
      t • diagTgtIncl m e (diagJoinMap F G v) +
      diagTgtIncl m e (K (t, diagCoord (fun _ => v)) -
        ((1 - t) • f (diagCoord (fun _ => v)) + t • g (diagCoord (fun _ => v)))) = _
    simp only [f, g, diagScale_smul_diagCoord, map_sub, map_add, map_smul]
    abel
  have hHdiag_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Amb n}
      (hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1) (hd : z 1 = z 0) : H (t, z) ≠ 0 := by
    have heq : z = fun _ => z 0 := by
      ext i
      fin_cases i <;> simp [hd]
    have hv : ‖z 0‖ ^ 2 + ‖z 0‖ ^ 2 = 1 := by simpa [hd] using hz
    rw [heq, hHdiag, ne_eq, diagTgtIncl_eq_zero_iff]
    exact hKn t ht _ (mem_sphere_zero_iff_norm.2 (norm_diagCoord_diag hv))
  refine ⟨H, ⟨hHc, hHe, ?_, ?_, ?_⟩, hHfst⟩
  · intro z
    simp [H, L, diagCorrection, hD0]
  · intro z
    simp [H, L, diagCorrection, hD1]
  · intro t ht z hz hnf
    rcases hnf with hz0 | hz1 | hd | ha
    · intro hzero
      have hh : (H (t, z)).1 = 0 := congrArg Prod.fst hzero
      rw [hHfst, hz0, norm_zero] at hh
      rw [hz0, norm_zero] at hz
      nlinarith
    · intro hzero
      have hh : (H (t, z)).1 = 0 := congrArg Prod.fst hzero
      rw [hHfst, hz1, norm_zero] at hh
      rw [hz1, norm_zero] at hz
      nlinarith
    · exact hHdiag_ne ht hz hd
    · have hz' : ‖(ambNeg n 1 z) 0‖ ^ 2 + ‖(ambNeg n 1 z) 1‖ ^ 2 = 1 := by
        simpa [ambNeg_apply] using hz
      have hd' : (ambNeg n 1 z) 1 = (ambNeg n 1 z) 0 := by simp [ambNeg_apply, ha]
      have hn := hHdiag_ne ht hz' hd'
      intro hzero
      apply hn
      change H (t, (dihedralAct n m e).A₁ z) = 0
      rw [hHe.map_A₁, hzero, map_zero]

/-- **Homotopy on the non-free part of the join**: Proposition 6.2(b) of arXiv:2210.15423
(Remark 6.3 for `e = 0`) for `n + 1 < 2m + e`. The two maps need only be nonzero on the
diagonal; the target dimension condition allows an equivariant homotopy in the punctured
swap-fixed representation. -/
theorem exists_joinHomotopy_unshielded
    {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (hφ : IsD4Map φ ψ) (hFG : IsD4Map F G)
    (hdim : n + 1 < 2 * m + e)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hFd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G) :
    ∃ H : ℝ × Amb n → Tgt m e, IsJoinHomotopy φ F ψ G H :=
  (exists_joinHomotopy_unshielded_fst hφ hFG hdim hφd hFd).imp fun _ h => h.1

end TopComb.Dihedral
