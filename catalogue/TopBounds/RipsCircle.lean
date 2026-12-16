module

public import TopBounds.Attr
public import TopComb.Rips.Critical.CircleUpper
public import TopComb.Index.Use
public import TopComb.Rips.CircleIndex
public import TopComb.Index.Relations

@[expose] public section

/-!
# Vietoris–Rips complexes of the circle

The Vietoris–Rips complex `VR(S¹; r)` of the circle with the geodesic metric (circumference `2π`),
`0 ≤ r < π`, with the weak topology of its geometric realization and the involution induced by the
antipodal map (`TopComb.Rips.action (TopComb.Rips.whole 1) hr h`), as in `TopBounds.RipsSphere`.

* `rips-circle.z2.coind`: for `2πl/(2l+1) < r < 2π(l+1)/(2l+3)`, `coind VR(S¹; r) = 2l + 1`. This is
  Theorem 5.1 of H. Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and
  Vietoris–Rips complexes*, arXiv:2301.00246: the critical scales are
  `c_{1,2l} = c_{1,2l+1} = 2πl/(2l+1)` (`TopComb.Rips.cnk_circle`). It agrees with the homotopy
  types `VR(S¹; r) ≃ S^{2l+1}` of M. Adamaszek and H. Adams, arXiv:1503.03669.
* `rips-circle.z2.ind`: for `0 ≤ r < 2π(l+1)/(2l+3)`, `ind VR(S¹; r) ≤ 2l + 1`, through the
  affine extension of the symmetric trigonometric moment curve `SM_{2l+2}` (Lemma 2.1 of
  arXiv:2106.14677, Theorem 5 of arXiv:1907.06276); with the coindex,
  `ind VR(S¹; r) = coind VR(S¹; r) = 2l + 1` for `2πl/(2l+1) < r < 2π(l+1)/(2l+3)`.
* `rips-circle.conn`, the upper bound: for `0 ≤ r < 2π(l+1)/(2l+3)`, `VR(S¹; r)` is not
  `(2l+1)`-connected, since connectivity `2l+1` gives coindex `2l+2` (relation R4).
-/

namespace TopBounds.RipsCircle

open TopComb TopComb.Rips Real

/-- **Odd maps from `S^{2l+1}` into the Vietoris–Rips complex of the circle**: for
`2πl/(2l+1) < r < π` there is an odd map `S^{2l+1} → VR(S¹; r)`. Theorem 5.1 of
arXiv:2301.00246. -/
@[topbounds "rips-circle.z2.coind"]
theorem coindexGE (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π) (hl : 2 * π * l / (2 * l + 1) < r) :
    CoindexGE (action (whole 1) hr h0) (2 * l + 1) :=
  coindex_of_cnk_lt ((cnk_circle_odd_le l).trans_lt hl) hr

/-- **No odd map from `S^{2l+2}` into the Vietoris–Rips complex of the circle** for
`r < 2π(l+1)/(2l+3)`. Theorem 5.1 of arXiv:2301.00246. -/
@[topbounds "rips-circle.z2.coind"]
theorem not_coindexGE (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    ¬ CoindexGE (action (whole 1) hr h0) (2 * l + 2) := fun hc => by
  have h := cnk_le_of_coindex h0 hr hc
  have he := cnk_circle_even (l + 1) (Nat.succ_pos l)
  rw [show 2 * (l + 1) = 2 * l + 2 by ring] at he
  rw [he] at h
  push_cast at h
  have : 2 * π * ((l : ℝ) + 1) / (2 * ((l : ℝ) + 1) + 1) = 2 * π * (l + 1) / (2 * l + 3) := by
    ring_nf
  linarith

/-- **The coindex of the Vietoris–Rips complex of the circle**: `coind VR(S¹; r) = 2l + 1` for
`2πl/(2l+1) < r < 2π(l+1)/(2l+3)`. Theorem 5.1 of arXiv:2301.00246. -/
@[topbounds "rips-circle.z2.coind"]
theorem coind_eq (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π) (hl : 2 * π * l / (2 * l + 1) < r)
    (hl' : r < 2 * π * (l + 1) / (2 * l + 3)) :
    letI := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
    Z2.coind (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization =
      (2 * l + 1 : ℕ) := by
  let _ := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
  have : ContinuousConstSMul ℤˣ
      (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization :=
    Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive _)
      (FlagComplex.continuous_action _)
  refine le_antisymm (Z2.le_of_forall_natCast_le fun m hm => ?_) (Z2.le_coind_iff.mpr
    ((Z2.coindexGE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr (coindexGE l h0 hr hl)))
  by_contra hlt
  have hm' : 2 * l + 2 ≤ m := by
    have : 2 * l + 1 < m := by exact_mod_cast not_le.mp hlt
    omega
  exact not_coindexGE l h0 hr hl' ((Z2.coindexGE_ofInvolution_iff
    (FlagComplex.action_involutive _)).mp ((Z2.le_coind_iff.mp hm).mono hm'))

/-- **An odd map from the Vietoris–Rips complex of the circle to `S^{2l+1}`** for
`0 ≤ r < 2π(l+1)/(2l+3)`: the affine extension of the symmetric trigonometric moment curve
`SM_{2l+2}` has no zero (Lemma 2.1 of arXiv:2106.14677). -/
@[topbounds "rips-circle.z2.ind"]
theorem indexLE (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    IndexLE (action (whole 1) hr h0) (2 * l + 1) :=
  indexLE_vr_circle l h0 hr hl

/-- **The index of the Vietoris–Rips complex of the circle**: `ind VR(S¹; r) ≤ 2l + 1` for
`0 ≤ r < 2π(l+1)/(2l+3)`. -/
@[topbounds "rips-circle.z2.ind"]
theorem ind_le (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    letI := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
    Z2.ind (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization ≤
      (2 * l + 1 : ℕ) :=
  letI := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
  Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr
    (indexLE l h0 hr hl))

/-- **The index of the Vietoris–Rips complex of the circle**: `ind VR(S¹; r) = 2l + 1` for
`2πl/(2l+1) < r < 2π(l+1)/(2l+3)`, with the coindex of Theorem 5.1 of arXiv:2301.00246 as the
lower bound. -/
@[topbounds "rips-circle.z2.ind"]
theorem ind_eq (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π) (hl : 2 * π * l / (2 * l + 1) < r)
    (hl' : r < 2 * π * (l + 1) / (2 * l + 3)) :
    letI := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
    Z2.ind (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization =
      (2 * l + 1 : ℕ) := by
  let _ := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
  have : ContinuousConstSMul ℤˣ
      (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization :=
    Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive _)
      (FlagComplex.continuous_action _)
  refine le_antisymm (ind_le l h0 hr hl') ?_
  rw [← coind_eq l h0 hr hl hl']
  exact Z2.coind_le_ind

/-- **The Vietoris–Rips complex of the circle is not `(2l+1)`-connected** for
`0 ≤ r < 2π(l+1)/(2l+3)`: connectivity `2l + 1` would give coindex `2l + 2`, above the index
`2l + 1`. With the homotopy type `VR(S¹; r) ≃ S^{2l+1}` of Adamaszek and Adams this is sharp. -/
@[topbounds "rips-circle.conn"]
theorem not_connGE (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    ¬ ConnGE (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization
      (2 * l + 1 : ℕ) := by
  intro hc
  let _ := Z2.ofInvolution (action (whole 1) hr h0) (FlagComplex.action_involutive _)
  have : ContinuousConstSMul ℤˣ
      (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization :=
    Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive _)
      (FlagComplex.continuous_action _)
  have h1 := (ConnGE.coindexGE (d := 2 * l + 2) (hc.mono (by push_cast; omega))).le_coind
  have h3 := (h1.trans Z2.coind_le_ind).trans (ind_le l h0 hr hl)
  have h4 : 2 * l + 2 ≤ 2 * l + 1 := by exact_mod_cast h3
  omega

/-- **The connectivity of the Vietoris–Rips complex of the circle is at most `2l`** for
`0 ≤ r < 2π(l+1)/(2l+3)`. -/
@[topbounds "rips-circle.conn"]
theorem conn_lt (l : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < π)
    (hl : r < 2 * π * (l + 1) / (2 * l + 3)) :
    conn (FlagComplex.complex (graph (whole 1) hr) (refl (whole 1) hr h0)).Realization <
      (((2 * l + 1 : ℕ) : ℤ) : WithTop ℤ) :=
  conn_lt_iff.mpr (not_connGE l h0 hr hl)

end TopBounds.RipsCircle
