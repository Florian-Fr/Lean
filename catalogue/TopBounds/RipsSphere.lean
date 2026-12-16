module

public import TopBounds.Attr
public import TopComb.Index.Use
public import TopComb.Rips.Coindex
public import TopComb.SphericalCodes.Covering
public import TopComb.OddMaps.RipsUpper
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Rips.Critical.Nets
public import TopComb.Rips.SphereConn
public import TopComb.Index.Relations

@[expose] public section

/-!
# Vietoris–Rips complexes of spheres

The Vietoris–Rips complex `VR(S^d; r)` of the sphere with the geodesic metric, `0 ≤ r < π`
(`TopComb.Rips.vr (TopComb.Rips.whole d) hr h`): the flag complex whose simplices are the finite
sets of points of `S^d` with pairwise angles at most `r`, with the weak topology of its geometric
realization and the involution induced by the antipodal map (`TopComb.Rips.action`). The statements
write it as the flag complex `FlagComplex.complex (graph (whole d) hr) (refl (whole d) hr h)`, which
is `Rips.vr` by definition, and regard it as a ℤ/2-space through `TopComb.Z2.ofInvolution`.

* `rips-sphere.z2.sandwich`: `P_d(π - r) - 1 ≤ coind VR(S^d; r) ≤ ind VR(S^d; r) ≤
  C_d((π - r)/2) - 1`, where `P_d(δ)` (`TopComb.Rips.packing d δ`) is the largest number of points
  of `ℝP^d` with pairwise distances at least `δ`, and `C_d(ε)` (`TopComb.Rips.covering d ε`) is the
  least number of open balls of radius `ε` covering `ℝP^d`, for the angle metric of `ℝP^d`.
* `rips-sphere.z2.odd-upper`: if an `(n + 1)`-dimensional space of continuous odd functions on
  `S^d` has, for every set of diameter at most `r`, a function positive on that set, then
  `ind VR(S^d; r) ≤ n`.
* `rips-sphere.z2.simplex`: the coindex of `VR(S^n; r)` jumps from `n` (for `0 < r < θ_n`) to at
  least `n + 2` at the regular simplex angle `θ_n = arccos(-1/(n+1))`
  (`TopComb.Rips.simplexAngle n`), for `n ≥ 1`: Theorem 5.2 of H. Adams et al., arXiv:2301.00246
  (`c_{n,n+1} = c_{n,n+2} = θ_n`).
* `rips-sphere.conn`: for `0 < δ < π` and `n ≥ 1`, if no `2k + 2` closed balls of radius `δ`
  cover `S^n` then `VR(S^n; π - δ)` is `k`-connected, and `conn VR(S^n; π - δ) ≤ C_n(δ/2) - 2`:
  Theorem 1.1 of H. Adams, J. Bush, Ž. Virk, arXiv:2407.15818, for the closed complex; and their
  Corollary 1.3: the connectivity of `VR(S^n; r)` is finite and unbounded as `r → π`.

The first two are the Vietoris–Rips forms of Theorems 2, 3 and 4 of H. Adams, J. Bush, F. Frick,
*The topology of projective codes and the distribution of zeros of odd maps*, arXiv:2106.14677,
which states them for Vietoris–Rips metric thickenings.
-/

namespace TopBounds.RipsSphere

open TopComb TopComb.Rips

/-! ### The packing and covering sandwich -/

/-- **The packing lower bound for the coindex**: `coind VR(S^d; r) ≥ P_d(π - r) - 1` for
`0 ≤ r < π`. Lifts of a packing of `ℝP^d` with separation `π - r` span the boundary of a
cross-polytope in `VR(S^d; r)`. Theorem 2 of arXiv:2106.14677, for Vietoris–Rips complexes. -/
@[topbounds "rips-sphere.z2.sandwich"]
theorem le_coind (d : ℕ) {r : ℝ} (hr : r < Real.pi) (h : 0 ≤ r) :
    letI := Z2.ofInvolution (action (whole d) hr h) (FlagComplex.action_involutive _)
    ((packing d (Real.pi - r) - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.coind
      (FlagComplex.complex (graph (whole d) hr) (refl (whole d) hr h)).Realization :=
  letI := Z2.ofInvolution (action (whole d) hr h) (FlagComplex.action_involutive _)
  ((Z2.coindexGE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr
    (packing_coindex d hr h)).le_coind

/-- **The covering upper bound for the index**: `ind VR(S^d; r) ≤ C_d((π - r)/2) - 1` for
`0 < r < π`. A cover of `ℝP^d` by `N` open balls of radius `(π - r)/2` gives an odd map to the
boundary of the `N`-dimensional cross-polytope. Theorem 3 of arXiv:2106.14677, for Vietoris–Rips
complexes. -/
@[topbounds "rips-sphere.z2.sandwich"]
theorem ind_le (d : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr : r < Real.pi) :
    letI := Z2.ofInvolution (action (whole d) hr hr₀.le) (FlagComplex.action_involutive _)
    Z2.ind (FlagComplex.complex (graph (whole d) hr) (refl (whole d) hr hr₀.le)).Realization ≤
      ((covering d ((Real.pi - r) / 2) - 1 : ℕ)) := by
  let _ := Z2.ofInvolution (action (whole d) hr hr₀.le) (FlagComplex.action_involutive _)
  have hpos : 0 < covering d ((Real.pi - r) / 2) := covering_pos (by linarith)
  have h := index_le_covering d hr₀ hr
  have hc : (covering d ((Real.pi - r) / 2) : ℝ) - 1 =
      ((covering d ((Real.pi - r) / 2) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hc] at h
  exact Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr
    (index_le_iff_indexLE.mp h))

/-- **The packing lower bound for the coindex**, for the antipodal involution of `VR(S^d; r)`
(`TopComb.CoindexGE`, an odd map from `S^{P_d(π-r)-1}`). -/
@[topbounds "rips-sphere.z2.sandwich"]
theorem coindexGE (d : ℕ) {r : ℝ} (hr : r < Real.pi) (h : 0 ≤ r) :
    CoindexGE (action (whole d) hr h) (packing d (Real.pi - r) - 1) :=
  packing_coindex d hr h

/-- **The sandwich** `P_d(π - r) - 1 ≤ index VR(S^d; r) ≤ C_d((π - r)/2) - 1`, for the real-valued
index of the antipodal involution, `0 < r < π`. -/
@[topbounds "rips-sphere.z2.sandwich"]
theorem index_sandwich (d : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr : r < Real.pi) :
    ↑((packing d (Real.pi - r) : ℝ) - 1) ≤ index (action (whole d) hr hr₀.le) ∧
      index (action (whole d) hr hr₀.le) ≤ ↑((covering d ((Real.pi - r) / 2) : ℝ) - 1) :=
  packing_covering_sandwich d hr₀ hr

/-! ### Odd functions positive on small sets -/

/-- **An index bound from odd test functions.** Let `0 ≤ r < π` and let `W` be an
`(n + 1)`-dimensional space of continuous odd functions `S^d → ℝ` such that every set of diameter
at most `r` has a function of `W` positive on it. Then there is an odd map from `VR(S^d; r)` to
`S^n`. Theorem 4 of arXiv:2106.14677, for Vietoris–Rips complexes. -/
@[topbounds "rips-sphere.z2.odd-upper"]
theorem indexLE {d n : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (hr : r < Real.pi)
    (W : Submodule ℝ C(S d, ℝ)) [Module.Finite ℝ W] (hdim : Module.finrank ℝ W = n + 1)
    (hodd : ∀ f ∈ W, ∀ y, f (-y) = -f y)
    (hpos : ∀ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ r) → ∃ f ∈ W, ∀ a ∈ A, 0 < f a) :
    IndexLE (action (whole d) hr h₀) n :=
  OddMaps.rips_indexLE_of_positive h₀ hr W hdim hodd hpos

/-- **An index bound from odd test functions**, for the numerical index: under the hypotheses of
`indexLE`, `ind VR(S^d; r) ≤ n`. -/
@[topbounds "rips-sphere.z2.odd-upper"]
theorem ind_le_of_positive {d n : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (hr : r < Real.pi)
    (W : Submodule ℝ C(S d, ℝ)) [Module.Finite ℝ W] (hdim : Module.finrank ℝ W = n + 1)
    (hodd : ∀ f ∈ W, ∀ y, f (-y) = -f y)
    (hpos : ∀ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ r) → ∃ f ∈ W, ∀ a ∈ A, 0 < f a) :
    letI := Z2.ofInvolution (action (whole d) hr h₀) (FlagComplex.action_involutive _)
    Z2.ind (FlagComplex.complex (graph (whole d) hr) (refl (whole d) hr h₀)).Realization ≤ n :=
  letI := Z2.ofInvolution (action (whole d) hr h₀) (FlagComplex.action_involutive _)
  Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr
    (indexLE h₀ hr W hdim hodd hpos))

/-! ### The regular simplex threshold -/

/-- **Coindex `n + 2` above the regular simplex angle**: for `arccos(-1/(n+1)) < r < π` there is an
odd map `S^{n+2} → VR(S^n; r)`. Theorem 5.2 of arXiv:2301.00246 (`c_{n,n+2} = θ_n`). -/
@[topbounds "rips-sphere.z2.simplex"]
theorem coindexGE_simplex (n : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < Real.pi)
    (hθ : simplexAngle n < r) : CoindexGE (action (whole n) hr h0) (n + 2) :=
  coindex_of_cnk_lt ((cnk_succ_succ_eq_simplexAngle n).trans_lt hθ) hr

/-- **No odd map from `S^{n+1}` below the regular simplex angle**: for `n ≥ 1` and
`r < arccos(-1/(n+1))` there is no odd map `S^{n+1} → VR(S^n; r)`, so `coind VR(S^n; r) ≤ n`.
Theorem 5.2 of arXiv:2301.00246 (`c_{n,n+1} = θ_n`). -/
@[topbounds "rips-sphere.z2.simplex"]
theorem not_coindexGE_simplex {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (h0 : 0 ≤ r) (hr : r < Real.pi)
    (hθ : r < simplexAngle n) : ¬ CoindexGE (action (whole n) hr h0) (n + 1) := fun hc => by
  have h := cnk_le_of_coindex h0 hr hc
  rw [(cnk_simplex hn).2] at h
  linarith

/-- **The critical scales at the regular simplex angle**: `c_{n,n+1} = c_{n,n+2} =
arccos(-1/(n+1))` for `n ≥ 1`, Theorem 5.2 of arXiv:2301.00246. -/
@[topbounds "rips-sphere.z2.simplex"]
theorem cnk_eq_simplexAngle {n : ℕ} (hn : 1 ≤ n) :
    cnk n (n + 2) = simplexAngle n ∧ cnk n (n + 1) = simplexAngle n :=
  cnk_simplex hn

/-- **The coindex below the regular simplex angle**: `coind VR(S^n; r) = n` for `n ≥ 1` and
`0 < r < θ_n`. Every `r > 0` admits an odd map `S^n → VR(S^n; r)` (`c_{n,n} = 0`), and below `θ_n`
there is none from `S^{n+1}` (Theorem 5.2 of arXiv:2301.00246). -/
@[topbounds "rips-sphere.z2.simplex"]
theorem coind_eq_simplex {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (h0 : 0 < r) (hr : r < Real.pi)
    (hθ : r < simplexAngle n) :
    letI := Z2.ofInvolution (action (whole n) hr h0.le) (FlagComplex.action_involutive _)
    Z2.coind (FlagComplex.complex (graph (whole n) hr) (refl (whole n) hr h0.le)).Realization =
      (n : ℕ) := by
  let _ := Z2.ofInvolution (action (whole n) hr h0.le) (FlagComplex.action_involutive _)
  have : ContinuousConstSMul ℤˣ
      (FlagComplex.complex (graph (whole n) hr) (refl (whole n) hr h0.le)).Realization :=
    Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive _)
      (FlagComplex.continuous_action _)
  have hlow : CoindexGE (action (whole n) hr h0.le) n :=
    coindex_of_cnk_lt (by rw [cnk_eq_zero_of_le le_rfl]; exact h0) hr
  refine le_antisymm (Z2.le_of_forall_natCast_le fun m hm => ?_) (Z2.le_coind_iff.mpr
    ((Z2.coindexGE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr hlow))
  by_contra hlt
  have hm' : n + 1 ≤ m := by
    have : n < m := by exact_mod_cast not_le.mp hlt
    omega
  exact not_coindexGE_simplex hn h0.le hr hθ ((Z2.coindexGE_ofInvolution_iff
    (FlagComplex.action_involutive _)).mp ((Z2.le_coind_iff.mp hm).mono hm'))

/-! ### Connectivity near the diameter -/

/-- **Connectivity from small coverings of the sphere**: for `n ≥ 1` and `0 < δ ≤ π`, if no `m`
closed balls of radius `δ` cover `S^n`, then `VR(S^n; π - δ)` is `(⌊m/2⌋ - 1)`-connected. The lower
bound of Theorem 1.1 of arXiv:2407.15818, for the closed complex: every `m` vertices of a suitable
finite full subcomplex have a common neighbour, and Meshulam's theorem applies. -/
@[topbounds "rips-sphere.conn"]
theorem isConnBelow {n m : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (h : ∀ f : Fin m → S n, ∃ z, ∀ i, δ < θ z (f i)) :
    TopologicalSpace.IsConnBelow (m / 2)
      (FlagComplex.complex (graph (whole n) (r := Real.pi - δ) (by linarith))
        (refl (whole n) (by linarith) (by linarith))).Realization :=
  isConnBelow_vr_sphere hn hδ0 hδ h

/-- **Theorem 1.1 of arXiv:2407.15818, lower bound**, for the closed complex: for `n ≥ 1` and
`0 < δ ≤ π`, if no `2k + 2` closed balls of radius `δ` cover `S^n` (that is,
`δ < cov_{S^n}(2k + 2)`), then `VR(S^n; π - δ)` is `k`-connected. -/
@[topbounds "rips-sphere.conn"]
theorem connGE {n k : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (h : ∀ f : Fin (2 * k + 2) → S n, ∃ z, ∀ i, δ < θ z (f i)) :
    ConnGE (FlagComplex.complex (graph (whole n) (r := Real.pi - δ) (by linarith))
      (refl (whole n) (by linarith) (by linarith))).Realization k := by
  have hc := isConnBelow hn hδ0 hδ h
  rw [show (2 * k + 2) / 2 = k + 1 by omega] at hc
  exact (connGE_sub_one_iff.mpr hc).mono (by push_cast; omega)

/-- **Theorem 1.1 of arXiv:2407.15818, lower bound**, for the numerical connectivity:
`conn VR(S^n; π - δ) ≥ k` when no `2k + 2` closed balls of radius `δ` cover `S^n`. -/
@[topbounds "rips-sphere.conn"]
theorem le_conn {n k : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (h : ∀ f : Fin (2 * k + 2) → S n, ∃ z, ∀ i, δ < θ z (f i)) :
    ((k : ℤ) : WithTop ℤ) ≤ conn (FlagComplex.complex (graph (whole n) (r := Real.pi - δ)
      (by linarith)) (refl (whole n) (by linarith) (by linarith))).Realization :=
  le_conn_iff.mpr (connGE hn hδ0 hδ h)

/-- **Theorem 1.1 of arXiv:2407.15818, upper bound**, for the closed complex and open balls: for
`0 < δ < π`, `VR(S^n; π - δ)` is not `(C_n(δ/2) - 1)`-connected, where `C_n(ε)` is the least number
of open balls of radius `ε` covering `ℝP^n`. Connectivity `c - 1` gives coindex `c`, which the
covering bound `ind ≤ C_n(δ/2) - 1` does not allow. -/
@[topbounds "rips-sphere.conn"]
theorem not_connGE (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi) :
    ¬ ConnGE (FlagComplex.complex (graph (whole n) (r := Real.pi - δ) (by linarith))
      (refl (whole n) (by linarith) (by linarith))).Realization
      ((covering n (δ / 2) : ℤ) - 1) := by
  intro hc
  have hr : Real.pi - δ < Real.pi := by linarith
  have hr0 : 0 < Real.pi - δ := by linarith
  let _ := Z2.ofInvolution (action (whole n) hr hr0.le) (FlagComplex.action_involutive _)
  have : ContinuousConstSMul ℤˣ
      (FlagComplex.complex (graph (whole n) hr) (refl (whole n) hr hr0.le)).Realization :=
    Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive _)
      (FlagComplex.continuous_action _)
  have h1 := (ConnGE.coindexGE (d := covering n (δ / 2)) hc).le_coind
  have h2 := ind_le n hr0 hr
  rw [show (Real.pi - (Real.pi - δ)) / 2 = δ / 2 by ring] at h2
  have h3 := (h1.trans Z2.coind_le_ind).trans h2
  have hpos : 0 < covering n (δ / 2) := covering_pos (by linarith)
  have h4 : covering n (δ / 2) ≤ covering n (δ / 2) - 1 := by exact_mod_cast h3
  omega

/-- **Theorem 1.1 of arXiv:2407.15818, upper bound**, for the numerical connectivity:
`conn VR(S^n; π - δ) ≤ C_n(δ/2) - 2` for `0 < δ < π`. -/
@[topbounds "rips-sphere.conn"]
theorem conn_lt (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi) :
    conn (FlagComplex.complex (graph (whole n) (r := Real.pi - δ) (by linarith))
      (refl (whole n) (by linarith) (by linarith))).Realization <
      (((covering n (δ / 2) : ℤ) - 1 : ℤ) : WithTop ℤ) :=
  conn_lt_iff.mpr (not_connGE n hδ0 hδ)

/-- **Corollary 1.3 of arXiv:2407.15818**, for the closed complex: for `n ≥ 1` and `0 < δ < π`
there is `0 < δ' < δ` with `conn VR(S^n; π - δ) < conn VR(S^n; π - δ')`. The connectivity is
finite (`conn_lt`) and unbounded as the scale tends to `π` (`le_conn`, since every number of
closed balls of a small enough radius fails to cover `S^n`); so the homotopy type of
`VR(S^n; r)` changes infinitely often as `r → π`. -/
@[topbounds "rips-sphere.conn"]
theorem exists_conn_lt_conn {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi) :
    ∃ δ' : ℝ, ∃ (h0 : 0 < δ') (h : δ' < δ),
      conn (FlagComplex.complex (graph (whole n) (r := Real.pi - δ) (by linarith))
        (refl (whole n) (by linarith) (by linarith))).Realization <
      conn (FlagComplex.complex (graph (whole n) (r := Real.pi - δ') (by linarith))
        (refl (whole n) (by linarith) (by linarith))).Realization := by
  set c := covering n (δ / 2)
  obtain ⟨δ₁, hδ₁, hcov⟩ := exists_pos_not_cover hn (2 * c + 2)
  refine ⟨min δ₁ (δ / 2), lt_min hδ₁ (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  have hup := conn_lt n hδ0 hδ
  have hlow := le_conn (k := c) (δ := min δ₁ (δ / 2)) hn (lt_min hδ₁ (by linarith))
    (by linarith [min_le_right δ₁ (δ / 2)]) fun f => by
      obtain ⟨z, hz⟩ := hcov f
      exact ⟨z, fun i => (min_le_left _ _).trans_lt (hz i)⟩
  refine hup.trans_le (le_trans ?_ hlow)
  exact WithTop.coe_le_coe.mpr (by omega)

end TopBounds.RipsSphere
