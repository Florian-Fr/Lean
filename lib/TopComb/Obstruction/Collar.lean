module

public import TopComb.Obstruction.FacetSign
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-!
# The radial collar of a top cell

Let `μ` be a top cell with chart `chart μ hE : ℝⁿ → (ℝ^{N+1})^{m+1}` and gauge `ρ = rho μ hE`
(`Facet.lean`): `ρ < 1` is the open cell, `ρ ≤ 1` the closed cell, and `ρ` is positively
homogeneous about the barycenter `cpt μ hE`. For a homotopy `H : ℝ → (ℝ^{N+1})^{m+1} → ℝⁿ`, the
**collar map** on `D = {ρ < 2}` is

`A z = H (max 0 (ρ z - 1)) (chart μ (retr z))`, `retr z = cpt + (max 1 (ρ z))⁻¹ • (z - cpt)`.

It is `H 0 ∘ chart μ` on the cell, and runs through the homotopy along the rays of the collar
`1 ≤ ρ < 2`. On `∂D = {ρ = 2}` it is `H 1`, which has no zeros on the closed cell. So its degree is
`0` (`brouwerDegree_collar_eq_zero`): move the time to `1` along the homotopy `collarH`.
-/

noncomputable section

open Finset Topology TauCeti

namespace TopComb

namespace Obstruction

variable {N m n : ℕ}

/-- The zeros of `G` in `Ω` are regular: `G` is differentiable there with invertible derivative. -/
def IsRegZ (G : (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ s ∈ Ω, G s = 0 → DifferentiableAt ℝ G s ∧ (fderiv ℝ G s).det ≠ 0

section Retr

variable (μ : Fin (m + 1) → Finset (Fin (N + 1))) (hE : #(edgeSet μ) = n)

/-- The radial retraction onto the closed cell `ρ ≤ 1`. -/
def retr (z : Fin n → ℝ) : Fin n → ℝ :=
  cpt μ hE + (max 1 (rho μ hE z))⁻¹ • (z - cpt μ hE)

/-- The collar map. -/
def collar (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  H (max 0 (rho μ hE z - 1)) (chart μ hE (retr μ hE z))

/-- The homotopy from the collar map (`l = 0`) to `H 1` (`l = 1`). -/
def collarH (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) :
    Fin n → ℝ :=
  H (p.1 + (1 - p.1) * max 0 (rho μ hE p.2 - 1)) (chart μ hE (retr μ hE p.2))

/-- The domain `ρ < 2` of the collar map. -/
def colDom : Set (Fin n → ℝ) := {z | rho μ hE z < 2}

variable {μ}

theorem rho_retr (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) :
    rho μ hE (retr μ hE z) = (max 1 (rho μ hE z))⁻¹ * rho μ hE z :=
  rho_homog hE hmin z (inv_nonneg.2 (zero_le_one.trans (le_max_left _ _)))

theorem rho_retr_le (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) :
    rho μ hE (retr μ hE z) ≤ 1 := by
  rw [rho_retr hE hmin]
  rcases le_total (rho μ hE z) 1 with h | h
  · rw [max_eq_left h, inv_one, one_mul]
    exact h
  · rw [max_eq_right h, inv_mul_cancel₀ (by linarith)]

theorem rho_retr_of_one_le (hmin : ∀ i, minV (μ i) ∈ μ i) {z : Fin n → ℝ}
    (hz : 1 ≤ rho μ hE z) : rho μ hE (retr μ hE z) = 1 := by
  rw [rho_retr hE hmin, max_eq_right hz, inv_mul_cancel₀ (by linarith)]

theorem retr_of_rho_le {z : Fin n → ℝ} (hz : rho μ hE z ≤ 1) : retr μ hE z = z := by
  rw [retr, max_eq_left hz, inv_one, one_smul, add_sub_cancel]

theorem continuous_retr : Continuous (retr μ hE) := by
  have hρ := continuous_rho (μ := μ) hE
  have h1 : Continuous fun z => (max 1 (rho μ hE z))⁻¹ :=
    (continuous_const.max hρ).inv₀ fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  exact continuous_const.add (h1.smul (continuous_id.sub continuous_const))

theorem chart_retr_mem_face (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) (i : Fin (m + 1)) :
    chart μ hE (retr μ hE z) i ∈ face (μ i) :=
  chart_mem_face_of_rho_le hE hmin (rho_retr_le hE hmin z) i

theorem isOpen_colDom : IsOpen (colDom μ hE) :=
  isOpen_lt (continuous_rho hE) continuous_const

theorem isBounded_colDom (hmin : ∀ i, minV (μ i) ∈ μ i) : Bornology.IsBounded (colDom μ hE) := by
  obtain ⟨r, hr⟩ := (isBounded_cellDom μ hE).subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * r + ‖cpt μ hE‖, fun z hz => ?_⟩
  set z' := cpt μ hE + (1 / 2 : ℝ) • (z - cpt μ hE)
  have hz' : z' ∈ cellDom μ hE := by
    rw [mem_cellDom_iff_rho_lt hE hmin, rho_homog hE hmin z (by norm_num)]
    have : rho μ hE z < 2 := hz
    linarith
  have hz'r : ‖z'‖ ≤ r := by simpa using hr hz'
  have hz2 : z = (2 : ℝ) • z' - cpt μ hE := by
    simp only [z']
    module
  rw [Metric.mem_closedBall, dist_zero_right, hz2]
  calc ‖(2 : ℝ) • z' - cpt μ hE‖ ≤ ‖(2 : ℝ) • z'‖ + ‖cpt μ hE‖ := norm_sub_le _ _
    _ = 2 * ‖z'‖ + ‖cpt μ hE‖ := by rw [norm_smul]; norm_num
    _ ≤ 2 * r + ‖cpt μ hE‖ := by linarith

theorem frontier_colDom_subset : frontier (colDom μ hE) ⊆ {z | rho μ hE z = 2} :=
  frontier_lt_subset_eq (continuous_rho hE) continuous_const

variable {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ}

theorem continuous_collarH (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) =>
    H p.1 p.2) : Continuous (collarH μ hE H) := by
  have hρ := continuous_rho (μ := μ) hE
  have ht : Continuous fun p : ℝ × (Fin n → ℝ) => p.1 + (1 - p.1) * max 0 (rho μ hE p.2 - 1) :=
    continuous_fst.add ((continuous_const.sub continuous_fst).mul
      (continuous_const.max ((hρ.comp continuous_snd).sub continuous_const)))
  exact hcont.comp (ht.prodMk ((continuous_chart' μ hE).comp
    ((continuous_retr hE).comp continuous_snd)))

theorem collarH_zero : (fun z => collarH μ hE H (0, z)) = collar μ hE H := by
  funext z
  simp [collarH, collar]

theorem continuous_collar (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) =>
    H p.1 p.2) : Continuous (collar μ hE H) := by
  rw [← collarH_zero hE]
  exact (continuous_collarH hE hcont).comp (continuous_const.prodMk continuous_id)

/-- **The collar map has degree `0`.** -/
theorem brouwerDegree_collar_eq_zero (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2)
    (hone : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) → H 1 y ≠ 0) :
    brouwerDegree (collar μ hE H) (colDom μ hE) 0 = 0 := by
  have hh := brouwerDegree_eq_of_homotopyOn (p := 0) (isOpen_colDom hE) (isBounded_colDom hE hmin)
    (continuous_collarH hE hcont).continuousOn ?_
  · rw [collarH_zero hE] at hh
    rw [hh]
    refine brouwerDegree_eq_zero_of_forall_ne fun z _ => ?_
    simp only [collarH, sub_self, zero_mul, add_zero]
    exact hone _ (chart_retr_mem_face hE hmin z)
  · intro t _ z hz
    have h2 : rho μ hE z = 2 := frontier_colDom_subset hE hz
    simp only [collarH, h2]
    norm_num
    exact hone _ (chart_retr_mem_face hE hmin z)

end Retr

/-! ### The collar piece over a facet -/

section Piece

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n) {k : Fin (m + 1)}
  {v : Fin (N + 1)} (hk : #(edgeSet (delFacet μ k v)) + 1 = n)

/-- The point of the facet `τ = delFacet μ k v` with time chart coordinates `s`, in the chart
of `μ`. -/
def jE (s : Fin n → ℝ) : Fin n → ℝ := unchart μ hE (tchart (delFacet μ k v) hk s)

/-- The parametrization of the collar piece over `τ`: the point at gauge `1 + t` on the ray
through the facet point. -/
def psi (s : Fin n → ℝ) : Fin n → ℝ := cpt μ hE + (1 + s (tz hk)) • (jE hE hk s - cpt μ hE)

/-- The inverse of `psi`. -/
def psiInv (z : Fin n → ℝ) : Fin n → ℝ :=
  tmk hk (rho μ hE z - 1) (unchart (delFacet μ k v) rfl (chart μ hE (retr μ hE z)))

variable (k v) in
/-- The collar piece over `τ = delFacet μ k v`: the rays that leave the cell through the
relative interior of `τ`, at gauge in `(1, 2)`. -/
def piece : Set (Fin n → ℝ) :=
  {z | 1 < rho μ hE z ∧ rho μ hE z < 2 ∧
    ∀ i, ∀ w ∈ delFacet μ k v i, 0 < chart μ hE (retr μ hE z) i w}

variable (hv : v ∈ μ k) (h2 : 2 ≤ #(μ k)) (hmin : ∀ i, minV (μ i) ∈ μ i)

include hv h2 hmin

theorem chart_jE (s : Fin n → ℝ) : chart μ hE (jE hE hk s) = tchart (delFacet μ k v) hk s := by
  subst hk
  exact chart_unchart_delFacet hE rfl hv h2 hmin _

theorem tchart_pos {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) (i : Fin (m + 1))
    {w : Fin (N + 1)} (hw : w ∈ delFacet μ k v i) : 0 < tchart (delFacet μ k v) hk s i w :=
  (mem_cellDom_iff _ rfl (minV_delFacet_mem hv h2 hmin) _).1 hs.2.2 i w hw

theorem rho_jE {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) : rho μ hE (jE hE hk s) = 1 := by
  have hnn : ∀ i, ∀ w, 0 ≤ tchart (delFacet μ k v) hk s i w := by
    intro i w
    by_cases hw : w ∈ delFacet μ k v i
    · exact (tchart_pos hk hv h2 hmin hs i hw).le
    · exact (chart_apply_of_notMem _ rfl _ (minV_delFacet_mem hv h2 hmin i) hw).ge
  have h0 : tchart (delFacet μ k v) hk s k v = 0 :=
    chart_delFacet_self (hτ := rfl) hv h2 hmin _
  refine le_antisymm ?_ ?_
  · rw [rho, chart_jE hE hk hv h2 hmin, gauge_le_one_iff]
    exact fun i w _ => hnn i w
  · rw [rho, chart_jE hE hk hv h2 hmin]
    have := gterm_le_gauge μ (tchart (delFacet μ k v) hk s) (k, v)
    simpa [gterm, hv, h0] using this

theorem rho_psi {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) :
    rho μ hE (psi hE hk s) = 1 + s (tz hk) := by
  rw [psi, rho_homog hE hmin _ (by linarith [hs.1]), rho_jE hE hk hv h2 hmin hs, mul_one]

theorem retr_psi {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) :
    retr μ hE (psi hE hk s) = jE hE hk s := by
  have ht : 0 < s (tz hk) := hs.1
  rw [retr, rho_psi hE hk hv h2 hmin hs, max_eq_right (by linarith), psi, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]

theorem psi_mem_piece {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) :
    psi hE hk s ∈ piece hE k v := by
  refine ⟨?_, ?_, fun i w hw => ?_⟩
  · rw [rho_psi hE hk hv h2 hmin hs]
    linarith [hs.1]
  · rw [rho_psi hE hk hv h2 hmin hs]
    linarith [hs.2.1]
  · rw [retr_psi hE hk hv h2 hmin hs, chart_jE hE hk hv h2 hmin]
    exact tchart_pos hk hv h2 hmin hs i hw

theorem psiInv_psi {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) :
    psiInv hE hk (psi hE hk s) = s := by
  rw [psiInv, rho_psi hE hk hv h2 hmin hs, retr_psi hE hk hv h2 hmin hs,
    chart_jE hE hk hv h2 hmin, tchart, unchart_chart, add_sub_cancel_left, tmk_eta]

/-- At a point of the collar piece, the retracted point lies on the closed facet `τ`. -/
theorem chart_retr_mem_face_delFacet {z : Fin n → ℝ} (hz : z ∈ piece hE k v) (i : Fin (m + 1)) :
    chart μ hE (retr μ hE z) i ∈ face (delFacet μ k v i) ∧ chart μ hE (retr μ hE z) k v = 0 := by
  set x := chart μ hE (retr μ hE z)
  have hx : ∀ i, x i ∈ face (μ i) := chart_retr_mem_face hE hmin z
  have hρ : gauge μ x = 1 := rho_retr_of_one_le hE hmin hz.1.le
  obtain ⟨⟨k', w'⟩, -, hmax⟩ := exists_mem_eq_sup' univ_nonempty (gterm μ x)
  have hg : gterm μ x (k', w') = 1 := by
    rw [← hmax]
    exact hρ
  have hw'μ : w' ∈ μ k' := by
    by_contra h
    simp [gterm, h] at hg
  have hx0 : x k' w' = 0 := by
    have hpos : (0 : ℝ) < #(μ k') := by exact_mod_cast card_pos.2 ⟨w', hw'μ⟩
    simp only [gterm, hw'μ, ite_true] at hg
    have : (#(μ k') : ℝ) * x k' w' = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  have hkv : k' = k ∧ w' = v := by
    by_contra hne
    have hmem : w' ∈ delFacet μ k v k' := by
      rw [delFacet_apply]
      split_ifs with hk'
      · subst hk'
        exact mem_erase.2 ⟨fun h => hne ⟨rfl, h⟩, hw'μ⟩
      · exact hw'μ
    exact (hz.2.2 k' w' hmem).ne' hx0
  obtain ⟨rfl, rfl⟩ := hkv
  refine ⟨⟨(hx i).1, fun w hw => ?_⟩, hx0⟩
  have hwμ := (hx i).2 hw
  rw [delFacet_apply]
  split_ifs with hik
  · subst hik
    refine mem_erase.2 ⟨fun h => ?_, hwμ⟩
    subst h
    exact (mem_supp.1 hw) hx0
  · exact hwμ

theorem chart_unchart_retr {z : Fin n → ℝ} (hz : z ∈ piece hE k v) :
    chart (delFacet μ k v) rfl (unchart (delFacet μ k v) rfl (chart μ hE (retr μ hE z))) =
      chart μ hE (retr μ hE z) :=
  chart_unchart _ rfl (minV_delFacet_mem hv h2 hmin)
    fun i => (chart_retr_mem_face_delFacet hE hv h2 hmin hz i).1

theorem psiInv_mem_tDom {z : Fin n → ℝ} (hz : z ∈ piece hE k v) :
    psiInv hE hk z ∈ tDom (delFacet μ k v) hk := by
  refine ⟨?_, ?_, ?_⟩
  · rw [psiInv, tmk_tz]
    linarith [hz.1]
  · rw [psiInv, tmk_tz]
    linarith [hz.2.1]
  · rw [psiInv, ecoord_tmk, mem_cellDom_iff _ rfl (minV_delFacet_mem hv h2 hmin),
      chart_unchart_retr hE hv h2 hmin hz]
    exact hz.2.2

theorem jE_psiInv {z : Fin n → ℝ} (hz : z ∈ piece hE k v) :
    jE hE hk (psiInv hE hk z) = retr μ hE z := by
  rw [jE, tchart, psiInv, ecoord_tmk, chart_unchart_retr hE hv h2 hmin hz, unchart_chart]

theorem psi_psiInv {z : Fin n → ℝ} (hz : z ∈ piece hE k v) : psi hE hk (psiInv hE hk z) = z := by
  have hρ : 0 < rho μ hE z := by linarith [hz.1]
  rw [psi, jE_psiInv hE hk hv h2 hmin hz]
  rw [psiInv, tmk_tz, retr, max_eq_right hz.1.le, add_sub_cancel_left, smul_smul,
    add_sub_cancel, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

theorem collar_eq_Gt (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ) {z : Fin n → ℝ}
    (hz : z ∈ piece hE k v) : collar μ hE H z = Gt H (delFacet μ k v) hk (psiInv hE hk z) := by
  rw [collar, Gt, tchart, psiInv, tmk_tz, ecoord_tmk, chart_unchart_retr hE hv h2 hmin hz,
    max_eq_right (by linarith [hz.1])]

omit hv h2 hmin in
theorem isOpen_piece : IsOpen (piece hE k v) := by
  have hρ := continuous_rho (μ := μ) hE
  have hc : ∀ i w, Continuous fun z => chart μ hE (retr μ hE z) i w := fun i w =>
    (continuous_apply w).comp ((continuous_chart μ hE i).comp (continuous_retr hE))
  have : piece hE k v = {z | 1 < rho μ hE z} ∩ ({z | rho μ hE z < 2} ∩
      ⋂ i, ⋂ w ∈ delFacet μ k v i, {z | 0 < chart μ hE (retr μ hE z) i w}) := by
    ext z
    simp [piece]
  rw [this]
  exact (isOpen_lt continuous_const hρ).inter ((isOpen_lt hρ continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_biInter_finset fun w _ =>
      isOpen_lt continuous_const (hc i w)))

omit hv h2 hmin in
theorem continuous_psiInv : Continuous (psiInv hE hk) := by
  have hρ := continuous_rho (μ := μ) hE
  exact (continuous_tmk hk).comp ((hρ.sub continuous_const).prodMk
    ((continuous_unchart _ rfl).comp ((continuous_chart' μ hE).comp (continuous_retr hE))))

end Piece

/-! ### The derivative of the collar parametrization -/

/-- `unchart` as a linear map. -/
def unchartL (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    (Fin (m + 1) → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := unchart σ hE
  map_add' := unchart_add σ hE
  map_smul' := unchart_smul σ hE

/-- `ecoord` as a linear map. -/
def ecoordL {k : ℕ} (hk : k + 1 = n) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := ecoord hk
  map_add' := ecoord_add hk
  map_smul' := ecoord_smul hk

section Deriv

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n) {k : Fin (m + 1)}
  {v : Fin (N + 1)} (hk : #(edgeSet (delFacet μ k v)) + 1 = n)

/-- The linear part of `jE`. -/
def jL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (unchartL μ hE).comp ((LinearMap.pi fun i => dispL (delFacet μ k v) rfl i).comp (ecoordL hk))

theorem jE_eq (s : Fin n → ℝ) : jE hE hk s = jE hE hk 0 + jL hE hk s := by
  have h : ∀ u : Fin #(edgeSet (delFacet μ k v)) → ℝ, chart (delFacet μ k v) rfl u =
      chart (delFacet μ k v) rfl 0 + fun i => disp (delFacet μ k v) rfl u i := by
    intro u
    funext i
    have := chart_add (delFacet μ k v) rfl 0 u i
    rw [zero_add] at this
    rw [this, Pi.add_apply]
  rw [jE, tchart, h, unchart_add]
  rfl

/-- The derivative of `psi`. -/
def dpsi (s : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (1 + s (tz hk)) • LinearMap.toContinuousLinearMap (jL hE hk) +
    (ContinuousLinearMap.proj (tz hk)).smulRight (jE hE hk s - cpt μ hE)

theorem hasFDerivAt_psi (s : Fin n → ℝ) : HasFDerivAt (psi hE hk) (dpsi hE hk s) s := by
  have hj : HasFDerivAt (jE hE hk) (LinearMap.toContinuousLinearMap (jL hE hk)) s := by
    have : jE hE hk = fun s => jE hE hk 0 + LinearMap.toContinuousLinearMap (jL hE hk) s :=
      funext fun s => jE_eq hE hk s
    rw [this]
    exact (LinearMap.toContinuousLinearMap (jL hE hk)).hasFDerivAt.const_add _
  have hc : HasFDerivAt (fun s : Fin n → ℝ => 1 + s (tz hk)) (ContinuousLinearMap.proj (tz hk)) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (tz hk)).hasFDerivAt.const_add 1
  exact (hc.smul (hj.sub_const (cpt μ hE))).const_add (cpt μ hE)

variable (hv : v ∈ μ k) (h2 : 2 ≤ #(μ k)) (hmin : ∀ i, minV (μ i) ∈ μ i)

include hv h2 hmin in
/-- **The collar parametrization has orientation `incid μ k v`.** -/
theorem sign_det_dpsi {s : Fin n → ℝ} (hs : s ∈ tDom (delFacet μ k v) hk) :
    ((SignType.sign (dpsi hE hk s).det : SignType) : ℤ) = incid μ k v := by
  subst hk
  have htz : tz (rfl : #(edgeSet (delFacet μ k v)) + 1 = _) = 0 := rfl
  have he0 : ecoord (rfl : #(edgeSet (delFacet μ k v)) + 1 = _) (Pi.single 0 (1 : ℝ)) = 0 := by
    funext q
    simp [ecoord, Fin.succ_ne_zero]
  have hes : ∀ j, ecoord (rfl : #(edgeSet (delFacet μ k v)) + 1 = _)
      (Pi.single j.succ (1 : ℝ)) = Pi.single j 1 := by
    intro j
    funext q
    simp [ecoord, Pi.single_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  refine sign_det_facet hE rfl hv h2 hmin (ecoord rfl s) (a := 1 + s 0) (by have h : 0 < s 0 := hs.1; linarith) _
    (fun p => ?_) (fun p j => ?_)
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, dpsi, htz,
      add_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, one_smul, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    rw [jL, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [ecoordL, LinearMap.coe_mk, AddHom.coe_mk, he0, map_zero, Pi.zero_apply, mul_zero,
      zero_add]
    rfl
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, dpsi, htz,
      add_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, zero_mul, add_zero, jL,
      LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [ecoordL, LinearMap.coe_mk, AddHom.coe_mk, hes, unchartL]
    congr 1
    change unchart μ hE (fun i => disp (delFacet μ k v) rfl (Pi.single j 1) i) p = _
    have : (fun i => disp (delFacet μ k v) rfl (Pi.single j 1) i) =
        chart (delFacet μ k v) rfl (Pi.single j 1) - chart (delFacet μ k v) rfl 0 := by
      funext i
      rw [disp_eq_chart_sub, Pi.sub_apply]
    rw [this, unchart_sub, Pi.sub_apply]

theorem sign_inv_eq (x : ℝ) : SignType.sign x⁻¹ = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · simp
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

include hv h2 hmin in
/-- **The chain rule at a zero in a collar piece.** -/
theorem collar_chain (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ) {z : Fin n → ℝ}
    (hz : z ∈ piece hE k v) (hd : DifferentiableAt ℝ (Gt H (delFacet μ k v) hk) (psiInv hE hk z))
    (hdet : (fderiv ℝ (Gt H (delFacet μ k v) hk) (psiInv hE hk z)).det ≠ 0) :
    DifferentiableAt ℝ (collar μ hE H) z ∧
      ((SignType.sign (fderiv ℝ (collar μ hE H) z).det : SignType) : ℤ) = incid μ k v *
        ((SignType.sign (fderiv ℝ (Gt H (delFacet μ k v) hk) (psiInv hE hk z)).det :
          SignType) : ℤ) ∧
      (fderiv ℝ (collar μ hE H) z).det ≠ 0 := by
  set s := psiInv hE hk z with hsdef
  have hs := psiInv_mem_tDom hE hk hv h2 hmin hz
  have hsgn := sign_det_dpsi hE hk hv h2 hmin hs
  have hD : (dpsi hE hk s).det ≠ 0 := by
    intro h
    rw [h, sign_zero, incid] at hsgn
    have := congrArg (fun x : ℤ => x ^ 2) hsgn
    simp [← pow_mul] at this
  set D := (dpsi hE hk s).toContinuousLinearEquivOfDetNeZero hD
  have hψ : HasFDerivAt (psi hE hk) (D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (psiInv hE hk z) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hasFDerivAt_psi hE hk s
  have hev : ∀ᶠ y in 𝓝 z, psi hE hk (psiInv hE hk y) = y :=
    Filter.eventually_of_mem ((isOpen_piece hE).mem_nhds hz) fun y hy =>
      psi_psiInv hE hk hv h2 hmin hy
  have hinv := HasFDerivAt.of_local_left_inverse (continuous_psiInv hE hk).continuousAt hψ hev
  have hcomp := hd.hasFDerivAt.comp z hinv
  have hevc : collar μ hE H =ᶠ[𝓝 z] (Gt H (delFacet μ k v) hk) ∘ psiInv hE hk :=
    Filter.eventually_of_mem ((isOpen_piece hE).mem_nhds hz) fun y hy =>
      collar_eq_Gt hE hk hv h2 hmin H hy
  have hcol := hcomp.congr_of_eventuallyEq hevc
  have hdet' : (fderiv ℝ (collar μ hE H) z).det =
      (fderiv ℝ (Gt H (delFacet μ k v) hk) s).det * (dpsi hE hk s).det⁻¹ := by
    rw [hcol.fderiv]
    have h1 := ContinuousLinearEquiv.det_coe_symm D
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] at h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact congrArg (LinearMap.det (fderiv ℝ (Gt H (delFacet μ k v) hk) s :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) * ·) h1
  refine ⟨hcol.differentiableAt, ?_, ?_⟩
  · rw [hdet', sign_mul, sign_inv_eq, SignType.coe_mul, hsgn, mul_comm]
  · rw [hdet']
    exact mul_ne_zero hdet (inv_ne_zero hD)

end Deriv

/-! ### The coboundary identity -/

section Identity

/-- The signed zero count of `H` on `(0, 1) × relint τ` in the time chart of `τ`
(`0` unless `dim τ + 1 = n`). -/
def cz (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ)
    (τ : Fin (m + 1) → Finset (Fin (N + 1))) : ℤ :=
  if h : #(edgeSet τ) + 1 = n then zc (Gt H τ h) (tDom τ h) else 0

theorem cz_eq (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ)
    (τ : Fin (m + 1) → Finset (Fin (N + 1))) (h : #(edgeSet τ) + 1 = n) :
    cz H τ = zc (Gt H τ h) (tDom τ h) := by
  simp [cz, h]

theorem prodDim_add_sum_card_sdiff {r : ℕ} {μ ν : Fin r → Finset (Fin (N + 1))}
    (hsub : ∀ i, ν i ⊆ μ i) (hne : ∀ i, (ν i).Nonempty) :
    prodDim ν + ∑ i, #(μ i \ ν i) = prodDim μ := by
  unfold prodDim dims
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 := card_sdiff_of_subset (hsub i)
  have h2 := card_le_card (hsub i)
  have h3 := card_pos.2 (hne i)
  omega

theorem prodDim_supp_add_one {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (μ i)) {k : Fin (m + 1)}
    {v : Fin (N + 1)} (hv : v ∈ μ k) (h0 : x k v = 0) :
    prodDim (fun i => supp (x i)) + 1 ≤ prodDim μ := by
  have h := prodDim_add_sum_card_sdiff (μ := μ) (ν := fun i => supp (x i)) (fun i => (hx i).2)
    (fun i => supp_nonempty_of_mem_Simplex (hx i).1)
  have : 1 ≤ ∑ i, #(μ i \ supp (x i)) :=
    calc 1 ≤ #(μ k \ supp (x k)) := card_pos.2 ⟨v, mem_sdiff.2 ⟨hv, fun h => (mem_supp.1 h) h0⟩⟩
      _ ≤ _ := single_le_sum (f := fun i => #(μ i \ supp (x i))) (fun i _ => Nat.zero_le _)
        (mem_univ k)
  omega

theorem prodDim_supp_add_two {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (μ i)) {k k' : Fin (m + 1)}
    {v v' : Fin (N + 1)} (hv : v ∈ μ k) (hv' : v' ∈ μ k') (hne : (k, v) ≠ (k', v'))
    (h0 : x k v = 0) (h0' : x k' v' = 0) :
    prodDim (fun i => supp (x i)) + 2 ≤ prodDim μ := by
  have h := prodDim_add_sum_card_sdiff (μ := μ) (ν := fun i => supp (x i)) (fun i => (hx i).2)
    (fun i => supp_nonempty_of_mem_Simplex (hx i).1)
  have hm : v ∈ μ k \ supp (x k) := mem_sdiff.2 ⟨hv, fun h => (mem_supp.1 h) h0⟩
  have hm' : v' ∈ μ k' \ supp (x k') := mem_sdiff.2 ⟨hv', fun h => (mem_supp.1 h) h0'⟩
  have : 2 ≤ ∑ i, #(μ i \ supp (x i)) := by
    by_cases hkk : k = k'
    · subst hkk
      have hvv : v ≠ v' := fun h => hne (by rw [h])
      calc 2 = #({v, v'} : Finset (Fin (N + 1))) := (card_pair hvv).symm
        _ ≤ #(μ k \ supp (x k)) := card_le_card (by
            intro w hw
            rcases mem_insert.1 hw with rfl | hw
            · exact hm
            · rw [mem_singleton.1 hw]
              exact hm')
        _ ≤ _ := single_le_sum (f := fun i => #(μ i \ supp (x i))) (fun i _ => Nat.zero_le _)
            (mem_univ k)
    · have h1 := card_pos.2 ⟨v, hm⟩
      have h2 := card_pos.2 ⟨v', hm'⟩
      calc 2 ≤ #(μ k \ supp (x k)) + #(μ k' \ supp (x k')) := by omega
        _ = ∑ i ∈ {k, k'}, #(μ i \ supp (x i)) :=
            (sum_pair (f := fun i => #(μ i \ supp (x i))) hkk).symm
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  omega

theorem exists_zero_of_gauge_eq_one {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    {x : Fin (m + 1) → Fin (N + 1) → ℝ} (h : gauge μ x = 1) : ∃ k, ∃ v ∈ μ k, x k v = 0 := by
  obtain ⟨⟨k, v⟩, -, hmax⟩ := exists_mem_eq_sup' univ_nonempty (gterm μ x)
  have hg : gterm μ x (k, v) = 1 := by
    rw [← hmax]
    exact h
  have hvμ : v ∈ μ k := by
    by_contra hv
    simp [gterm, hv] at hg
  refine ⟨k, v, hvμ, ?_⟩
  have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 ⟨v, hvμ⟩
  simp only [gterm, hvμ, ite_true] at hg
  have : (#(μ k) : ℝ) * x k v = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hpos.ne'

theorem eq_one_of_card_le_one {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (μ i)) {k : Fin (m + 1)}
    {v : Fin (N + 1)} (hv : v ∈ μ k) (h1 : #(μ k) ≤ 1) : x k v = 1 := by
  have hs := (hx k).1.2
  rw [Finset.sum_eq_single v] at hs
  · exact hs
  · intro w _ hwv
    by_contra h
    exact hwv (card_le_one.1 h1 w ((hx k).2 (mem_supp.2 h)) v hv)
  · simp

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n)
  {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ}

/-- **The signed zeros on a top cell and the degree of the collar map.** The signed zeros of
`H 0` on the open cell and the signed zeros of `H` on `(0, 1) × relint τ` over its facets `τ`,
counted with the incidence signs, add up to the degree of the collar map. Here `H` has no zeros at
time `1` on the retraction of `∂D = {ρ = 2}`, none on the faces of codimension `≥ 2`, and none at
time `0` on the boundary, and its zeros are regular. -/
theorem zc_add_sum_cz_eq_brouwerDegree_collar (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2)
    (hone : ∀ z, rho μ hE z = 2 → H 1 (chart μ hE (retr μ hE z)) ≠ 0)
    (hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (μ i)) → prodDim (fun i => supp (y i)) + 2 ≤ n → H t y ≠ 0)
    (hzero : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 0 y ≠ 0)
    (hreg0 : IsRegZ (G0 H μ hE) (cellDom μ hE))
    (hregt : ∀ k, ∀ v ∈ μ k, 2 ≤ #(μ k) → ∀ hk : #(edgeSet (delFacet μ k v)) + 1 = n,
      IsRegZ (Gt H (delFacet μ k v) hk) (tDom (delFacet μ k v) hk)) :
    zc (G0 H μ hE) (cellDom μ hE) +
      ∑ k, ∑ v ∈ μ k, (if 2 ≤ #(μ k) then incid μ k v * cz H (delFacet μ k v) else 0) =
        brouwerDegree (collar μ hE H) (colDom μ hE) 0 := by
  have hdim : prodDim μ = n := (card_edgeSet μ).symm.trans hE
  have hkk : ∀ k, ∀ v ∈ μ k, 2 ≤ #(μ k) → #(edgeSet (delFacet μ k v)) + 1 = n :=
    fun k v hv h2 => by rw [card_edgeSet, prodDim_delFacet hv h2, hdim]
  set A := collar μ hE H with hA
  set Z := {z ∈ colDom μ hE | A z = 0} with hZ
  set sg : (Fin n → ℝ) → ℤ := fun z => ((SignType.sign (fderiv ℝ A z).det : SignType) : ℤ)
    with hsg
  -- the collar map is `G0` on the cell
  have hQ : ∀ z ∈ cellDom μ hE, A =ᶠ[𝓝 z] G0 H μ hE := by
    intro z hz
    filter_upwards [(isOpen_cellDom μ hE hmin).mem_nhds hz] with w hw
    have hρ := (mem_cellDom_iff_rho_lt hE hmin w).1 hw
    rw [hA, collar, G0, retr_of_rho_le hE hρ.le, max_eq_left (by linarith)]
  -- the zeros of the collar map lie in the cell or in the collar pieces
  have hclass : ∀ z ∈ Z, z ∈ cellDom μ hE ∨ ∃ kv : Fin (m + 1) × Fin (N + 1),
      (kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)) ∧ z ∈ piece hE kv.1 kv.2 := by
    rintro z ⟨hz2, hz0⟩
    rcases lt_trichotomy (rho μ hE z) 1 with hlt | heq | hgt
    · exact Or.inl ((mem_cellDom_iff_rho_lt hE hmin z).2 hlt)
    · exfalso
      have hx := chart_retr_mem_face hE hmin z
      rw [retr_of_rho_le hE heq.le] at hx
      obtain ⟨k, v, hv, h0⟩ := exists_zero_of_gauge_eq_one (μ := μ) (x := chart μ hE z) heq
      refine hzero _ hx (by have := prodDim_supp_add_one hx hv h0; omega) ?_
      rw [hA, collar, retr_of_rho_le hE heq.le, heq, sub_self, max_self] at hz0
      exact hz0
    · right
      have hx := chart_retr_mem_face hE hmin z
      obtain ⟨k, v, hv, h0⟩ := exists_zero_of_gauge_eq_one (μ := μ)
        (x := chart μ hE (retr μ hE z)) (rho_retr_of_one_le hE hmin hgt.le)
      have h2 : 2 ≤ #(μ k) := by
        by_contra hlt
        have := eq_one_of_card_le_one hx hv (by omega)
        rw [h0] at this
        exact zero_ne_one this
      refine ⟨(k, v), ⟨hv, h2⟩, ?_⟩
      by_contra hp
      have hz2' : rho μ hE z < 2 := hz2
      obtain ⟨i, w, hw, hle⟩ : ∃ i, ∃ w ∈ delFacet μ k v i, chart μ hE (retr μ hE z) i w ≤ 0 := by
        by_contra hall
        push Not at hall
        exact hp ⟨hgt, hz2', hall⟩
      have hw0 : chart μ hE (retr μ hE z) i w = 0 := le_antisymm hle ((hx i).1.1 w)
      have hne : (k, v) ≠ (i, w) := by
        rintro ⟨⟩
        rw [delFacet_self] at hw
        exact (mem_erase.1 hw).1 rfl
      have h22 := prodDim_supp_add_two hx hv (delFacet_subset μ k i v hw) hne h0 hw0
      refine hlow (rho μ hE z - 1) ⟨by linarith, by linarith⟩ _ hx (by omega) ?_
      rw [hA, collar, max_eq_right (by linarith)] at hz0
      exact hz0
  -- regularity of the zeros
  have hregZ : ∀ z ∈ Z, DifferentiableAt ℝ A z ∧ (fderiv ℝ A z).det ≠ 0 := by
    intro z hz
    rcases hclass z hz with hq | ⟨⟨k, v⟩, ⟨hv, h2⟩, hp⟩
    · have hG0 : G0 H μ hE z = 0 := by
        rw [← (hQ z hq).eq_of_nhds]
        exact hz.2
      obtain ⟨hd, hdet⟩ := hreg0 z hq hG0
      refine ⟨hd.congr_of_eventuallyEq (hQ z hq), ?_⟩
      rw [(hQ z hq).fderiv_eq]
      exact hdet
    · have hk := hkk k v hv h2
      have hs := psiInv_mem_tDom hE hk hv h2 hmin hp
      have hG : Gt H (delFacet μ k v) hk (psiInv hE hk z) = 0 := by
        rw [← collar_eq_Gt hE hk hv h2 hmin H hp]
        exact hz.2
      obtain ⟨hd, hdet⟩ := hregt k v hv h2 hk _ hs hG
      obtain ⟨h1, -, h3⟩ := collar_chain hE hk hv h2 hmin H hp hd hdet
      exact ⟨h1, h3⟩
  -- the degree is the signed count of the zeros
  have hp0 : (0 : Fin n → ℝ) ∉ A '' frontier (colDom μ hE) := by
    rintro ⟨z, hz, h0⟩
    have h2 : rho μ hE z = 2 := frontier_colDom_subset hE hz
    rw [hA, collar, h2] at h0
    norm_num at h0
    exact hone z h2 h0
  have hderiv : ∀ z ∈ colDom μ hE, A z = 0 → HasFDerivAt A (fderiv ℝ A z) z :=
    fun z hz h0 => (hregZ z ⟨hz, h0⟩).1.hasFDerivAt
  have hdet0 : ∀ z ∈ colDom μ hE, A z = 0 → (fderiv ℝ A z).det ≠ 0 :=
    fun z hz h0 => (hregZ z ⟨hz, h0⟩).2
  have hfin : Z.Finite := finite_zeros_of_hasFDerivAt (isOpen_colDom hE) (isBounded_colDom hE hmin)
    (continuous_collar hE hcont).continuousOn hp0 hderiv hdet0
  have hsum : ∑ᶠ z ∈ Z, sg z = brouwerDegree A (colDom μ hE) 0 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact (brouwerDegree_eq_sum_sign_det (isOpen_colDom hE) (isBounded_colDom hE hmin)
      (continuous_collar hE hcont).continuousOn hp0 hderiv hdet0).symm
  -- split the zeros
  set I : Set (Fin (m + 1) × Fin (N + 1)) := {kv | kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)} with hI
  have hZeq : Z = (cellDom μ hE ∩ Z) ∪ ⋃ kv ∈ I, (piece hE kv.1 kv.2 ∩ Z) := by
    ext z
    constructor
    · intro hz
      rcases hclass z hz with h | ⟨kv, hkv, hp⟩
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨kv, hkv, hp, hz⟩)
    · rintro (h | h)
      · exact h.2
      · obtain ⟨kv, _, _, hz⟩ := Set.mem_iUnion₂.1 h
        exact hz
  have hdisj : Disjoint (cellDom μ hE ∩ Z) (⋃ kv ∈ I, (piece hE kv.1 kv.2 ∩ Z)) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨kv, _, hp, _⟩ := Set.mem_iUnion₂.1 hz'
    have := (mem_cellDom_iff_rho_lt hE hmin z).1 hz.1
    linarith [hp.1]
  have hpw : I.PairwiseDisjoint fun kv => piece hE kv.1 kv.2 ∩ Z := by
    rintro ⟨k, v⟩ ⟨hv, h2⟩ ⟨k', v'⟩ ⟨hv', h2'⟩ hne
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h0 := (chart_retr_mem_face_delFacet hE hv h2 hmin hz.1 k).2
    have hmem : v ∈ delFacet μ k' v' k := by
      rw [delFacet_apply]
      split_ifs with hkk'
      · subst hkk'
        exact mem_erase.2 ⟨fun h => hne (by rw [h]), hv⟩
      · exact hv
    exact (hz'.1.2.2 k v hmem).ne' h0
  rw [hZeq, finsum_mem_union hdisj (hfin.subset Set.inter_subset_right)
    (hfin.subset (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)),
    finsum_mem_biUnion hpw (Set.toFinite I) (fun _ _ => hfin.subset Set.inter_subset_right)]
    at hsum
  -- the cell
  have hcell : ∑ᶠ z ∈ cellDom μ hE ∩ Z, sg z = zc (G0 H μ hE) (cellDom μ hE) := by
    rw [zc]
    refine finsum_mem_congr ?_ fun z hz => ?_
    · ext z
      constructor
      · rintro ⟨hq, -, h0⟩
        exact ⟨hq, by rw [← (hQ z hq).eq_of_nhds]; exact h0⟩
      · rintro ⟨hq, h0⟩
        have hρ := (mem_cellDom_iff_rho_lt hE hmin z).1 hq
        exact ⟨hq, show rho μ hE z < 2 by linarith, by rw [(hQ z hq).eq_of_nhds]; exact h0⟩
    · simp only [hsg]
      rw [(hQ z hz.1).fderiv_eq]
  -- the collar pieces
  have hpiece : ∀ kv ∈ I, ∑ᶠ z ∈ piece hE kv.1 kv.2 ∩ Z, sg z =
      incid μ kv.1 kv.2 * cz H (delFacet μ kv.1 kv.2) := by
    rintro ⟨k, v⟩ ⟨hv, h2⟩
    have hk := hkk k v hv h2
    have himg : piece hE k v ∩ Z =
        psi hE hk '' {s ∈ tDom (delFacet μ k v) hk | Gt H (delFacet μ k v) hk s = 0} := by
      ext z
      constructor
      · rintro ⟨hp, hz⟩
        refine ⟨psiInv hE hk z, ⟨psiInv_mem_tDom hE hk hv h2 hmin hp, ?_⟩,
          psi_psiInv hE hk hv h2 hmin hp⟩
        rw [← collar_eq_Gt hE hk hv h2 hmin H hp]
        exact hz.2
      · rintro ⟨s, ⟨hs, h0⟩, rfl⟩
        have hp := psi_mem_piece hE hk hv h2 hmin hs
        refine ⟨hp, hp.2.1, ?_⟩
        rw [hA, collar_eq_Gt hE hk hv h2 hmin H hp, psiInv_psi hE hk hv h2 hmin hs]
        exact h0
    have hinj : Set.InjOn (psi hE hk)
        {s ∈ tDom (delFacet μ k v) hk | Gt H (delFacet μ k v) hk s = 0} := by
      intro s hs s' hs' h
      rw [← psiInv_psi hE hk hv h2 hmin hs.1, h, psiInv_psi hE hk hv h2 hmin hs'.1]
    simp only
    rw [cz_eq H _ hk, zc, mul_finsum_mem, himg, finsum_mem_image hinj]
    refine finsum_mem_congr rfl fun s hs => ?_
    have hp := psi_mem_piece hE hk hv h2 hmin hs.1
    have hpsi := psiInv_psi hE hk hv h2 hmin hs.1
    obtain ⟨hd, hdet⟩ := hregt k v hv h2 hk s hs.1 hs.2
    rw [← hpsi] at hd hdet
    have := (collar_chain hE hk hv h2 hmin H hp hd hdet).2.1
    rw [hpsi] at this
    exact this
  rw [hcell, finsum_mem_congr rfl hpiece] at hsum
  have hIf : I = ↑(univ.filter fun kv : Fin (m + 1) × Fin (N + 1) =>
      kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)) := by
    ext kv
    simp [hI]
  rw [hIf, finsum_mem_coe_finset, sum_filter, Fintype.sum_prod_type] at hsum
  convert hsum using 2
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_and]
  rw [sum_ite_mem, univ_inter]

/-- **The coboundary identity on a top cell.** The signed zeros of `H 0` on the open cell
and the signed zeros of `H` on `(0, 1) × relint τ` over its facets `τ` cancel with the incidence
signs, provided `H` has no zeros at time `1`, on the faces of codimension `≥ 2`, and at time `0`
on the boundary, and its zeros are regular. -/
theorem collar_identity (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2)
    (hone : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) → H 1 y ≠ 0)
    (hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (μ i)) → prodDim (fun i => supp (y i)) + 2 ≤ n → H t y ≠ 0)
    (hzero : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 0 y ≠ 0)
    (hreg0 : IsRegZ (G0 H μ hE) (cellDom μ hE))
    (hregt : ∀ k, ∀ v ∈ μ k, 2 ≤ #(μ k) → ∀ hk : #(edgeSet (delFacet μ k v)) + 1 = n,
      IsRegZ (Gt H (delFacet μ k v) hk) (tDom (delFacet μ k v) hk)) :
    zc (G0 H μ hE) (cellDom μ hE) +
      ∑ k, ∑ v ∈ μ k, (if 2 ≤ #(μ k) then incid μ k v * cz H (delFacet μ k v) else 0) = 0 :=
  (zc_add_sum_cz_eq_brouwerDegree_collar hE hmin hcont
    (fun z _ => hone _ (chart_retr_mem_face hE hmin z)) hlow hzero hreg0 hregt).trans
    (brouwerDegree_collar_eq_zero hE hmin hcont hone)

end Identity

end Obstruction

end TopComb
