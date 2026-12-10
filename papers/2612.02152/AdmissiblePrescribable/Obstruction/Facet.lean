module

public import AdmissiblePrescribable.Obstruction.ChartDeg
public import AdmissiblePrescribable.Obstruction.Target

@[expose] public section

/-!
# Time charts, zero counts, and the radial gauge of a top cell

* `tz`, `ecoord`, `tmk`: a point `s ∈ ℝ^n` with `n = k + 1` is a time `s (tz hk)` and `k` edge
  coordinates `ecoord hk s`. For a cell `τ` with `#(edgeSet τ) + 1 = n`, `tchart τ hk s` is the
  point of `τ` with edge coordinates `ecoord hk s`, and `tDom τ hk` is `(0,1) × cellDom τ`.
* `zc G Ω`: the number of zeros of `G` in `Ω`, counted with the sign of the Jacobian determinant.
* For a top cell `μ` (`#(edgeSet μ) = n`): the barycenter `bary μ`, its chart point `cpt μ hE`,
  and the gauge `gauge μ x = max_{(k,v), v ∈ μₖ} (1 - #μₖ · x_k(v))` (and `0`). In the chart,
  `ρ = gauge ∘ chart` is positively homogeneous about `cpt` (`rho_homog`), `ρ < 1` is the open
  cell (`mem_cellDom_iff_rho_lt`), and `ρ ≤ 1` is the closed cell (`chart_mem_face_of_rho_le`).
-/

noncomputable section

open Finset Topology

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m n : ℕ}

/-! ### Time charts -/

/-- The time index `0`. -/
def tz {k : ℕ} (hk : k + 1 = n) : Fin n := Fin.cast hk 0

/-- The edge coordinates `s₁, …, s_k`. -/
def ecoord {k : ℕ} (hk : k + 1 = n) (s : Fin n → ℝ) : Fin k → ℝ :=
  fun q => s (Fin.cast hk q.succ)

/-- The point with time `t` and edge coordinates `u`. -/
def tmk {k : ℕ} (hk : k + 1 = n) (t : ℝ) (u : Fin k → ℝ) : Fin n → ℝ :=
  fun i => Fin.cases t u (Fin.cast hk.symm i)

@[simp] theorem tmk_tz {k : ℕ} (hk : k + 1 = n) (t : ℝ) (u : Fin k → ℝ) :
    tmk hk t u (tz hk) = t := by
  simp [tmk, tz]

@[simp] theorem ecoord_tmk {k : ℕ} (hk : k + 1 = n) (t : ℝ) (u : Fin k → ℝ) :
    ecoord hk (tmk hk t u) = u := by
  funext q
  simp [tmk, ecoord]

theorem tmk_eta {k : ℕ} (hk : k + 1 = n) (s : Fin n → ℝ) :
    tmk hk (s (tz hk)) (ecoord hk s) = s := by
  subst hk
  funext i
  induction i using Fin.cases with
  | zero => simp [tmk, tz]
  | succ q => simp [tmk, ecoord]

theorem ecoord_add {k : ℕ} (hk : k + 1 = n) (s s' : Fin n → ℝ) :
    ecoord hk (s + s') = ecoord hk s + ecoord hk s' := rfl

theorem ecoord_smul {k : ℕ} (hk : k + 1 = n) (c : ℝ) (s : Fin n → ℝ) :
    ecoord hk (c • s) = c • ecoord hk s := rfl

theorem continuous_ecoord {k : ℕ} (hk : k + 1 = n) : Continuous (ecoord hk) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_tmk {k : ℕ} (hk : k + 1 = n) :
    Continuous fun p : ℝ × (Fin k → ℝ) => tmk hk p.1 p.2 := by
  refine continuous_pi fun i => ?_
  simp only [tmk]
  induction Fin.cast hk.symm i using Fin.cases with
  | zero => exact continuous_fst
  | succ q => exact (continuous_apply q).comp continuous_snd

/-- The time chart of a cell `σ` with `#(edgeSet σ) + 1 = n`. -/
def tchart (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet σ) + 1 = n)
    (s : Fin n → ℝ) : Fin (m + 1) → Fin (N + 1) → ℝ :=
  chart σ rfl (ecoord hk s)

/-- `(0, 1) × cellDom σ` in the time chart. -/
def tDom (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet σ) + 1 = n) :
    Set (Fin n → ℝ) :=
  {s | 0 < s (tz hk) ∧ s (tz hk) < 1 ∧ ecoord hk s ∈ cellDom σ rfl}

theorem isOpen_tDom (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet σ) + 1 = n)
    (hmin : ∀ i, minV (σ i) ∈ σ i) : IsOpen (tDom σ hk) :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    ((isOpen_lt (continuous_apply _) continuous_const).inter
    ((isOpen_cellDom σ rfl hmin).preimage (continuous_ecoord hk)))

/-! ### Zero counts -/

/-- The zeros of `G` in `Ω`, counted with the sign of the Jacobian determinant. -/
def zc (G : (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (Fin n → ℝ)) : ℤ :=
  ∑ᶠ s ∈ {s ∈ Ω | G s = 0}, ((SignType.sign (fderiv ℝ G s).det : SignType) : ℤ)

/-- The homotopy on the time chart of `σ`. -/
def Gt (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ)
    (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet σ) + 1 = n) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  H (s (tz hk)) (tchart σ hk s)

/-- The time-`0` map on the chart of a top cell. -/
def G0 (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ)
    (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hE : #(edgeSet σ) = n) (z : Fin n → ℝ) :
    Fin n → ℝ :=
  H 0 (chart σ hE z)

/-! ### Linearity of the chart -/

section Chart

variable (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)

theorem disp_smul (c : ℝ) (t : Fin k → ℝ) (i : Fin (m + 1)) :
    disp σ hE (c • t) i = c • disp σ hE t i := by
  simp only [disp, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem disp_sub (t t' : Fin k → ℝ) (i : Fin (m + 1)) :
    disp σ hE (t - t') i = disp σ hE t i - disp σ hE t' i := by
  have h := disp_add σ hE (t - t') t' i
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem chart_sub (t t' : Fin k → ℝ) :
    chart σ hE t - chart σ hE t' = fun i => disp σ hE (t - t') i := by
  funext i
  simp only [Pi.sub_apply, chart, disp_sub]
  abel

theorem chart_affine (p z : Fin k → ℝ) (c : ℝ) :
    chart σ hE (p + c • (z - p)) = chart σ hE p + c • (chart σ hE z - chart σ hE p) := by
  funext i
  rw [chart_add, chart_sub, Pi.add_apply, Pi.smul_apply, disp_smul]

theorem unchart_chart (s : Fin k → ℝ) : unchart σ hE (chart σ hE s) = s := by
  funext q
  obtain ⟨⟨i, v⟩, rfl⟩ := (edgeEquiv σ hE).surjective q
  rw [unchart, Equiv.symm_apply_apply, chart_apply_edge]

theorem unchart_add (y y' : Fin (m + 1) → Fin (N + 1) → ℝ) :
    unchart σ hE (y + y') = unchart σ hE y + unchart σ hE y' := rfl

theorem unchart_smul (c : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    unchart σ hE (c • y) = c • unchart σ hE y := rfl

theorem unchart_sub (y y' : Fin (m + 1) → Fin (N + 1) → ℝ) :
    unchart σ hE (y - y') = unchart σ hE y - unchart σ hE y' := rfl

theorem continuous_unchart : Continuous (unchart σ hE) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

theorem continuous_chart' : Continuous (chart σ hE) :=
  continuous_pi fun i => continuous_chart σ hE i

end Chart

/-! ### Cells and points of `Π` -/

theorem mem_PiK_of_face {K : Cx N} {dd : Fin (m + 1) → ℕ} {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (μ i)) :
    x ∈ PiK K dd :=
  ⟨⟨fun i => (hx i).1, fun i j hij => (hμ.2.1 i j hij).mono (hx i).2 (hx j).2,
    hμ.2.2.mono (fun i => card_le_card (hx i).2) le_rfl⟩,
    fun i => K.down_closed _ (hμ.1 i) _ (hx i).2 (supp_nonempty_of_mem_Simplex (hx i).1)⟩

/-- The support cell of a point of a closed cell is a cell. -/
theorem isPiCell_supp {K : Cx N} {dd : Fin (m + 1) → ℕ} {μ : Fin (m + 1) → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (μ i)) :
    IsPiCell K dd fun i => supp (x i) :=
  ⟨fun i => K.down_closed _ (hμ.1 i) _ (hx i).2 (supp_nonempty_of_mem_Simplex (hx i).1),
    fun i j hij => (hμ.2.1 i j hij).mono (hx i).2 (hx j).2,
    hμ.2.2.mono (fun i => card_le_card (hx i).2) le_rfl⟩

/-! ### The barycenter and the gauge of a top cell -/

section Gauge

variable (μ : Fin (m + 1) → Finset (Fin (N + 1)))

/-- The barycenter of the closed cell `μ`. -/
def bary : Fin (m + 1) → Fin (N + 1) → ℝ :=
  fun k v => if v ∈ μ k then ((#(μ k) : ℝ))⁻¹ else 0

theorem bary_mem_face (hne : ∀ k, (μ k).Nonempty) (k : Fin (m + 1)) : bary μ k ∈ face (μ k) := by
  have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 (hne k)
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · simp only [bary]
    split_ifs
    · exact (inv_pos.2 hpos).le
    · exact le_rfl
  · simp only [bary]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  · by_contra h
    exact (mem_supp.1 hv) (by simp [bary, h])

/-- The terms of the gauge. -/
def gterm (x : Fin (m + 1) → Fin (N + 1) → ℝ) (kv : Fin (m + 1) × Fin (N + 1)) : ℝ :=
  if kv.2 ∈ μ kv.1 then 1 - (#(μ kv.1) : ℝ) * x kv.1 kv.2 else 0

/-- The gauge `max_{(k,v), v ∈ μₖ} (1 - #μₖ · x_k(v))` (and `0`). -/
def gauge (x : Fin (m + 1) → Fin (N + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty (gterm μ x)

theorem gterm_le_gauge (x : Fin (m + 1) → Fin (N + 1) → ℝ) (kv : Fin (m + 1) × Fin (N + 1)) :
    gterm μ x kv ≤ gauge μ x :=
  le_sup' (gterm μ x) (mem_univ kv)

theorem continuous_gauge : Continuous (gauge μ) := by
  have : gauge μ = fun x => univ.sup' univ_nonempty fun kv => gterm μ x kv := rfl
  rw [this]
  refine Continuous.finset_sup'_apply univ_nonempty fun kv _ => ?_
  unfold gterm
  split_ifs
  · exact continuous_const.sub (continuous_const.mul
      ((continuous_apply _).comp (continuous_apply _)))
  · exact continuous_const

theorem gterm_homog (hne : ∀ k, (μ k).Nonempty) (x : Fin (m + 1) → Fin (N + 1) → ℝ) (c : ℝ)
    (kv : Fin (m + 1) × Fin (N + 1)) :
    gterm μ (bary μ + c • (x - bary μ)) kv = c * gterm μ x kv := by
  have hpos : (0 : ℝ) < #(μ kv.1) := by exact_mod_cast card_pos.2 (hne kv.1)
  simp only [gterm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bary]
  split_ifs
  · field_simp
    ring
  · simp

theorem gauge_homog (hne : ∀ k, (μ k).Nonempty) (x : Fin (m + 1) → Fin (N + 1) → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : gauge μ (bary μ + c • (x - bary μ)) = c * gauge μ x := by
  simp only [gauge, gterm_homog μ hne]
  exact (mul₀_sup' hc _ _ _).symm

theorem gauge_le_one_iff (x : Fin (m + 1) → Fin (N + 1) → ℝ) :
    gauge μ x ≤ 1 ↔ ∀ k, ∀ v ∈ μ k, 0 ≤ x k v := by
  rw [gauge, sup'_le_iff]
  constructor
  · intro h k v hv
    have := h (k, v) (mem_univ _)
    simp only [gterm, hv, ite_true] at this
    have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 ⟨v, hv⟩
    nlinarith
  · rintro h ⟨k, v⟩ -
    simp only [gterm]
    split_ifs with hv
    · have := h k v hv
      have : (0 : ℝ) ≤ #(μ k) := Nat.cast_nonneg _
      nlinarith
    · exact zero_le_one

theorem gauge_lt_one_iff (x : Fin (m + 1) → Fin (N + 1) → ℝ) :
    gauge μ x < 1 ↔ ∀ k, ∀ v ∈ μ k, 0 < x k v := by
  rw [gauge, sup'_lt_iff]
  constructor
  · intro h k v hv
    have := h (k, v) (mem_univ _)
    simp only [gterm, hv, ite_true] at this
    have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 ⟨v, hv⟩
    nlinarith
  · rintro h ⟨k, v⟩ -
    simp only [gterm]
    split_ifs with hv
    · have := h k v hv
      have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 ⟨v, hv⟩
      nlinarith
    · exact zero_lt_one

end Gauge

/-! ### The gauge in the chart of a top cell -/

section TopCell

variable (μ : Fin (m + 1) → Finset (Fin (N + 1))) (hE : #(edgeSet μ) = n)

/-- The chart point of the barycenter. -/
def cpt : Fin n → ℝ := unchart μ hE (bary μ)

/-- The gauge in the chart. -/
def rho (z : Fin n → ℝ) : ℝ := gauge μ (chart μ hE z)

variable {μ}

theorem chart_cpt (hmin : ∀ i, minV (μ i) ∈ μ i) : chart μ hE (cpt μ hE) = bary μ :=
  chart_unchart μ hE hmin (bary_mem_face μ fun i => ⟨_, hmin i⟩)

theorem chart_radial (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) (c : ℝ) :
    chart μ hE (cpt μ hE + c • (z - cpt μ hE)) = bary μ + c • (chart μ hE z - bary μ) := by
  rw [chart_affine, chart_cpt hE hmin]

theorem rho_homog (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    rho μ hE (cpt μ hE + c • (z - cpt μ hE)) = c * rho μ hE z := by
  rw [rho, chart_radial hE hmin, gauge_homog μ (fun i => ⟨_, hmin i⟩) _ hc, rho]

theorem continuous_rho : Continuous (rho μ hE) :=
  (continuous_gauge μ).comp (continuous_chart' μ hE)

theorem chart_mem_face_of_rho_le (hmin : ∀ i, minV (μ i) ∈ μ i) {z : Fin n → ℝ}
    (hz : rho μ hE z ≤ 1) (i : Fin (m + 1)) : chart μ hE z i ∈ face (μ i) := by
  have h := (gauge_le_one_iff μ _).1 hz
  refine ⟨⟨fun w => ?_, sum_chart μ hE z i⟩, fun w hw => ?_⟩
  · by_cases hw : w ∈ μ i
    · exact h i w hw
    · exact (chart_apply_of_notMem μ hE z (hmin i) hw).ge
  · by_contra hwμ
    exact (mem_supp.1 hw) (chart_apply_of_notMem μ hE z (hmin i) hwμ)

theorem mem_cellDom_iff_rho_lt (hmin : ∀ i, minV (μ i) ∈ μ i) (z : Fin n → ℝ) :
    z ∈ cellDom μ hE ↔ rho μ hE z < 1 := by
  rw [mem_cellDom_iff μ hE hmin, rho, gauge_lt_one_iff]

end TopCell

end Obstruction

end AdmissiblePrescribable
