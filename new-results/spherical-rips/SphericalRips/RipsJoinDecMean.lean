import SphericalRips.RipsJoinDecSph

/-!
# The normalized mean `V → S^n` is a homotopy equivalence (proof of Theorem `thm:join`)

Let `D ⊂ S^n` be dense and `r > π/2`; `V ⊂ |VR(D; r)|` is the open set of points of nonzero mean
and `h : V → S^n` the normalized mean (`hSMap`).

* `iMap`: for `ε = min(π/4, (r - π/2)/2)` and a finite `ε/2`-net `F ⊂ D`, the point of
  `|VR(D; r)|` with weights proportional to `max(0, ⟨x, y⟩ - cos ε)`, `x ∈ F`.
* `exists_homotopyEquiv_hSMap`: `h` is a homotopy equivalence with inverse `iMap`. As in the
  manuscript, `h ∘ i ≃ id` by normalized segments, and `i ∘ h ≃ id` by the segments from `μ` to
  `μ⁺` (weights proportional to `μ(x) max(0, ⟨x, m(μ)⟩)`) and from `μ⁺` to `i(h(μ))`; the union of
  the supports of `μ⁺` and `i(h(μ))` has diameter less than `π/2 + ε < r`, and all intermediate
  means have positive inner product with `m(μ)`.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.Simplicial TauCeti.SetLike
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ} {D : Set (GeoSphere n)} {r : ℝ} {h0 : 0 < r}

/-! ## Segments -/

theorem meanR_realizationSegment {ι : Type*} {K : AbstractSimplicialComplex ι} {m : ℕ}
    (E : ι → Eu m) (t : I) (x y : Realization K)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) :
    meanR E (realizationSegment t x y h) = (1 - (t : ℝ)) • meanR E x + (t : ℝ) • meanR E y := by
  have hv : (realizationSegment t x y h).1 = (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 := rfl
  have hl : ∀ z : Realization K, meanR E z = Finsupp.linearCombination ℝ E z.1 := fun z =>
    (Finsupp.linearCombination_apply ℝ z.1).symm
  rw [hl, hl, hl, hv, map_add, map_smul, map_smul]

/-! ## The net and the map `i` -/

/-- The radius `ε = min(π/4, (r - π/2)/2)`. -/
def epsR (r : ℝ) : ℝ := min (π / 4) ((r - π / 2) / 2)

variable (hrπ : π / 2 < r)
include hrπ

theorem epsR_pos : 0 < epsR r := lt_min (by positivity) (by linarith)

omit hrπ in
theorem epsR_le : epsR r ≤ π / 4 := min_le_left _ _

theorem epsR_lt : π / 2 + epsR r < r := by
  have := min_le_right (π / 4) ((r - π / 2) / 2)
  have : (r - π / 2) / 2 < r - π / 2 := by linarith
  unfold epsR; linarith

theorem two_epsR_lt : 2 * epsR r < r := by
  have := epsR_le (r := r)
  linarith [pi_pos]

theorem cos_epsR_pos : 0 < cos (epsR r) :=
  cos_pos_of_mem_Ioo ⟨by linarith [epsR_pos hrπ, pi_pos], by linarith [epsR_le (r := r), pi_pos]⟩

omit hrπ in
theorem compactSpace_sphM : CompactSpace (SphM (n + 1)) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

/-- A finite `ε/2`-net of `S^n` in `D`. -/
theorem exists_net (hD : Dense D) : ∃ F : Finset D, ∀ y : SphM (n + 1),
    ∃ d ∈ F, cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫ := by
  have := compactSpace_sphM (n := n)
  have hε := epsR_pos hrπ
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun d : D => {y : SphM (n + 1) | cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫})
    (fun d => isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val))
    (fun y _ => by
      obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hD (geoOf y) (epsR r / 2) (half_pos hε)
      refine mem_iUnion.2 ⟨⟨d, hdD⟩, ?_⟩
      have := inner_gt_of_dist_lt (by linarith [epsR_le (r := r), pi_pos])
        (Metric.mem_ball.1 hd)
      rwa [Eg_geoOf] at this)
  exact ⟨F, fun y => by
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
    exact ⟨d, hd, hy⟩⟩

/-- The weight `max(0, ⟨x, y⟩ - cos ε)`. -/
def phiW (r : ℝ) (y : Eu (n + 1)) (d : D) : ℝ := max 0 (⟪Eg (d : GeoSphere n), y⟫ - cos (epsR r))

omit hrπ in
theorem phiW_nonneg (y : Eu (n + 1)) (d : D) : 0 ≤ phiW r y d := le_max_left _ _

omit hrπ in
theorem phiW_pos_iff (y : Eu (n + 1)) (d : D) :
    0 < phiW r y d ↔ cos (epsR r) < ⟪Eg (d : GeoSphere n), y⟫ := by
  rw [phiW, lt_max_iff]; constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · linarith
  · intro h; right; linarith

theorem sum_phiW_pos {F : Finset D}
    (hF : ∀ y : SphM (n + 1), ∃ d ∈ F, cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫)
    (y : SphM (n + 1)) : 0 < ∑ d ∈ F, phiW r (y : Eu (n + 1)) d := by
  obtain ⟨d, hd, hy⟩ := hF y
  refine Finset.sum_pos' (fun d _ => phiW_nonneg _ d) ⟨d, hd, (phiW_pos_iff _ d).2 ?_⟩
  refine lt_trans ?_ hy
  have hε := epsR_pos hrπ
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [epsR_le (r := r), pi_pos])
    (by linarith)

theorem dist_lt_of_phiW_pos {y : SphM (n + 1)} {d : D} (h : 0 < phiW r (y : Eu (n + 1)) d) :
    dist (d : GeoSphere n) (geoOf y) < epsR r := by
  refine dist_lt_of_inner_gt (epsR_pos hrπ).le (by linarith [epsR_le (r := r), pi_pos]) ?_
  rw [Eg_geoOf]
  exact (phiW_pos_iff _ d).1 h

/-- The weights of `i(y)`. -/
def iW (F : Finset D) (y : Eu (n + 1)) (d : D) : ℝ := phiW r y d / ∑ e ∈ F, phiW r y e

theorem iW_mem {F : Finset D}
    (hF : ∀ y : SphM (n + 1), ∃ d ∈ F, cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫)
    (y : SphM (n + 1)) :
    (F.filter fun d => iW (r := r) F (y : Eu (n + 1)) d ≠ 0) ∈ vrD D r h0 := by
  have hS := sum_phiW_pos hrπ hF y
  have hpos : ∀ d ∈ F.filter (fun d => iW (r := r) F (y : Eu (n + 1)) d ≠ 0),
      0 < phiW r (y : Eu (n + 1)) d := fun d hd => by
    have := (Finset.mem_filter.1 hd).2
    rcases (phiW_nonneg (r := r) (y : Eu (n + 1)) d).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [iW, ← h, zero_div]) this
  refine ⟨?_, fun a ha b hb => ?_⟩
  · obtain ⟨d, hd, hy⟩ := hF y
    refine ⟨d, Finset.mem_filter.2 ⟨hd, ?_⟩⟩
    refine div_ne_zero ((phiW_pos_iff _ d).2 (lt_trans ?_ hy)).ne' hS.ne'
    have hε := epsR_pos hrπ
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [epsR_le (r := r), pi_pos])
      (by linarith)
  · have h1 := dist_lt_of_phiW_pos hrπ (hpos a ha)
    have h2 := dist_lt_of_phiW_pos hrπ (hpos b hb)
    rw [dist_comm] at h2
    change dist (a : GeoSphere n) b < r
    have := dist_triangle (a : GeoSphere n) (geoOf y) b
    linarith [two_epsR_lt hrπ]

variable {F : Finset D}
  (hF : ∀ y : SphM (n + 1), ∃ d ∈ F, cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫)
include hF

/-- The point `i(y)` of `|VR(D; r)|`. -/
def iPt (y : SphM (n + 1)) : Realization (vrD D r h0) :=
  finPt F (iW (r := r) F (y : Eu (n + 1))) (fun d _ => div_nonneg (phiW_nonneg _ d)
      (sum_phiW_pos hrπ hF y).le)
    (by simp only [iW, ← Finset.sum_div]; exact div_self (sum_phiW_pos hrπ hF y).ne')
    (iW_mem hrπ hF y)

theorem iPt_val (y : SphM (n + 1)) :
    (iPt hrπ hF (h0 := h0) y).1 = finFs F (iW (r := r) F (y : Eu (n + 1))) := rfl

open Classical in
theorem iPt_apply (y : SphM (n + 1)) (d : D) :
    (iPt hrπ hF (h0 := h0) y).1 d = if d ∈ F then iW (r := r) F (y : Eu (n + 1)) d else 0 := by
  rw [iPt_val, finFs_apply]

theorem meanR_iPt (y : SphM (n + 1)) :
    meanR (ED D) (iPt hrπ hF (h0 := h0) y) =
      ∑ d ∈ F, iW (r := r) F (y : Eu (n + 1)) d • ED D d :=
  meanR_finPt _ _ _ _ _ _

theorem continuous_iW (d : D) :
    Continuous fun y : SphM (n + 1) => iW (r := r) F (y : Eu (n + 1)) d := by
  have hφ : ∀ e : D, Continuous fun y : SphM (n + 1) => phiW r (y : Eu (n + 1)) e := fun e =>
    continuous_const.max ((continuous_const.inner continuous_subtype_val).sub continuous_const)
  exact (hφ d).div (continuous_finsetSum _ fun e _ => hφ e) fun y => (sum_phiW_pos hrπ hF y).ne'

theorem continuous_iPt : Continuous (iPt hrπ hF (h0 := h0)) := by
  classical
  refine continuous_realization_of_support_subset F (fun y => ?_) fun d => ?_
  · rw [iPt_val, support_finFs]; exact Finset.filter_subset _ _
  · simp only [iPt_apply]
    split_ifs
    · exact continuous_iW hrπ hF d
    · exact continuous_const

theorem inner_meanR_iPt_pos (y : SphM (n + 1)) :
    0 < ⟪meanR (ED D) (iPt hrπ hF (h0 := h0) y), (y : Eu (n + 1))⟫ := by
  rw [meanR_iPt, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  have hS := sum_phiW_pos hrπ hF y
  have hterm : ∀ d ∈ F, 0 ≤ iW (r := r) F (y : Eu (n + 1)) d * ⟪ED D d, (y : Eu (n + 1))⟫ :=
    fun d _ => by
      rcases (phiW_nonneg (r := r) (y : Eu (n + 1)) d).lt_or_eq with h | h
      · exact mul_nonneg (div_nonneg h.le hS.le)
          (lt_trans (cos_epsR_pos hrπ) ((phiW_pos_iff _ d).1 h)).le
      · rw [iW, ← h, zero_div, zero_mul]
  obtain ⟨d, hd, hy⟩ := hF y
  refine Finset.sum_pos' hterm ⟨d, hd, mul_pos (div_pos ((phiW_pos_iff _ d).2 ?_) hS) ?_⟩
  · refine lt_trans ?_ hy
    have hε := epsR_pos hrπ
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [epsR_le (r := r), pi_pos])
      (by linarith)
  · exact lt_trans (cos_pos_of_mem_Ioo ⟨by linarith [epsR_pos hrπ, pi_pos],
      by linarith [epsR_le (r := r), pi_pos]⟩) hy

/-- **The map `i : S^n → V`.** -/
def iMap : C(SphM (n + 1), vSet (K := vrD D r h0) (ED D)) :=
  ⟨fun y => ⟨iPt hrπ hF y, fun h => by
      have := inner_meanR_iPt_pos hrπ hF (h0 := h0) y
      rw [h, inner_zero_left] at this
      exact lt_irrefl _ this⟩, (continuous_iPt hrπ hF).subtype_mk _⟩

theorem hSMap_iMap_homotopic :
    (hSMap.comp (iMap hrπ hF (h0 := h0))).Homotopic (ContinuousMap.id (SphM (n + 1))) :=
  homotopic_sph_of_inner_pos fun y => inner_nrm_pos (inner_meanR_iPt_pos hrπ hF y)

end SphericalRips.JoinDec
