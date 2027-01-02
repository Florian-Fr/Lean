import SphericalRips.RipsJoinDecMean

/-!
# `i ∘ h ≃ id` on `V` (proof of Theorem `thm:join`)

For `μ ∈ V` with mean `m = m(μ) ≠ 0`, the point `μ⁺` has weights proportional to
`μ(x) max(0, ⟨x, m⟩)`. The segments `μ → μ⁺` (in the simplex of `μ`) and `μ⁺ → i(m/‖m‖)` (in the
simplex spanned by both supports, of diameter less than `π/2 + ε < r`) stay in `V`, because every
intermediate mean has positive inner product with `m`. Hence `i ∘ h ≃ id`, and the normalized
mean `h : V → S^n` is a homotopy equivalence (`exists_homotopyEquiv_hSMap`).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.Simplicial TauCeti.SetLike
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ} {D : Set (GeoSphere n)} {r : ℝ} {h0 : 0 < r}

/-! ## The point `μ⁺` -/

/-- The normalizer `P(μ) = ∑ μ(x) max(0, ⟨x, m(μ)⟩)`. -/
def pW (μ : Realization (vrD D r h0)) : ℝ :=
  μ.1.sum fun x t => t * max 0 ⟪ED D x, meanR (ED D) μ⟫

/-- The weights of `μ⁺`. -/
def plusW (μ : Realization (vrD D r h0)) (x : D) : ℝ :=
  μ.1 x * max 0 ⟪ED D x, meanR (ED D) μ⟫ / pW μ

theorem exists_inner_pos {μ : Realization (vrD D r h0)} (hμ : meanR (ED D) μ ≠ 0) :
    ∃ x ∈ μ.1.support, 0 < ⟪ED D x, meanR (ED D) μ⟫ := by
  by_contra h
  push Not at h
  set m := meanR (ED D) μ with hm
  have hsum : m = ∑ x ∈ μ.1.support, μ.1 x • ED D x := rfl
  have h1 : ⟪m, m⟫ = ∑ x ∈ μ.1.support, μ.1 x * ⟪ED D x, m⟫ := by
    calc ⟪m, m⟫ = ⟪∑ x ∈ μ.1.support, μ.1 x • ED D x, m⟫ := by rw [← hsum]
      _ = _ := by rw [sum_inner]; simp only [inner_smul_left, RCLike.conj_to_real]
  have h2 : ⟪m, m⟫ ≤ 0 := by
    rw [h1]
    exact Finset.sum_nonpos fun x hx =>
      mul_nonpos_of_nonneg_of_nonpos (Realization.nonneg _ μ x) (h x hx)
  rw [real_inner_self_eq_norm_sq] at h2
  exact hμ (norm_eq_zero.1 (by nlinarith [norm_nonneg m]))

theorem pW_pos {μ : Realization (vrD D r h0)} (hμ : meanR (ED D) μ ≠ 0) : 0 < pW μ := by
  obtain ⟨x, hx, hpos⟩ := exists_inner_pos hμ
  rw [pW, Finsupp.sum]
  refine Finset.sum_pos' (fun y _ => mul_nonneg (Realization.nonneg _ μ y) (le_max_left _ _))
    ⟨x, hx, mul_pos (Realization.pos_of_mem_support _ μ hx) (lt_max_of_lt_right hpos)⟩

theorem plusW_nonneg (μ : Realization (vrD D r h0)) (hμ : meanR (ED D) μ ≠ 0) (x : D) :
    0 ≤ plusW μ x :=
  div_nonneg (mul_nonneg (Realization.nonneg _ μ x) (le_max_left _ _)) (pW_pos hμ).le

theorem plusW_ne_zero {μ : Realization (vrD D r h0)} {x : D} (h : plusW μ x ≠ 0) :
    x ∈ μ.1.support ∧ 0 < ⟪ED D x, meanR (ED D) μ⟫ := by
  have h' : μ.1 x * max 0 ⟪ED D x, meanR (ED D) μ⟫ ≠ 0 := fun h'' => h (by simp [plusW, h''])
  refine ⟨Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h'), ?_⟩
  have := right_ne_zero_of_mul h'
  by_contra hle
  push Not at hle
  exact this (max_eq_left hle)

theorem plusW_mem (μ : Realization (vrD D r h0)) :
    (μ.1.support.filter fun x => plusW μ x ≠ 0) ∈ vrD D r h0 ∨
      (μ.1.support.filter fun x => plusW μ x ≠ 0) = ∅ := by
  by_cases h : (μ.1.support.filter fun x => plusW μ x ≠ 0).Nonempty
  · exact Or.inl ((vrD D r h0).isRelLowerSet_faces (support_mem _ μ) |>.2
      (Finset.filter_subset _ _) h)
  · exact Or.inr (Finset.not_nonempty_iff_eq_empty.1 h)

theorem plusW_face {μ : Realization (vrD D r h0)} (hμ : meanR (ED D) μ ≠ 0) :
    (μ.1.support.filter fun x => plusW μ x ≠ 0) ∈ vrD D r h0 := by
  rcases plusW_mem μ with h | h
  · exact h
  · obtain ⟨x, hx, hpos⟩ := exists_inner_pos hμ
    have : x ∈ μ.1.support.filter fun x => plusW μ x ≠ 0 :=
      Finset.mem_filter.2 ⟨hx, div_ne_zero (mul_pos (Realization.pos_of_mem_support _ μ hx)
        (lt_max_of_lt_right hpos)).ne' (pW_pos hμ).ne'⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty x)

/-- **The point `μ⁺`.** -/
def plusPt (μ : Realization (vrD D r h0)) (hμ : μ ∈ vSet (ED D)) : Realization (vrD D r h0) :=
  finPt μ.1.support (plusW μ) (fun x _ => plusW_nonneg μ hμ x)
    (by
      have : ∑ x ∈ μ.1.support, plusW μ x = pW μ / pW μ := by
        simp only [plusW, ← Finset.sum_div]
        rfl
      rw [this, div_self (pW_pos hμ).ne'])
    (plusW_face hμ)

theorem plusPt_apply (μ : Realization (vrD D r h0)) (hμ : μ ∈ vSet (ED D)) (x : D) :
    (plusPt μ hμ).1 x = plusW μ x := by
  classical
  change finFs μ.1.support (plusW μ) x = _
  rw [finFs_apply]
  split_ifs with h
  · rfl
  · rw [plusW, Finsupp.notMem_support_iff.1 h, zero_mul, zero_div]

theorem support_plusPt (μ : Realization (vrD D r h0)) (hμ : μ ∈ vSet (ED D)) :
    (plusPt μ hμ).1.support = μ.1.support.filter fun x => plusW μ x ≠ 0 :=
  support_finFs _ _

theorem meanR_plusPt (μ : Realization (vrD D r h0)) (hμ : μ ∈ vSet (ED D)) :
    meanR (ED D) (plusPt μ hμ) = ∑ x ∈ μ.1.support, plusW μ x • ED D x :=
  meanR_finPt _ _ _ _ _ _

theorem inner_meanR_plusPt_pos (μ : Realization (vrD D r h0)) (hμ : μ ∈ vSet (ED D)) :
    0 < ⟪meanR (ED D) (plusPt μ hμ), meanR (ED D) μ⟫ := by
  rw [meanR_plusPt, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  have hterm : ∀ x ∈ μ.1.support,
      0 ≤ plusW μ x * ⟪ED D x, meanR (ED D) μ⟫ := fun x _ => by
    rcases le_or_gt ⟪ED D x, meanR (ED D) μ⟫ 0 with h | h
    · rw [plusW, max_eq_left h, mul_zero, zero_div, zero_mul]
    · exact mul_nonneg (plusW_nonneg μ hμ x) h.le
  obtain ⟨x, hx, hpos⟩ := exists_inner_pos hμ
  refine Finset.sum_pos' hterm ⟨x, hx, mul_pos ?_ hpos⟩
  exact div_pos (mul_pos (Realization.pos_of_mem_support _ μ hx) (lt_max_of_lt_right hpos))
    (pW_pos hμ)

/-! ## The two segments -/

variable (hrπ : π / 2 < r) {F : Finset D}
  (hF : ∀ y : SphM (n + 1), ∃ d ∈ F, cos (epsR r / 2) < ⟪Eg (d : GeoSphere n), (y : Eu (n + 1))⟫)
include hrπ hF

theorem face_plus_iPt (μ : vSet (K := vrD D r h0) (ED D)) :
    ∃ s ∈ vrD D r h0, (plusPt μ.1 μ.2).1.support ⊆ s ∧
      (iPt hrπ hF (h0 := h0) (hSMap μ)).1.support ⊆ s := by
  classical
  refine ⟨(plusPt μ.1 μ.2).1.support ∪ (iPt hrπ hF (h0 := h0) (hSMap μ)).1.support,
    ⟨?_, fun a ha b hb => ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [support_plusPt]
    exact ((plusW_face μ.2).1).mono Finset.subset_union_left
  set y : SphM (n + 1) := hSMap μ
  have hy : (y : Eu (n + 1)) = nrm (meanR (ED D) μ.1) := rfl
  have hplus : ∀ x ∈ (plusPt μ.1 μ.2).1.support, dist (x : GeoSphere n) (geoOf y) < π / 2 :=
    fun x hx => by
      rw [support_plusPt] at hx
      obtain ⟨-, hpos⟩ := plusW_ne_zero (Finset.mem_filter.1 hx).2
      refine dist_lt_pi_div_two_of_inner_pos ?_
      rw [Eg_geoOf, hy, nrm, inner_smul_right]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 μ.2)) hpos
  have hi : ∀ d ∈ (iPt hrπ hF (h0 := h0) y).1.support,
      dist (d : GeoSphere n) (geoOf y) < epsR r := fun d hd => by
    rw [iPt_val, support_finFs] at hd
    have h1 := (Finset.mem_filter.1 hd).2
    have hpos : 0 < phiW r (y : Eu (n + 1)) d := by
      rcases (phiW_nonneg (r := r) (y : Eu (n + 1)) d).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [iW, ← h, zero_div]) h1
    exact dist_lt_of_phiW_pos hrπ hpos
  have hμface : ∀ a ∈ (plusPt μ.1 μ.2).1.support, ∀ b ∈ (plusPt μ.1 μ.2).1.support,
      dist a b < r := fun a ha b hb => by
    rw [support_plusPt] at ha hb
    exact (support_mem _ μ.1).2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
  change dist (a : GeoSphere n) b < r
  have he := epsR_lt hrπ
  have he2 := two_epsR_lt hrπ
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  · exact hμface a ha b hb
  · have h1 := hplus a ha
    have h2 := hi b hb
    rw [dist_comm] at h2
    linarith [dist_triangle (a : GeoSphere n) (geoOf y) b]
  · have h1 := hi a ha
    have h2 := hplus b hb
    rw [dist_comm] at h2
    linarith [dist_triangle (a : GeoSphere n) (geoOf y) b]
  · have h1 := hi a ha
    have h2 := hi b hb
    rw [dist_comm] at h2
    linarith [dist_triangle (a : GeoSphere n) (geoOf y) b]

omit hrπ hF in
theorem face_self_plus (μ : vSet (K := vrD D r h0) (ED D)) :
    ∃ s ∈ vrD D r h0, μ.1.1.support ⊆ s ∧ (plusPt μ.1 μ.2).1.support ⊆ s :=
  ⟨μ.1.1.support, support_mem _ μ.1, subset_rfl, by
    rw [support_plusPt]; exact Finset.filter_subset _ _⟩

omit hrπ hF in
/-- The first segment `μ → μ⁺`. -/
def seg1 (q : I × vSet (K := vrD D r h0) (ED D)) : Realization (vrD D r h0) :=
  realizationSegment q.1 q.2.1 (plusPt q.2.1 q.2.2) (face_self_plus q.2)

/-- The second segment `μ⁺ → i(h(μ))`. -/
def seg2 (q : I × vSet (K := vrD D r h0) (ED D)) : Realization (vrD D r h0) :=
  realizationSegment q.1 (plusPt q.2.1 q.2.2) (iPt hrπ hF (h0 := h0) (hSMap q.2))
    (face_plus_iPt hrπ hF q.2)

omit hrπ hF in
theorem seg1_mem (q : I × vSet (K := vrD D r h0) (ED D)) : seg1 q ∈ vSet (ED D) := by
  intro h
  have hpos : 0 < ⟪meanR (ED D) (seg1 q), meanR (ED D) q.2.1⟫ := by
    rw [seg1, meanR_realizationSegment, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h1 := inner_meanR_plusPt_pos q.2.1 q.2.2
    have h2 : 0 < ⟪meanR (ED D) q.2.1, meanR (ED D) q.2.1⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 q.2.2) 2
    have := q.1.2.1
    have := q.1.2.2
    rcases eq_or_lt_of_le q.1.2.1 with h | h
    · rw [← h]; simpa using h2
    · nlinarith
  rw [h, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

theorem seg2_mem (q : I × vSet (K := vrD D r h0) (ED D)) : seg2 hrπ hF q ∈ vSet (ED D) := by
  intro h
  have hpos : 0 < ⟪meanR (ED D) (seg2 hrπ hF q), meanR (ED D) q.2.1⟫ := by
    rw [seg2, meanR_realizationSegment, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h1 := inner_meanR_plusPt_pos q.2.1 q.2.2
    have h2 : 0 < ⟪meanR (ED D) (iPt hrπ hF (h0 := h0) (hSMap q.2)), meanR (ED D) q.2.1⟫ := by
      have h3 := inner_meanR_iPt_pos hrπ hF (h0 := h0) (hSMap q.2)
      have h4 : meanR (ED D) q.2.1 = ‖meanR (ED D) q.2.1‖ • ((hSMap q.2 : SphM (n + 1)) :
          Eu (n + 1)) := by
        change _ = ‖meanR (ED D) q.2.1‖ • nrm (meanR (ED D) q.2.1)
        rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 q.2.2), one_smul]
      rw [h4, inner_smul_right]
      exact mul_pos (norm_pos_iff.2 q.2.2) h3
    have := q.1.2.1
    have := q.1.2.2
    rcases eq_or_lt_of_le q.1.2.1 with h | h
    · rw [← h]; simpa using h1
    · nlinarith
  rw [h, inner_zero_left] at hpos
  exact lt_irrefl _ hpos


/-! ## Continuity of the segments -/

omit hrπ hF in
theorem plusW_face_apply (τ : Face (vrD D r h0)) (x : StandardSimplex τ.1) (i : D) :
    plusW (faceInclusion _ τ x) i =
      x.1 i * max 0 ⟪ED D i, meanR (ED D) (faceInclusion _ τ x)⟫ /
        ∑ j : τ.1, x.1 j * max 0 ⟪ED D j, meanR (ED D) (faceInclusion _ τ x)⟫ := by
  rw [plusW, pW, sum_eq_face _ (support_faceInclusion τ x)
    (fun j t => t * max 0 ⟪ED D j, meanR (ED D) (faceInclusion _ τ x)⟫) fun _ => zero_mul _]
  simp only [faceInclusion_val]

omit hrπ hF in
theorem continuous_plusW_face (τ : Face (vrD D r h0)) (i : D) :
    Continuous fun x : (faceInclusion _ τ ⁻¹' vSet (ED D)) =>
      plusW (faceInclusion _ τ x.1) i := by
  have hm : Continuous fun x : (faceInclusion _ τ ⁻¹' vSet (ED D)) =>
      meanR (ED D) (faceInclusion _ τ x.1) := continuous_meanR_face τ continuous_subtype_val
  have hc : ∀ j : D, Continuous fun x : (faceInclusion _ τ ⁻¹' vSet (ED D)) =>
      x.1.1 j * max 0 ⟪ED D j, meanR (ED D) (faceInclusion _ τ x.1)⟫ := fun j =>
    ((continuous_ssCoord j).comp continuous_subtype_val).mul
      (continuous_const.max (continuous_const.inner hm))
  simp only [plusW_face_apply]
  refine (hc i).div (continuous_finsetSum _ fun j _ => hc j) fun x => ?_
  have := pW_pos (μ := faceInclusion _ τ x.1) x.2
  rw [pW, sum_eq_face _ (support_faceInclusion τ x.1)
    (fun j t => t * max 0 ⟪ED D j, meanR (ED D) (faceInclusion _ τ x.1)⟫)
    fun _ => zero_mul _] at this
  simp only [faceInclusion_val] at this
  exact this.ne'

omit hrπ hF in
theorem continuous_seg1 : Continuous (seg1 (D := D) (r := r) (h0 := h0)) := by
  refine (continuous_prod_subtype_iff_faceInclusion_of_isOpen isOpen_vSet).2 fun τ => ?_
  refine continuous_realization_of_support_subset τ.1 (fun q => ?_) fun i => ?_
  · refine support_realizationSegment_subset _ _ _ _ (support_faceInclusion τ q.2) ?_
    rw [support_plusPt]
    exact (Finset.filter_subset _ _).trans (support_faceInclusion τ q.2)
  · simp only [seg1, realizationSegment_apply, plusPt_apply]
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ?_).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_plusW_face τ i).comp continuous_snd))
    simp only [faceInclusion_val]
    exact (continuous_ssCoord i).comp (continuous_subtype_val.comp continuous_snd)

theorem continuous_seg2 : Continuous (seg2 hrπ hF (h0 := h0)) := by
  classical
  refine (continuous_prod_subtype_iff_faceInclusion_of_isOpen isOpen_vSet).2 fun τ => ?_
  refine continuous_realization_of_support_subset (τ.1 ∪ F) (fun q => ?_) fun i => ?_
  · refine support_realizationSegment_subset _ _ _ _ ?_ ?_
    · rw [support_plusPt]
      exact (Finset.filter_subset _ _).trans
        ((support_faceInclusion τ q.2).trans Finset.subset_union_left)
    · rw [iPt_val, support_finFs]
      exact (Finset.filter_subset _ _).trans Finset.subset_union_right
  · simp only [seg2, realizationSegment_apply, plusPt_apply]
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_plusW_face τ i).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul ?_)
    have hh : Continuous fun x : (faceInclusion _ τ ⁻¹' vSet (ED D)) =>
        hSMap (⟨faceInclusion _ τ x.1, x.2⟩ : vSet (K := vrD D r h0) (ED D)) :=
      hSMap.continuous.comp (((continuous_faceInclusion _ τ).comp
        continuous_subtype_val).subtype_mk _)
    have hi : Continuous fun y : SphM (n + 1) => (iPt hrπ hF (h0 := h0) y).1 i :=
      ((continuous_apply i).comp (continuous_realization_coe _)).comp (continuous_iPt hrπ hF)
    exact (hi.comp hh).comp continuous_snd

/-- The map `μ ↦ μ⁺` on `V`. -/
def plusMap : C(vSet (K := vrD D r h0) (ED D), vSet (K := vrD D r h0) (ED D)) :=
  ⟨fun μ => ⟨seg1 (1, μ), seg1_mem _⟩,
    (continuous_seg1.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- **The normalized mean `V → S^n` is a homotopy equivalence**, with inverse `i`. -/
def vEquivS : vSet (K := vrD D r h0) (ED D) ≃ₕ SphM (n + 1) where
  toFun := hSMap
  invFun := iMap hrπ hF
  left_inv := by
    have h1 : (ContinuousMap.id (vSet (K := vrD D r h0) (ED D))).Homotopic plusMap :=
      ⟨{ toFun := fun q => ⟨seg1 q, seg1_mem q⟩
         continuous_toFun := continuous_seg1.subtype_mk _
         map_zero_left := fun μ => Subtype.ext (realizationSegment_zero _ _ (face_self_plus μ))
         map_one_left := fun μ => rfl }⟩
    have h2 : (plusMap (D := D) (r := r) (h0 := h0)).Homotopic
        ((iMap hrπ hF).comp hSMap) :=
      ⟨{ toFun := fun q => ⟨seg2 hrπ hF q, seg2_mem hrπ hF q⟩
         continuous_toFun := (continuous_seg2 hrπ hF).subtype_mk _
         map_zero_left := fun μ => Subtype.ext
           ((realizationSegment_zero _ _ (face_plus_iPt hrπ hF μ)).trans
             (realizationSegment_one _ _ (face_self_plus μ)).symm)
         map_one_left := fun μ => Subtype.ext
           (realizationSegment_one _ _ (face_plus_iPt hrπ hF μ)) }⟩
    exact (h1.trans h2).symm
  right_inv := hSMap_iMap_homotopic hrπ hF

omit hF in
/-- **The normalized mean `h : V → S^n` is a homotopy equivalence** for `D` dense and
`r > π/2`. -/
theorem exists_homotopyEquiv_hSMap (hD : Dense D) :
    ∃ e : vSet (K := vrD D r h0) (ED D) ≃ₕ SphM (n + 1), e.toFun = hSMap := by
  obtain ⟨F, hF⟩ := exists_net hrπ hD
  exact ⟨vEquivS hrπ hF, rfl⟩

end SphericalRips.JoinDec
