module

public import Mathlib.Analysis.Complex.Basic
public import TopComb.Planar.PointMoves

@[expose] public section

/-!
# Stars in a plane domain

Let `C` be an open set in the plane and let `X i` be finitely many disjoint subsets of `C`, for
example short curves that lead from points of the boundary of `C` into `C`. If `C` stays connected
when all sets `X j` but one are removed, then a point `c` of `C` can be joined to all sets `X i` by
curves in `C` that are disjoint apart from `c`. After a homeomorphism of the plane that fixes all
points outside `C` these curves are segments (`TopComb.CyclicOrders.exists_star`).

**Proof.** One after the other, a point of `X i` is moved near `c` by a homeomorphism of the plane
that fixes all points outside `C`, the segments that were constructed before, and the other sets.
This is possible since `c` is a limit of every component of the domain without these segments
(`TopComb.CyclicOrders.mem_closure_connectedComponentIn`): along a segment one can walk to `c` on
both sides.
-/

noncomputable section

open Set Metric Topology Complex

namespace TopComb

namespace CyclicOrders

variable {ι : Type*}

/-! ### Segments from a point -/

theorem mem_segment_iff {c q z : ℂ} :
    z ∈ segment ℝ c q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = c + t * (q - c) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, ht.2, by simp⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by simp⟩

theorem isCompact_segment (c q : ℂ) : IsCompact (segment ℝ c q) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- A point `c + t * (q - c)` with `t ≥ 0` and distance at most `‖q - c‖` from `c` is on the
segment from `c` to `q`. -/
theorem add_mul_mem_segment {c q : ℂ} {t : ℝ} (h0 : 0 ≤ t) (hq : q ≠ c)
    (h : ‖(t : ℂ) * (q - c)‖ ≤ ‖q - c‖) : c + t * (q - c) ∈ segment ℝ c q := by
  refine mem_segment_iff.2 ⟨t, h0, ?_, rfl⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 (sub_ne_zero.2 hq))

/-- If two segments from `c` have only `c` in common, then no end is on the ray of the other. -/
theorem ne_pos_mul {c q q' : ℂ} (hq : q ≠ c) (hq' : q' ≠ c)
    (hd : ∀ z ∈ segment ℝ c q, z ∈ segment ℝ c q' → z = c) {t : ℝ} (ht : 0 < t) :
    q' - c ≠ t * (q - c) := by
  intro h
  rcases le_total t 1 with h1 | h1
  · refine hq' (hd q' (mem_segment_iff.2 ⟨t, ht.le, h1, ?_⟩) (right_mem_segment ℝ _ _))
    rw [← h, add_sub_cancel]
  · refine hq (hd q (right_mem_segment ℝ _ _) (mem_segment_iff.2 ⟨t⁻¹, by positivity,
      inv_le_one_of_one_le₀ h1, ?_⟩))
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [h, ofReal_inv, inv_mul_cancel_left₀ this, add_sub_cancel]

/-- The point `c` together with the segments from `c` to the points `q i`, `i ∈ s`. -/
def spokes (c : ℂ) (q : ι → ℂ) (s : Finset ι) : Set ℂ := {c} ∪ ⋃ i ∈ s, segment ℝ c (q i)

theorem mem_spokes {c z : ℂ} {q : ι → ℂ} {s : Finset ι} :
    z ∈ spokes c q s ↔ z = c ∨ ∃ i ∈ s, z ∈ segment ℝ c (q i) := by
  simp [spokes]

theorem isClosed_spokes (c : ℂ) (q : ι → ℂ) (s : Finset ι) : IsClosed (spokes c q s) :=
  isClosed_singleton.union (isClosed_biUnion_finset fun i _ => (isCompact_segment c (q i)).isClosed)

/-! ### Reaching the centre -/

section Reach

variable {O : Set ℂ} {c : ℂ} {q : ι → ℂ} {s : Finset ι}

/-- The points outside the spokes from whose component the centre is reached. -/
private def reach (O : Set ℂ) (c : ℂ) (q : ι → ℂ) (s : Finset ι) : Set ℂ :=
  {x ∈ O \ spokes c q s | c ∈ closure (connectedComponentIn (O \ spokes c q s) x)}

private theorem subset_reach {T : Set ℂ} (hT : IsPreconnected T) (hTO : T ⊆ O \ spokes c q s)
    (hc : c ∈ closure T) : T ⊆ reach O c q s := fun _ hx =>
  ⟨hTO hx, closure_mono (hT.subset_connectedComponentIn hx hTO) hc⟩

/-- The sectors on both sides of a spoke. -/
private theorem exists_sector (hO : IsOpen O) (hq : ∀ i ∈ s, q i ≠ c)
    (hqO : ∀ i ∈ s, ∀ z ∈ segment ℝ c (q i), z ≠ q i → z ∈ O)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ segment ℝ c (q i), z ∈ segment ℝ c (q j) → z = c)
    {i : ι} (hi : i ∈ s) {r : ℝ} (hr : r < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ r → ζ.im ≠ 0 → |ζ.im| < κ * ζ.re →
      c + ζ * (q i - c) ∈ O \ spokes c q s := by
  have hv : q i - c ≠ 0 := sub_ne_zero.2 (hq i hi)
  -- the points near the spoke are in `O`
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Icc 0 r, c + ((x : ℂ) + t * I) * (q i - c) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hcont : Continuous fun p : ℝ × ℝ => c + ((p.2 : ℂ) + p.1 * I) * (q i - c) := by fun_prop
    refine (hcont.tendsto (0, x)).eventually (hO.mem_nhds ?_)
    simp only [ofReal_zero, zero_mul, add_zero]
    refine hqO i hi _ (mem_segment_iff.2 ⟨x, hx.1, hx.2.trans hr.le, rfl⟩) fun h => ?_
    have h2 : (x : ℂ) * (q i - c) = 1 * (q i - c) := by
      rw [one_mul, eq_sub_iff_add_eq']; exact h
    have h3 : x = 1 := by exact_mod_cast mul_right_cancel₀ hv h2
    linarith [hx.2]
  -- the other spokes have other directions
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ s, j ≠ i → 0 < ((q j - c) / (q i - c)).re →
      t * ((q j - c) / (q i - c)).re < |((q j - c) / (q i - c)).im| := by
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
    by_cases hre : 0 < ((q j - c) / (q i - c)).re
    · have him : 0 < |((q j - c) / (q i - c)).im| := by
        refine abs_pos.2 fun h => ?_
        refine ne_pos_mul (hq i hi) (hq j hj) (hd i hi j hj (Ne.symm hji)) hre ?_
        rw [show (((q j - c) / (q i - c)).re : ℂ) = (q j - c) / (q i - c) from
          Complex.ext rfl (by simp [h]), div_mul_cancel₀ _ hv]
      have hcont : Continuous fun t : ℝ => t * ((q j - c) / (q i - c)).re := by fun_prop
      have := (hcont.tendsto 0).eventually_lt_const
        (u := |((q j - c) / (q i - c)).im|) (by rwa [zero_mul])
      exact this.mono fun t ht _ _ => ht
    · exact Filter.Eventually.of_forall fun _ _ h => (hre h).elim
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε / 2, by positivity, fun ζ h4 h5 h6 h7 => ⟨?_, ?_⟩⟩
  · have h8 := (h3 (y := ζ.im) (by
      rw [Real.dist_eq, sub_zero]; nlinarith)).1 ζ.re ⟨h4.le, h5⟩
    rwa [re_add_im] at h8
  · rw [mem_spokes]
    rintro (h | ⟨j, hj, h⟩)
    · rw [add_eq_left, mul_eq_zero, or_iff_left hv] at h
      exact h6 (by rw [h, zero_im])
    · obtain ⟨t, ht0, -, ht⟩ := mem_segment_iff.1 h
      have h8 : ζ = t * ((q j - c) / (q i - c)) := by
        rw [← mul_div_assoc, eq_div_iff hv]
        exact add_left_cancel ht
      by_cases hji : j = i
      · subst hji
        rw [div_self hv, mul_one] at h8
        exact h6 (by rw [h8, ofReal_im])
      · have hre : ζ.re = t * ((q j - c) / (q i - c)).re := by
          conv_lhs => rw [h8, re_ofReal_mul]
        have him : ζ.im = t * ((q j - c) / (q i - c)).im := by
          conv_lhs => rw [h8, im_ofReal_mul]
        have ht0 : 0 < t := by
          refine lt_of_le_of_ne ht0 fun h => ?_
          rw [← h, zero_mul] at hre
          linarith
        have h9 : 0 < ((q j - c) / (q i - c)).re := pos_of_mul_pos_right (hre ▸ h4) ht0.le
        have h10 := (h3 (y := ε / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)).2 j hj hji h9
        rw [him, hre, abs_mul, abs_of_pos ht0] at h7
        nlinarith

/-- **The centre is reached from everywhere.** Let `O` be a connected open set that contains `c` and
the segments from `c` to the points `q i`, `i ∈ s`, without the end `q i`, and let these segments be
disjoint apart from `c`. Then the centre `c` is a limit of every component of `O` without the
segments. -/
theorem mem_closure_connectedComponentIn (hO : IsOpen O) (hOc : IsPreconnected O) (hcO : c ∈ O)
    (hq : ∀ i ∈ s, q i ≠ c) (hqO : ∀ i ∈ s, ∀ z ∈ segment ℝ c (q i), z ∈ O ↔ z ≠ q i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ segment ℝ c (q i), z ∈ segment ℝ c (q j) → z = c)
    {x : ℂ} (hx : x ∈ O \ spokes c q s) :
    c ∈ closure (connectedComponentIn (O \ spokes c q s) x) := by
  have hO' : IsOpen (O \ spokes c q s) := hO.sdiff (isClosed_spokes c q s)
  have hcS : c ∈ spokes c q s := mem_spokes.2 (Or.inl rfl)
  by_contra hxc
  -- the points from which the centre is not reached
  have hB : IsOpen ((O \ spokes c q s) \ reach O c q s) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    refine Filter.mem_of_superset
      (hO'.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ?_
    refine ⟨connectedComponentIn_subset _ _ hz, fun h => hy.2 ⟨hy.1, ?_⟩⟩
    rw [connectedComponentIn_eq hz]
    exact h.2
  have hG : IsOpen (reach O c q s ∪ (O ∩ spokes c q s)) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with hy | ⟨hyO, hy⟩
    · refine Filter.mem_of_superset
        (hO'.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ?_
      refine Or.inl ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [← connectedComponentIn_eq hz]
      exact hy.2
    by_cases hyc : y = c
    · -- a ball around the centre
      subst hyc
      have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ball y r ⊆ O ∧ ∀ i ∈ s, r < ‖q i - y‖ := by
        refine Filter.Eventually.and ?_ ((Filter.eventually_all_finset s).2 fun i hi =>
          nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 (hq i hi)))))
        obtain ⟨r, hr, h⟩ := isOpen_iff.1 hO y hyO
        filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
        exact (ball_subset_ball hr'.2.le).trans h
      obtain ⟨r, ⟨hrO, hrq⟩, hr⟩ := (h1.and self_mem_nhdsWithin).exists
      refine Filter.mem_of_superset (ball_mem_nhds y hr) fun z hz => ?_
      by_cases hzS : z ∈ spokes y q s
      · exact Or.inr ⟨hrO hz, hzS⟩
      have hzy : z ≠ y := fun h => hzS (h ▸ hcS)
      left
      refine subset_reach (T := (fun t : ℝ => y + t * (z - y)) '' Ioc 0 1)
        (isPreconnected_Ioc.image _ (by fun_prop)) ?_ ?_ ⟨1, by simp, by simp⟩
      · rintro _ ⟨t, ht, rfl⟩
        have hn : ‖(t : ℂ) * (z - y)‖ ≤ ‖z - y‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        have hzr : ‖z - y‖ < r := by rwa [← dist_eq_norm]
        refine ⟨hrO (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith), ?_⟩
        rw [mem_spokes]
        rintro (h | ⟨i, hi, h⟩)
        · rw [add_eq_left, mul_eq_zero, sub_eq_zero, or_iff_left hzy] at h
          exact ht.1.ne' (by exact_mod_cast h)
        · obtain ⟨u, hu0, -, hu⟩ := mem_segment_iff.1 h
          have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
          have h2 : z = y + ((u / t : ℝ) : ℂ) * (q i - y) := by
            rw [ofReal_div, div_mul_eq_mul_div, ← add_left_cancel hu, mul_div_cancel_left₀ _ ht',
              add_sub_cancel]
          refine hzS (mem_spokes.2 (Or.inr ⟨i, hi, h2 ▸ add_mul_mem_segment (div_nonneg hu0 ht.1.le)
            (hq i hi) ?_⟩))
          rw [← add_sub_cancel_left y (_ * _), ← h2]
          exact (hzr.trans (hrq i hi)).le
      · refine mem_closure_image (f := fun t : ℝ => y + t * (z - y)) (x := (0 : ℝ))
          (by fun_prop) ?_ |> fun h => by simpa using h
        rw [closure_Ioc zero_ne_one]
        simp
    · -- a point of a spoke
      obtain ⟨i, hi, hyi⟩ := (mem_spokes.1 hy).resolve_left hyc
      obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff.1 hyi
      have hv : q i - c ≠ 0 := sub_ne_zero.2 (hq i hi)
      have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h => hyc (by simp [← h])
      have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h =>
        (hqO i hi _ hyi).1 hyO (by rw [h, ofReal_one, one_mul, add_sub_cancel])
      obtain ⟨κ, hκ, hsec⟩ := exists_sector hO hq (fun i hi z hz => (hqO i hi z hz).2) hd hi
        (r := (t + 1) / 2) (by linarith)
      -- the sector `0 < σ * im ζ < κ * re ζ`
      have hT (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {ζ : ℂ} (h1 : 0 < ζ.re) (h2 : ζ.re < (t + 1) / 2)
          (h3 : 0 < σ * ζ.im) (h4 : σ * ζ.im < κ * ζ.re) :
          c + ζ * (q i - c) ∈ reach O c q s := by
        let T : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < (t + 1) / 2 ∧ 0 < σ * ζ.im ∧ σ * ζ.im < κ * ζ.re}
        have hTc : Convex ℝ T := by
          intro x hx y hy a b ha hb hab
          obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
          obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
          have hab' : b = 1 - a := by linarith
          subst hab'
          have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < a * u + (1 - a) * v := by
            rcases ha.eq_or_lt with rfl | ha
            · simpa using hv
            · nlinarith [mul_pos ha hu, mul_nonneg hb hv.le]
          simp only [T, mem_ofPred_eq, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
          have k2 := key (sub_pos.2 hx2) (sub_pos.2 hy2)
          have k3 := key hx3 hy3
          have k4 := key (sub_pos.2 hx4) (sub_pos.2 hy4)
          exact ⟨key hx1 hy1, by linarith, by linarith, by linarith⟩
        refine subset_reach (T := (fun ζ : ℂ => c + ζ * (q i - c)) '' T)
          (hTc.isPreconnected.image _ (by fun_prop)) ?_ ?_ ⟨ζ, ⟨h1, h2, h3, h4⟩, rfl⟩
        · rintro _ ⟨ζ, ⟨h1, h2, h3, h4⟩, rfl⟩
          refine hsec ζ h1 h2.le (fun h => by simp [h] at h3) ?_
          rcases hσ with rfl | rfl
          · rw [one_mul] at h3 h4
            rwa [abs_of_pos h3]
          · rw [abs_of_neg (by linarith)]
            linarith
        · have h5 : (0 : ℂ) ∈ closure T := by
            refine mem_closure_of_tendsto (f := fun u : ℝ => (u : ℂ) * ζ) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
            · have : Continuous fun u : ℝ => (u : ℂ) * ζ := by fun_prop
              simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
              simp only [T, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul]
              have k1 := mul_pos hu.1 h1
              have k3 := mul_pos hu.1 h3
              have k4 := mul_pos hu.1 (sub_pos.2 h4)
              exact ⟨k1, by nlinarith [hu.2], by linarith, by linarith⟩
          simpa using mem_closure_image (f := fun ζ : ℂ => c + ζ * (q i - c)) (by fun_prop) h5
      have hcont : Continuous fun z : ℂ => (z - c) / (q i - c) := by fun_prop
      have hN : IsOpen {z : ℂ | 0 < ((z - c) / (q i - c)).re ∧
          ((z - c) / (q i - c)).re < (t + 1) / 2 ∧
          |((z - c) / (q i - c)).im| < κ * ((z - c) / (q i - c)).re} :=
        (isOpen_lt continuous_const (continuous_re.comp hcont)).inter
          ((isOpen_lt (continuous_re.comp hcont) continuous_const).inter
            (isOpen_lt (continuous_im.comp hcont).abs
              (continuous_const.mul (continuous_re.comp hcont))))
      refine Filter.mem_of_superset (hN.mem_nhds ?_) ?_
      · simp only [mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hv, ofReal_re,
          ofReal_im, abs_zero]
        exact ⟨ht0', by linarith, by positivity⟩
      · rintro z ⟨h1, h2, h3⟩
        have hz : c + (z - c) / (q i - c) * (q i - c) = z := by
          rw [div_mul_cancel₀ _ hv, add_sub_cancel]
        rcases lt_trichotomy ((z - c) / (q i - c)).im 0 with h | h | h
        · left
          rw [← hz]
          rw [abs_of_neg h] at h3
          exact hT (-1) (Or.inr rfl) h1 h2 (by linarith) (by linarith)
        · right
          have h4 : z = c + (((z - c) / (q i - c)).re : ℂ) * (q i - c) := by
            conv_lhs => rw [← hz]
            congr 2
            exact Complex.ext rfl (by simp [h])
          have h5 : z ∈ segment ℝ c (q i) := mem_segment_iff.2 ⟨_, h1.le, by linarith, h4⟩
          refine ⟨(hqO i hi z h5).2 fun h6 => ?_, mem_spokes.2 (Or.inr ⟨i, hi, h5⟩)⟩
          rw [h6, div_self hv, one_re] at h2
          linarith
        · left
          rw [← hz]
          rw [abs_of_pos h] at h3
          exact hT 1 (Or.inl rfl) h1 h2 (by linarith) (by linarith)
  have h1 : O ⊆ (O \ spokes c q s) \ reach O c q s := by
    refine hOc.subset_left_of_subset_union hB hG ?_ (fun y hy => ?_) ⟨x, hx.1, hx, fun h => hxc h.2⟩
    · rw [disjoint_left]
      rintro y hy (h | h)
      exacts [hy.2 h, hy.1.2 h.2]
    · by_cases hyS : y ∈ spokes c q s
      · exact Or.inr (Or.inr ⟨hy, hyS⟩)
      · by_cases hyr : y ∈ reach O c q s
        exacts [Or.inr (Or.inl hyr), Or.inl ⟨⟨hy, hyS⟩, hyr⟩]
  exact (h1 hcO).1.2 hcS

end Reach

/-! ### The star -/

variable [Fintype ι] {C : Set ℂ} {X : ι → Set ℂ} {c : ℂ}

/-- **A star in a plane domain.** Let `C` be open, let the sets `X i ⊆ C` be disjoint and closed in
`C`, let `C` without all but one of the sets be connected, and let `c` be a further point of `C`.
Then there is a homeomorphism `h` of the plane that fixes all points outside `C` and points `q i` of
the sets `h '' X i` such that the segments from `c` to the points `q i` lie in `C`, have only `c` in
common, and meet the sets `h '' X j` only in the points `q i`. -/
theorem exists_star [DecidableEq ι] (hC : IsOpen C) (hXC : ∀ i, X i ⊆ C)
    (hne : ∀ i, (X i).Nonempty) (hX : ∀ i, IsClosed (X i ∪ Cᶜ))
    (hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hconn : ∀ k, IsPreconnected (C \ ⋃ j ∈ Finset.univ.erase k, X j)) (hc : c ∈ C)
    (hcX : ∀ i, c ∉ X i) (s : Finset ι) :
    ∃ (h : ℂ ≃ₜ ℂ) (q : ι → ℂ), (∀ z ∉ C, h z = z) ∧ (∀ i, c ∉ h '' X i) ∧
      (∀ i ∈ s, segment ℝ c (q i) ⊆ C ∧ q i ∈ h '' X i ∧
        ∀ z ∈ segment ℝ c (q i), ∀ j, z ∈ h '' X j → j = i ∧ z = q i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ segment ℝ c (q i), z ∈ segment ℝ c (q j) → z = c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, fun _ => c, fun _ _ => rfl, by simpa using hcX, by simp,
      by simp⟩
  | insert k s hk ih =>
    obtain ⟨h, q, hfix, hch, hq, hd⟩ := ih
    have himC : h '' C = C := by
      have key (g : ℂ ≃ₜ ℂ) (hg : ∀ z ∉ C, g z = z) {z : ℂ} (hz : g z ∈ C) : z ∈ C := by
        by_contra hz'
        exact hz' (hg z hz' ▸ hz)
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine key h.symm (fun z hz => ?_) (by rwa [h.symm_apply_apply])
        rw [Homeomorph.symm_apply_eq, hfix z hz]
      · intro hz
        exact ⟨h.symm z, key h hfix (by rwa [h.apply_symm_apply]), h.apply_symm_apply z⟩
    have hhC (i : ι) : h '' X i ⊆ C := himC ▸ image_mono (hXC i)
    -- the domain without the other sets
    set O : Set ℂ := C \ ⋃ j ∈ Finset.univ.erase k, h '' X j with hOdef
    have hOim : O = h '' (C \ ⋃ j ∈ Finset.univ.erase k, X j) := by
      rw [image_sdiff h.injective, himC, image_iUnion₂]
    have hOo : IsOpen O := by
      rw [hOim, h.isOpen_image]
      have h1 : C \ ⋃ j ∈ Finset.univ.erase k, X j =
          C ∩ ⋂ j ∈ Finset.univ.erase k, (X j ∪ Cᶜ)ᶜ := by
        ext z
        simp only [mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_iInter, mem_compl_iff,
          mem_union, not_or, not_not]
        exact ⟨fun h => ⟨h.1, fun j hj => ⟨h.2 j hj, h.1⟩⟩,
          fun h => ⟨h.1, fun j hj => (h.2 j hj).1⟩⟩
      rw [h1]
      exact hC.inter (isOpen_biInter_finset fun j _ => (hX j).isOpen_compl)
    have hOc : IsPreconnected O := hOim ▸ (hconn k).image _ h.continuous.continuousOn
    have hmemO {z : ℂ} : z ∈ O ↔ z ∈ C ∧ ∀ j ≠ k, z ∉ h '' X j := by
      simp [hOdef]
    have hcO : c ∈ O := hmemO.2 ⟨hc, fun j _ => hch j⟩
    have hqc : ∀ i ∈ s, q i ≠ c := fun i hi h' => hch i (h' ▸ (hq i hi).2.1)
    -- a point of the image of `X k`
    obtain ⟨x, hx⟩ := hne k
    have hxO : h x ∈ O := hmemO.2 ⟨hhC k ⟨x, hx, rfl⟩, fun j hj => by
      rintro ⟨y, hy, hyx⟩
      exact disjoint_left.1 (hXd j k hj) hy (h.injective hyx ▸ hx)⟩
    have hkS : ∀ z ∈ h '' X k, z ∉ spokes c q s := by
      intro z hz hzS
      rcases mem_spokes.1 hzS with rfl | ⟨i, hi, hzi⟩
      · exact hch k hz
      · exact hk (((hq i hi).2.2 z hzi k hz).1 ▸ hi)
    have hxS : h x ∈ O \ spokes c q s := ⟨hxO, hkS _ ⟨x, hx, rfl⟩⟩
    have hcl := mem_closure_connectedComponentIn hOo hOc hcO hqc (fun i hi z hz => by
      rw [hmemO]
      constructor
      · rintro ⟨-, h2⟩ rfl
        exact h2 i (fun h => hk (h ▸ hi)) (hq i hi).2.1
      · exact fun h1 => ⟨(hq i hi).1 hz, fun j _ h2 => h1 ((hq i hi).2.2 z hz j h2).2⟩) hd hxS
    -- a point near the centre
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ball c r ⊆ O ∧ ∀ i ∈ s, r < ‖q i - c‖ := by
      refine Filter.Eventually.and ?_ ((Filter.eventually_all_finset s).2 fun i hi =>
        nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 (hqc i hi)))))
      obtain ⟨r, hr, h⟩ := isOpen_iff.1 hOo c hcO
      filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
      exact (ball_subset_ball hr'.2.le).trans h
    obtain ⟨r, ⟨hrO, hrq⟩, hr⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨p, hp, hpr⟩ := mem_closure_iff.1 hcl r hr
    rw [dist_comm] at hpr
    have hpS := connectedComponentIn_subset _ _ hp
    obtain ⟨f, hf, hfp⟩ := exists_homeomorph_eq_of_isPreconnected
      (hOo.sdiff (isClosed_spokes c q s)).connectedComponentIn isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hxS) hp
    have hfix' {z : ℂ} (hz : z ∉ O \ spokes c q s) (A : Set ℂ) : z ∈ (h.trans f) '' A ↔
        z ∈ h '' A := by
      have hz' : f z = z := hf z fun h => hz (connectedComponentIn_subset _ _ h)
      rw [show ((h.trans f : ℂ ≃ₜ ℂ) : ℂ → ℂ) = f ∘ h from rfl, image_comp]
      conv_lhs => rw [← hz']
      exact f.injective.mem_set_image
    have hfO {j : ι} (hj : j ≠ k) : (h.trans f) '' X j = h '' X j := by
      rw [show ((h.trans f : ℂ ≃ₜ ℂ) : ℂ → ℂ) = f ∘ h from rfl, image_comp]
      refine (image_congr fun z hz => ?_).trans (image_id _)
      exact hf z fun h' => (hmemO.1 (connectedComponentIn_subset _ _ h').1).2 j hj hz
    have hballseg : segment ℝ c p ⊆ ball c r :=
      (convex_ball c r).segment_subset (mem_ball_self hr) hpr
    have hsegC : segment ℝ c p ⊆ C := (hballseg.trans hrO).trans sdiff_subset
    -- the point of the image of `X k` on the segment that is nearest to the centre
    let g : ℝ → ℂ := fun t => c + t * (p - c)
    have hg : Continuous g := by fun_prop
    have hgseg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ segment ℝ c p :=
      mem_segment_iff.2 ⟨t, ht.1, ht.2, rfl⟩
    have hT : IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ g t ∈ (h.trans f) '' X k} := by
      have h2 : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ g t ∈ (h.trans f) '' X k} =
          Icc 0 1 ∩ g ⁻¹' ((h.trans f) '' (X k ∪ Cᶜ)) := by
        ext t
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, image_union, mem_union]
        refine and_congr_right fun ht => ⟨Or.inl, fun h2 => h2.resolve_right ?_⟩
        rintro ⟨y, hy, hyt⟩
        have h3 : (h.trans f) y = y := by
          rw [Homeomorph.trans_apply, hfix y hy]
          exact hf y fun h' => hy (hmemO.1 (connectedComponentIn_subset _ _ h').1).1
        exact hy (h3 ▸ hyt ▸ hsegC (hgseg ht))
      rw [h2]
      exact isCompact_Icc.inter_right (((h.trans f).isClosed_image.2 (hX k)).preimage hg)
    obtain ⟨t, ⟨ht, htX⟩, htmin⟩ := hT.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, x, hx, by
      simp [g, hfp]⟩
    have hsub : segment ℝ c (g t) ⊆ segment ℝ c p :=
      (convex_segment c p).segment_subset (left_mem_segment ℝ _ _) (hgseg ht)
    refine ⟨h.trans f, Function.update q k (g t), fun z hz => ?_, fun i => ?_, ?_, ?_⟩
    · rw [Homeomorph.trans_apply, hfix z hz]
      exact hf z fun h' => hz (hmemO.1 (connectedComponentIn_subset _ _ h').1).1
    · rw [hfix' fun h' => h'.2 (mem_spokes.2 (Or.inl rfl))]
      exact hch i
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        refine ⟨hsub.trans hsegC, htX, fun z hz j hj => ?_⟩
        by_cases hji : j = i
        · refine ⟨hji, ?_⟩
          subst hji
          obtain ⟨u, hu0, hu1, rfl⟩ := mem_segment_iff.1 hz
          have h2 : c + u * (g t - c) = g (u * t) := by simp only [g]; push_cast; ring
          rw [h2] at hj ⊢
          have h3 : u * t ≤ t := mul_le_of_le_one_left ht.1 hu1
          exact congrArg g (le_antisymm h3
            (htmin ⟨⟨mul_nonneg hu0 ht.1, h3.trans ht.2⟩, hj⟩))
        · rw [hfO hji] at hj
          exact ((hmemO.1 (hrO (hballseg (hsub hz)))).2 j hji hj).elim
      · have hik : i ≠ k := fun h => hk (h ▸ hi)
        rw [Function.update_of_ne hik]
        refine ⟨(hq i hi).1, by rw [hfO hik]; exact (hq i hi).2.1, fun z hz j hj => ?_⟩
        rw [hfix' fun h' => h'.2 (mem_spokes.2 (Or.inr ⟨i, hi, hz⟩))] at hj
        exact (hq i hi).2.2 z hz j hj
    · -- the segment for `k` and another segment
      have key : ∀ i ∈ s, ∀ z ∈ segment ℝ c (g t), z ∈ segment ℝ c (q i) → z = c := by
        intro i hi z hz hz'
        by_contra hzc
        obtain ⟨u, hu0, -, hu⟩ := mem_segment_iff.1 (hsub hz)
        obtain ⟨v, hv0, -, hv⟩ := mem_segment_iff.1 hz'
        have hu0' : (u : ℂ) ≠ 0 := by
          rintro h'
          rw [h', zero_mul, add_zero] at hu
          exact hzc hu
        have h2 : p = c + ((v / u : ℝ) : ℂ) * (q i - c) := by
          rw [ofReal_div, div_mul_eq_mul_div, ← add_left_cancel (hu.symm.trans hv),
            mul_div_cancel_left₀ _ hu0', add_sub_cancel]
        refine hpS.2 (mem_spokes.2 (Or.inr ⟨i, hi, h2 ▸ add_mul_mem_segment (div_nonneg hv0 hu0)
          (hqc i hi) ?_⟩))
        rw [← add_sub_cancel_left c (_ * _), ← h2, ← dist_eq_norm]
        exact (hpr.trans (hrq i hi)).le
      intro i hi j hj hij z hz hz'
      rw [Finset.mem_insert] at hi hj
      by_cases hik : i = k <;> by_cases hjk : j = k
      · exact (hij (hik.trans hjk.symm)).elim
      · rw [hik, Function.update_self] at hz
        rw [Function.update_of_ne hjk] at hz'
        exact key j (hj.resolve_left hjk) z hz hz'
      · rw [hjk, Function.update_self] at hz'
        rw [Function.update_of_ne hik] at hz
        exact key i (hi.resolve_left hik) z hz' hz
      · rw [Function.update_of_ne hik] at hz
        rw [Function.update_of_ne hjk] at hz'
        exact hd i (hi.resolve_left hik) j (hj.resolve_left hjk) hij z hz hz'

end CyclicOrders

end TopComb
