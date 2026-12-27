module

public import TopComb.LowerEnvelopes.PolygonFamilies
public import TopComb.LowerEnvelopes.SegmentLevels

/-!
# Sections of polygons in space with vertical planes

A vertical plane meets the polygons of a family in segments. They are described as a family
of segments over a line in the horizontal plane. Close to a point that lies on no wall the segments
have no ends. Coordinates are introduced for the parallels of a given line.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily.planeSection`: the segments in a vertical plane.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.mem_dom_planeSection`,
  `TopComb.LowerEnvelopes.PolygonFamily.val_planeSection`: the intervals and the functions of the
  segments.
* `TopComb.LowerEnvelopes.PolygonFamily.exists_line_coordinates`: coordinates for the parallels of a
  line.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes.PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι}

theorem f_sub_smul (F : PolygonFamily ι κ) (i : ι) (x u : ℝ × ℝ) (s : ℝ) :
    F.f i (x - s • u) = F.f i x - s * F.slope i u := by
  rw [sub_eq_add_neg, F.f_add, map_neg, map_smul, smul_eq_mul, sub_eq_add_neg]

theorem wall_add (F : PolygonFamily ι κ) (i : ι) (e : κ) (x v : ℝ × ℝ) :
    F.wall i e (x + v) = F.wall i e x + (F.wall i e).linear v := by
  rw [add_comm x v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add]
  exact add_comm _ _

theorem wall_sub_smul (F : PolygonFamily ι κ) (i : ι) (e : κ) (x u : ℝ × ℝ) (s : ℝ) :
    F.wall i e (x - s • u) = F.wall i e x - s * (F.wall i e).linear u := by
  rw [sub_eq_add_neg, F.wall_add, map_neg, map_smul, smul_eq_mul, sub_eq_add_neg]

/-! ### Vertical planes -/

/-- **The segments in a vertical plane**: the intersections of the polygons in `S` with the vertical
plane above the line `{q + t w}`, as segments over the `t`-axis. -/
noncomputable def planeSection (F : PolygonFamily ι κ) (S : Finset ι) (q w : ℝ × ℝ) :
    SegmentFamily S where
  a i := F.slope i w
  b i := F.f i q
  l i := open scoped Classical in
    if {t : ℝ | q + t • w ∈ F.dom i}.Nonempty then sInf {t : ℝ | q + t • w ∈ F.dom i} else 1
  r i := open scoped Classical in
    if {t : ℝ | q + t • w ∈ F.dom i}.Nonempty then sSup {t : ℝ | q + t • w ∈ F.dom i} else 0

@[simp]
theorem val_planeSection (q w : ℝ × ℝ) (i : S) (t : ℝ) :
    (F.planeSection S q w).val i t = F.f i (q + t • w) := by
  rw [F.f_add, map_smul, smul_eq_mul]
  simp only [SegmentFamily.val, planeSection]
  ring

theorem continuous_wall (F : PolygonFamily ι κ) (i : ι) (e : κ) : Continuous (F.wall i e) :=
  (F.wall i e).continuous_of_finiteDimensional

theorem continuous_f (F : PolygonFamily ι κ) (i : ι) : Continuous (F.f i) :=
  (F.f i).continuous_of_finiteDimensional

theorem mem_dom_planeSection {q w : ℝ × ℝ} (hw : w ≠ 0) (i : S) (t : ℝ) :
    t ∈ (F.planeSection S q w).dom i ↔ q + t • w ∈ F.dom i := by
  set D : Set ℝ := {t : ℝ | q + t • w ∈ F.dom i} with hD
  have hDe : D = ⋂ e, {t : ℝ | 0 ≤ F.wall i e (q + t • w)} := by
    ext t
    simp [hD, dom]
  have hc : Continuous fun t : ℝ => q + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hclosed : IsClosed D := by
    rw [hDe]
    exact isClosed_iInter fun e => isClosed_le continuous_const ((F.continuous_wall i e).comp hc)
  have hbdd : Bornology.IsBounded D := by
    obtain ⟨R, hR⟩ := (F.isBounded_dom i).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨(R + ‖q‖) / ‖w‖, fun t ht => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hw), ← norm_smul]
    have h1 := hR _ ht
    have h2 : t • w = (q + t • w) - q := by simp
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have hconv : D.OrdConnected := by
    refine ⟨fun a ha b hb c hc e => ?_⟩
    have h1 := ha e
    have h2 := hb e
    rw [F.wall_add, map_smul, smul_eq_mul] at h1 h2 ⊢
    obtain ⟨h3, h4⟩ := hc
    rcases le_total 0 ((F.wall i e).linear w) with h | h <;> nlinarith
  change t ∈ Set.Icc _ _ ↔ t ∈ D
  simp only [planeSection]
  by_cases hne : D.Nonempty
  · rw [ite_eq_left hne, ite_eq_left hne]
    constructor
    · exact fun ht => hconv.out (hclosed.csInf_mem hne hbdd.bddBelow)
        (hclosed.csSup_mem hne hbdd.bddAbove) ht
    · exact fun ht => ⟨csInf_le hbdd.bddBelow ht, le_csSup hbdd.bddAbove ht⟩
  · rw [ite_eq_right hne, ite_eq_right hne]
    exact iff_of_false (fun h => by linarith [h.1, h.2]) fun h => hne ⟨t, h⟩

/-- A point of a polygon that lies on no wall is not an end of the segment in a vertical plane. -/
theorem mem_Ioo_planeSection [Finite κ] {q w : ℝ × ℝ} (hw : w ≠ 0) (i : S) {t : ℝ}
    (h : ∀ e, 0 < F.wall i e (q + t • w)) :
    t ∈ Set.Ioo ((F.planeSection S q w).l i) ((F.planeSection S q w).r i) := by
  have hc : Continuous fun t : ℝ => q + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h1 : ∀ᶠ s in 𝓝 t, s ∈ (F.planeSection S q w).dom i := by
    have h2 : ∀ᶠ s in 𝓝 t, ∀ e, 0 < F.wall i e (q + s • w) := eventually_all.2 fun e =>
      (continuousAt_const.eventually_lt ((F.continuous_wall i e).comp hc).continuousAt (h e))
    exact h2.mono fun s hs => (mem_dom_planeSection hw i s).2 fun e => (hs e).le
  obtain ⟨y, hy, hyt⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio t))).exists
  obtain ⟨z, hz, hzt⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi t))).exists
  exact ⟨hy.1.trans_lt hyt, lt_of_lt_of_le hzt hz.2⟩

/-- Coordinates for the parallels of a line. -/
theorem exists_line_coordinates {φ : ℝ × ℝ →ᵃ[ℝ] ℝ} (hφ : φ.linear ≠ 0) :
    ∃ q v w : ℝ × ℝ, w ≠ 0 ∧ φ.linear w = 0 ∧
      (∀ c t : ℝ, φ (q + c • v + t • w) = c) ∧ ∀ y, ∃ t : ℝ, y = q + φ y • v + t • w := by
  obtain ⟨v₀, hv₀⟩ : ∃ v, φ.linear v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ (LinearMap.ext h)
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ × ℝ, w ≠ 0 ∧ φ.linear w = 0 := by
    have h1 : ∀ v : ℝ × ℝ, φ.linear v = v.1 * φ.linear (1, 0) + v.2 * φ.linear (0, 1) := by
      intro v
      conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine ⟨(φ.linear (0, 1), -φ.linear (1, 0)), fun h => hv₀ ?_, ?_⟩
    · have h2 := congrArg Prod.fst h
      have h3 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h2 h3
      rw [h1, h2, h3]
      simp
    · rw [h1]
      ring
  obtain ⟨v, hv⟩ : ∃ v, φ.linear v = 1 :=
    ⟨(φ.linear v₀)⁻¹ • v₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]⟩
  have hadd : ∀ x y : ℝ × ℝ, φ (x + y) = φ x + φ.linear y := by
    intro x y
    rw [add_comm x y, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add]
    exact add_comm _ _
  set q : ℝ × ℝ := 0 - φ 0 • v
  have hq : φ q = 0 := by
    rw [show q = 0 + (-φ 0) • v by simp [q], hadd, map_smul, hv, smul_eq_mul]
    ring
  refine ⟨q, v, w, hw, hw', fun c t => ?_, fun y => ?_⟩
  · rw [hadd, hadd, hq, map_smul, map_smul, hv, hw']
    simp
  · obtain ⟨t, ht⟩ := exists_eq_smul_of_apply_eq_zero hφ hw hw'
      (show φ.linear (y - (q + φ y • v)) = 0 by
        have h1 := hadd (q + φ y • v) (y - (q + φ y • v))
        rw [add_sub_cancel, hadd, hq, map_smul, hv] at h1
        simp only [smul_eq_mul, mul_one, zero_add] at h1
        linarith)
    exact ⟨t, by rw [← ht, add_sub_cancel]⟩

end TopComb.LowerEnvelopes.PolygonFamily
