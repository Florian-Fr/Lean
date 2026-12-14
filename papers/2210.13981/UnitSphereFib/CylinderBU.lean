module

public import TopComb.BorsukUlam

@[expose] public section

/-!
# A Borsuk–Ulam theorem for the cylinder

`exists_zero_of_odd_cylinder`: let `M : Sⁿ × [−1, 1] → ℝ × V`, `dim V ≤ n`, be continuous and
odd for the involution `(u, θ) ↦ (−u, −θ)`, with positive first coordinate on the end `Sⁿ × {1}`.
Then `M` has a zero.

The proof caps the cylinder to the sphere `S^{n+1} ⊆ ℝ^{n+1} × ℝ`. A point `(v, h)` of
`S^{n+1}` with `|h| ≤ ½` is sent to `M (v / ‖v‖, 2h)`; towards the poles the map is
interpolated between `a(h) M (v / ‖v‖, ±1)` and `± e₁`, where `a(h) = 0` near the poles. The
resulting map `G : S^{n+1} → ℝ × V` is continuous and odd, and its first coordinate is positive
for `h > ½` and negative for `h < −½`. The Borsuk–Ulam theorem
(`TopComb.BorsukUlam.exists_zero_of_odd_finrank`) gives a zero of `G`, which is a zero of `M`.
-/

noncomputable section

open Set Metric TopComb.Examples

namespace UnitSphereFib

namespace CylinderCap

variable {n : ℕ}

/-- The clamp of `t` to `[−1, 1]`. -/
def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The weight of `M` on the capped cylinder: `1` for `|t| ≤ ½`, `0` for `|t| ≥ ¾`. -/
def weight (t : ℝ) : ℝ := max 0 (min 1 (3 - 4 * |t|))

/-- The shift on the caps: `0` for `|t| ≤ ½`, positive for `t > ½`, negative for `t < −½`. -/
def shift (t : ℝ) : ℝ := max 0 (2 * t - 1) - max 0 (-2 * t - 1)

/-- The first `n + 1` coordinates of a point of `ℝ^{n+2}`. -/
def lower (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i => x i.castSucc)

/-- The last coordinate of a point of `ℝ^{n+2}`. -/
def height (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ := x (Fin.last _)

/-- The normalization `v / ‖v‖ ∈ Sⁿ` of `v ≠ 0` (and a fixed point of `Sⁿ` for `v = 0`). -/
def unitDir (v : EuclideanSpace ℝ (Fin (n + 1))) : Sphere n :=
  if hv : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_neg (t : ℝ) : clamp (-t) = -clamp t := by
  unfold clamp
  rcases le_total t 1 with h1 | h1 <;> rcases le_total t (-1) with h2 | h2 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem weight_neg (t : ℝ) : weight (-t) = weight t := by simp [weight]

theorem shift_neg (t : ℝ) : shift (-t) = -shift t := by
  unfold shift; ring_nf

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

theorem continuous_weight : Continuous weight := by unfold weight; fun_prop

theorem continuous_shift : Continuous shift := by unfold shift; fun_prop

theorem continuous_lower : Continuous (lower (n := n)) := by unfold lower; fun_prop

theorem continuous_height : Continuous (height (n := n)) := by unfold height; fun_prop

theorem lower_neg (x : EuclideanSpace ℝ (Fin (n + 2))) : lower (-x) = -lower x := by
  simp [lower]; rfl

theorem height_neg (x : EuclideanSpace ℝ (Fin (n + 2))) : height (-x) = -height x := by
  simp [height]

theorem norm_lower_sq_add (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖lower x‖ ^ 2 + height x ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, lower, height]

theorem unitDir_neg {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    unitDir (-v) = -unitDir v := by
  apply Subtype.ext
  simp [unitDir, hv]

theorem continuousOn_unitDir :
    ContinuousOn (unitDir (n := n)) {v | v ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : {v : EuclideanSpace ℝ (Fin (n + 1)) | v ≠ 0}.domRestrict unitDir =
      fun v => ⟨‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (v : EuclideanSpace ℝ (Fin (n + 1))),
        by have hv : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := v.2; simp [norm_smul, hv]⟩ := by
    funext v
    have hv : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := v.2
    simp [unitDir, hv]
  rw [this]
  have hc : Continuous fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) | v ≠ 0} =>
      ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ :=
    (continuous_subtype_val.norm).inv₀ fun v => norm_ne_zero_iff.2 v.2
  exact Continuous.subtype_mk (hc.smul continuous_subtype_val) _

/-- The capped map `S^{n+1} → ℝ × V`. -/
def cap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : Sphere n × ℝ → ℝ × V)
    (x : Sphere (n + 1)) : ℝ × V :=
  weight (height (x : EuclideanSpace ℝ (Fin (n + 2)))) •
      M (unitDir (lower (x : EuclideanSpace ℝ (Fin (n + 2)))),
        clamp (2 * height (x : EuclideanSpace ℝ (Fin (n + 2))))) +
    (shift (height (x : EuclideanSpace ℝ (Fin (n + 2)))), 0)

end CylinderCap

open CylinderCap

/-- **Borsuk–Ulam for the cylinder.** Let `M : Sⁿ × [−1, 1] → ℝ × V` with `dim V ≤ n` be
continuous and odd for `(u, θ) ↦ (−u, −θ)`, and let its first coordinate be positive on
`Sⁿ × {1}`. Then `M` has a zero. -/
theorem exists_zero_of_odd_cylinder {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ n)
    {M : Sphere n × ℝ → ℝ × V} (hM : ContinuousOn M (univ ×ˢ Icc (-1) 1))
    (hodd : ∀ u, ∀ θ ∈ Icc (-1 : ℝ) 1, M (-u, -θ) = -M (u, θ))
    (hpos : ∀ u, 0 < (M (u, 1)).1) :
    ∃ u, ∃ θ ∈ Icc (-1 : ℝ) 1, M (u, θ) = 0 := by
  set G := cap M
  -- `M` with the second argument clamped is continuous
  set M' : Sphere n × ℝ → ℝ × V := fun z => M (z.1, clamp z.2)
  have hM' : Continuous M' :=
    hM.comp_continuous (continuous_fst.prodMk (continuous_clamp.comp continuous_snd))
      fun z => ⟨mem_univ _, clamp_mem _⟩
  have hGM' : ∀ x, G x = weight (height (x : EuclideanSpace ℝ (Fin (n + 2)))) •
      M' (unitDir (lower (x : EuclideanSpace ℝ (Fin (n + 2)))),
        2 * height (x : EuclideanSpace ℝ (Fin (n + 2)))) +
      (shift (height (x : EuclideanSpace ℝ (Fin (n + 2)))), 0) := fun x => rfl
  have hnorm : ∀ x : Sphere (n + 1), ‖lower (x : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 +
      height (x : EuclideanSpace ℝ (Fin (n + 2))) ^ 2 = 1 := fun x => by
    rw [norm_lower_sq_add, norm_eq_of_mem_sphere x, one_pow]
  -- where the weight is nonzero, the lower part is nonzero
  have hwt : ∀ x : Sphere (n + 1), weight (height (x : EuclideanSpace ℝ (Fin (n + 2)))) ≠ 0 →
      lower (x : EuclideanSpace ℝ (Fin (n + 2))) ≠ 0 := by
    intro x hw h0
    apply hw
    have h1 := hnorm x
    rw [h0, norm_zero] at h1
    have : |height (x : EuclideanSpace ℝ (Fin (n + 2)))| = 1 := by
      have h2 : height (x : EuclideanSpace ℝ (Fin (n + 2))) ^ 2 = 1 := by linarith
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h2, one_pow]
    simp only [weight, this]
    norm_num
  -- continuity
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : lower (x : EuclideanSpace ℝ (Fin (n + 2))) = 0
    · -- near the poles `G` is the shift
      have habs : 1 = |height (x : EuclideanSpace ℝ (Fin (n + 2)))| := by
        have h1 := hnorm x
        rw [hx, norm_zero] at h1
        have h2 : height (x : EuclideanSpace ℝ (Fin (n + 2))) ^ 2 = 1 := by linarith
        rw [← sq_eq_sq₀ zero_le_one (abs_nonneg _), sq_abs, h2, one_pow]
      have hac : Continuous fun y : Sphere (n + 1) =>
          |height (y : EuclideanSpace ℝ (Fin (n + 2)))| :=
        (continuous_height.comp continuous_subtype_val).abs
      have hev : ∀ᶠ y : Sphere (n + 1) in nhds x,
          3 / 4 < |height (y : EuclideanSpace ℝ (Fin (n + 2)))| :=
        Filter.Tendsto.eventually_const_lt (by show 3 / 4 < |_|; rw [← habs]; norm_num)
          hac.continuousAt
      have hcont : Continuous fun y : Sphere (n + 1) =>
          ((shift (height (y : EuclideanSpace ℝ (Fin (n + 2)))), 0) : ℝ × V) :=
        ((continuous_shift.comp (continuous_height.comp continuous_subtype_val)).prodMk
          continuous_const)
      refine hcont.continuousAt.congr (hev.mono fun y hy => ?_)
      have hw : weight (height (y : EuclideanSpace ℝ (Fin (n + 2)))) = 0 := by
        simp only [weight]
        rw [max_eq_left]
        exact min_le_of_right_le (by linarith)
      simp [G, cap, hw]
    · have hlc : ContinuousAt (fun y : Sphere (n + 1) =>
          unitDir (lower (y : EuclideanSpace ℝ (Fin (n + 2))))) x :=
        ContinuousAt.comp (g := unitDir) (continuousOn_unitDir.continuousAt
          (isOpen_ne.mem_nhds hx)) (continuous_lower.comp continuous_subtype_val).continuousAt
      have hh : Continuous fun y : Sphere (n + 1) => height (y : EuclideanSpace ℝ (Fin (n + 2))) :=
        continuous_height.comp continuous_subtype_val
      simp only [funext hGM']
      exact ((continuous_weight.comp hh).continuousAt.smul
        (hM'.continuousAt.comp (hlc.prodMk (continuous_const.mul hh).continuousAt))).add
        ((continuous_shift.comp hh).prodMk continuous_const).continuousAt
  -- oddness
  have hGodd : ∀ x, G (-x) = -G x := by
    intro x
    simp only [G, cap, coe_neg_sphere, lower_neg, height_neg, weight_neg, shift_neg, mul_neg,
      clamp_neg]
    by_cases hw : weight (height (x : EuclideanSpace ℝ (Fin (n + 2)))) = 0
    · simp [hw]
    · rw [unitDir_neg (hwt x hw), hodd _ _ (clamp_mem _)]
      simp only [smul_neg, neg_add, Prod.neg_mk, neg_zero]
  -- the zero
  have hdim : Module.finrank ℝ (ℝ × V) ≤ n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]; omega
  obtain ⟨x, hx⟩ := TopComb.BorsukUlam.exists_zero_of_odd_finrank hdim hGc hGodd
  set h := height (x : EuclideanSpace ℝ (Fin (n + 2)))
  set u := unitDir (lower (x : EuclideanSpace ℝ (Fin (n + 2))))
  have h1 : weight h * (M (u, clamp (2 * h))).1 + shift h = 0 := by
    have := congrArg Prod.fst hx
    simpa [G, cap] using this
  have hw0 : 0 ≤ weight h := le_max_left _ _
  have hle : |h| ≤ 1 / 2 := by
    by_contra hlt
    push Not at hlt
    rcases lt_abs.1 hlt with hh | hh
    · have hc : clamp (2 * h) = 1 := by
        unfold clamp; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      have hs : shift h = 2 * h - 1 := by
        unfold shift; rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hc, hs] at h1
      have := hpos u
      nlinarith
    · have hc : clamp (2 * h) = -1 := by
        unfold clamp; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hs : shift h = -(-2 * h - 1) := by
        unfold shift; rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hneg : (M (u, -1)).1 < 0 := by
        have := hodd (-u) 1 ⟨by norm_num, le_rfl⟩
        rw [neg_neg] at this
        rw [this, Prod.fst_neg, neg_neg_iff_pos]
        exact hpos _
      rw [hc, hs] at h1
      nlinarith
  have hw1 : weight h = 1 := by
    unfold weight; rw [min_eq_left (by linarith [abs_nonneg h]), max_eq_right zero_le_one]
  have hs0 : shift h = 0 := by
    have := abs_le.1 hle
    unfold shift; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hc2 : clamp (2 * h) = 2 * h := by
    have := abs_le.1 hle
    unfold clamp; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨u, 2 * h, ⟨by linarith [(abs_le.1 hle).1], by linarith [(abs_le.1 hle).2]⟩, ?_⟩
  have := hx
  simp only [G, cap] at this
  rw [← hc2]
  change weight h • M (u, clamp (2 * h)) + (shift h, 0) = 0 at this
  rwa [hw1, hs0, one_smul, Prod.mk_zero_zero, add_zero] at this

end UnitSphereFib
