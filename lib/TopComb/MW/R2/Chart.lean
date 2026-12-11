module

public import TopComb.MW.R2.Split

@[expose] public section

/-!
# The model chart of the fixed ball

Let `F₀ : [-1,1]^p → [-1,1]^{p+c}` be proper, PL and injective, with `c ≥ 3`. Unknotting (U1,
`TopComb.MW.R2.ZeemanU1Stmt`) gives a homeomorphism `H` of the cube, preserving the boundary, with
`H (F₀ x) = (x, 0)`. A `TopComb.MW.R2.Chart` bundles `H`, its inverse and these properties.

In the chart, a second map `F₁ : [-1,1]^q → [-1,1]^{p+c}` becomes
`Chart.model F₁ s = split (H (F₁ s)) = (g s, h s) ∈ ℝ^p × ℝ^c`, and the 2-point condition
`F₀ x ≠ F₁ s` becomes `(x, 0) ≠ (g s, h s)`. `TopComb.MW.R2.Chart.back` goes back from the product model
to the cube.
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-- A chart straightening the fixed ball `F₀`. -/
structure Chart (p c : ℕ) (F₀ : (Fin p → ℝ) → Fin (p + c) → ℝ) where
  /-- The straightening homeomorphism of the cube. -/
  H : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ
  /-- Its inverse. -/
  H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ
  continuousOn_H : ContinuousOn H (Cube (p + c))
  continuousOn_H' : ContinuousOn H' (Cube (p + c))
  mapsTo_H : MapsTo H (Cube (p + c)) (Cube (p + c))
  mapsTo_H' : MapsTo H' (Cube (p + c)) (Cube (p + c))
  leftInvOn : LeftInvOn H' H (Cube (p + c))
  rightInvOn : LeftInvOn H H' (Cube (p + c))
  mem_cubeBd_iff : ∀ y ∈ Cube (p + c), H y ∈ CubeBd (p + c) ↔ y ∈ CubeBd (p + c)
  apply_F₀ : ∀ x ∈ Cube p, H (F₀ x) = append x 0
  mapsTo_F₀ : MapsTo F₀ (Cube p) (Cube (p + c))

/-- **Lemma M**: U1 provides a chart. -/
theorem exists_chart (hU : ZeemanU1Stmt) {p c : ℕ} (hc : 3 ≤ c)
    {F₀ : (Fin p → ℝ) → Fin (p + c) → ℝ} (hF₀ : IsProperMap F₀)
    (hPL : TauCeti.IsPiecewiseAffineOn F₀ (Cube p)) (hinj : InjOn F₀ (Cube p)) :
    Nonempty (Chart p c F₀) := by
  obtain ⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hU p c hc F₀ hF₀ hPL hinj
  exact ⟨⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8, hF₀.2.1⟩⟩

namespace Chart

variable {p c q : ℕ} {F₀ : (Fin p → ℝ) → Fin (p + c) → ℝ} (ch : Chart p c F₀)

theorem injOn_H : InjOn ch.H (Cube (p + c)) := ch.leftInvOn.injOn

theorem mem_cubeBd_iff' : ∀ y ∈ Cube (p + c), ch.H' y ∈ CubeBd (p + c) ↔ y ∈ CubeBd (p + c) :=
  fun y hy => by
    rw [← ch.mem_cubeBd_iff _ (ch.mapsTo_H' hy), ch.rightInvOn hy]

/-- The moving map in the product model: `s ↦ (g s, h s) = split (H (F₁ s))`. -/
def model (F₁ : (Fin q → ℝ) → Fin (p + c) → ℝ) (s : Fin q → ℝ) :
    (Fin p → ℝ) × (Fin c → ℝ) :=
  split (ch.H (F₁ s))

/-- Back from the product model to the cube: `w ↦ H' (w.1 ++ w.2)`. -/
def back (w : (Fin p → ℝ) × (Fin c → ℝ)) : Fin (p + c) → ℝ :=
  ch.H' (append w.1 w.2)

variable {ch} {F₁ : (Fin q → ℝ) → Fin (p + c) → ℝ}

theorem continuousOn_model (hF₁ : IsProperMap F₁) : ContinuousOn (ch.model F₁) (Cube q) :=
  continuous_split.comp_continuousOn (ch.continuousOn_H.comp hF₁.1 hF₁.2.1)

theorem norm_model_le (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q) :
    ‖ch.model F₁ s‖ ≤ 1 := by
  rw [model, norm_split, ← mem_closedBall_zero_iff]
  exact ch.mapsTo_H (hF₁.2.1 hs)

theorem norm_model_eq_one_iff (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q) :
    ‖ch.model F₁ s‖ = 1 ↔ s ∈ CubeBd q := by
  rw [model, norm_split, ← mem_sphere_zero_iff_norm,
    ch.mem_cubeBd_iff _ (hF₁.2.1 hs), hF₁.2.2 s hs]

theorem norm_model_lt_one (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q)
    (hs' : s ∉ CubeBd q) : ‖ch.model F₁ s‖ < 1 :=
  lt_of_le_of_ne (norm_model_le hF₁ hs) fun h => hs' ((norm_model_eq_one_iff hF₁ hs).1 h)

theorem norm_fst_model_lt_one (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q)
    (hs' : s ∉ CubeBd q) : ‖(ch.model F₁ s).1‖ < 1 :=
  lt_of_le_of_lt (norm_fst_le _) (norm_model_lt_one hF₁ hs hs')

/-- If `F₁ s` is not on `F₀`, then `h s ≠ 0`: the point `H (F₁ s) = (g s, 0)` would be
`H (F₀ (g s))`. -/
theorem snd_model_ne_zero (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q)
    (hdisj : ∀ x ∈ Cube p, F₀ x ≠ F₁ s) : (ch.model F₁ s).2 ≠ 0 := by
  intro h0
  set x := (ch.model F₁ s).1
  have hx : x ∈ Cube p := by
    have := norm_model_le (ch := ch) hF₁ hs
    rw [Prod.norm_def] at this
    exact mem_closedBall_zero_iff.2 ((le_max_left _ _).trans this)
  apply hdisj x hx
  have hH : ch.H (F₀ x) = ch.H (F₁ s) := by
    rw [ch.apply_F₀ x hx, ← h0]
    exact (append_split _)
  exact ch.injOn_H (ch.mapsTo_F₀ hx) (hF₁.2.1 hs) hH

theorem append_mem_cube {w : (Fin p → ℝ) × (Fin c → ℝ)} (hw : w ∈ closedBall 0 1) :
    append w.1 w.2 ∈ Cube (p + c) :=
  append_mem_cube_iff.2 hw

theorem back_model (hF₁ : IsProperMap F₁) {s : Fin q → ℝ} (hs : s ∈ Cube q) :
    ch.back (ch.model F₁ s) = F₁ s := by
  simp only [back, model, append_split]
  exact ch.leftInvOn (hF₁.2.1 hs)

theorem continuousOn_back : ContinuousOn ch.back (closedBall 0 1) :=
  ch.continuousOn_H'.comp continuous_append.continuousOn fun _ hw => append_mem_cube hw

theorem back_mem_cube {w : (Fin p → ℝ) × (Fin c → ℝ)} (hw : w ∈ closedBall 0 1) :
    ch.back w ∈ Cube (p + c) :=
  ch.mapsTo_H' (append_mem_cube hw)

theorem back_mem_cubeBd_iff {w : (Fin p → ℝ) × (Fin c → ℝ)} (hw : w ∈ closedBall 0 1) :
    ch.back w ∈ CubeBd (p + c) ↔ ‖w‖ = 1 := by
  rw [back, ch.mem_cubeBd_iff' _ (append_mem_cube hw), CubeBd, mem_sphere_zero_iff_norm,
    norm_append, Prod.norm_def]

theorem H_back {w : (Fin p → ℝ) × (Fin c → ℝ)} (hw : w ∈ closedBall 0 1) :
    split (ch.H (ch.back w)) = w := by
  rw [back, ch.rightInvOn (append_mem_cube hw), split_append]

/-- `F₀ x = back w` forces `w = (x, 0)`. -/
theorem eq_of_F₀_eq_back {x : Fin p → ℝ} (hx : x ∈ Cube p) {w : (Fin p → ℝ) × (Fin c → ℝ)}
    (hw : w ∈ closedBall 0 1) (h : F₀ x = ch.back w) : w = (x, 0) := by
  have := congrArg (fun y => split (ch.H y)) h
  simp only [ch.apply_F₀ x hx, split_append] at this
  rw [H_back hw] at this
  exact this.symm

/-- A point `w` of the product model with `w.2 ≠ 0` goes back to a point off `F₀`. -/
theorem F₀_ne_back {x : Fin p → ℝ} (hx : x ∈ Cube p) {w : (Fin p → ℝ) × (Fin c → ℝ)}
    (hw : w ∈ closedBall 0 1) (h2 : w.2 ≠ 0) : F₀ x ≠ ch.back w := fun h =>
  h2 (by rw [eq_of_F₀_eq_back hx hw h])

/-- The 2-point difference in the chart: `(a, b) ↦ split (H b) − split (H a)`. -/
def diff (y : (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ)) : (Fin p → ℝ) × (Fin c → ℝ) :=
  split (ch.H y.2) - split (ch.H y.1)

theorem continuousOn_diff :
    ContinuousOn ch.diff (OffDiag2 (Cube (p + c))) := by
  have h1 : ContinuousOn (fun y : (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ) => ch.H y.1)
      (OffDiag2 (Cube (p + c))) :=
    ch.continuousOn_H.comp continuous_fst.continuousOn fun y hy => hy.1
  have h2 : ContinuousOn (fun y : (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ) => ch.H y.2)
      (OffDiag2 (Cube (p + c))) :=
    ch.continuousOn_H.comp continuous_snd.continuousOn fun y hy => hy.2.1
  exact (continuous_split.comp_continuousOn h2).sub (continuous_split.comp_continuousOn h1)

theorem diff_ne_zero {y : (Fin (p + c) → ℝ) × (Fin (p + c) → ℝ)}
    (hy : y ∈ OffDiag2 (Cube (p + c))) : ch.diff y ≠ 0 := by
  intro h0
  apply hy.2.2
  have : split (ch.H y.2) = split (ch.H y.1) := sub_eq_zero.1 h0
  have h' : ch.H y.1 = ch.H y.2 := by
    rw [← append_split (ch.H y.1), ← append_split (ch.H y.2), this]
  exact ch.injOn_H hy.1 hy.2.1 h'

theorem diff_pair {x : Fin p → ℝ} (hx : x ∈ Cube p) (s : Fin q → ℝ) :
    ch.diff (pair F₀ F₁ (x, s)) = ((ch.model F₁ s).1 - x, (ch.model F₁ s).2) := by
  simp only [diff, pair, model, ch.apply_F₀ x hx, split_append]
  ext <;> simp

end Chart

end R2

end TopComb.MW
