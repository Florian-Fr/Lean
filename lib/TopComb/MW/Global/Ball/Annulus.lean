module

public import TopComb.MW.Global.Ball.StarDisk

@[expose] public section

/-!
# The annulus model (Ball package)

For two positively homogeneous gauges `F < G` (off `0`) on a normed space, the radial map
`R w = (λ(w)/‖w‖) w` with
`λ = ½ min(G, 1) + ½ F max(G - 1, 0)/(G - F)` is a homeomorphism of `{F ≤ 1}` onto the closed unit
ball, carrying `{G ≤ 1}`, `{G < 1}` and `{F = 1}` onto `closedBall 0 ½`, `ball 0 ½` and the unit
sphere (`exists_annulus`). Along each ray `λ` is affine on `[0, {G = 1}]` and on
`[{G = 1}, {F = 1}]`; the inverse is explicit.

`exists_annulus_face` reads this in the chart of a face `σ`, with `F` the face gauge about a point
`p` of the open face and `G` a star gauge whose body lies in the open face. This is the annulus
model `Λᵢ : σᵢ ≅ [-1,1]^{dim σᵢ}` of the Ball data (`TopComb.MW.BallData.Λ`).
-/

noncomputable section

open Set Finset Metric Filter Topology TopComb TopComb.RegNbhd

namespace TopComb.MW

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F G : E → ℝ)

/-- The radial profile: `λ = ½ min(G, 1) + ½ F max(G - 1, 0)/(G - F)`. -/
def annLam (w : E) : ℝ :=
  1 / 2 * min (G w) 1 + 1 / 2 * (F w * max (G w - 1) 0 / (G w - F w))

/-- The annulus map `w ↦ (λ(w)/‖w‖) w`. -/
def annMap (w : E) : E := (annLam F G w / ‖w‖) • w

/-- The inverse profile. -/
def annTau (u : E) : ℝ :=
  min (2 * ‖u‖) 1 / G u + max (2 * ‖u‖ - 1) 0 * (G u - F u) / (F u * G u)

/-- The inverse annulus map `u ↦ τ(u) u`. -/
def annInv (u : E) : E := annTau F G u • u

variable {F G}
variable (hFh : ∀ (t : ℝ) w, 0 ≤ t → F (t • w) = t * F w)
  (hGh : ∀ (t : ℝ) w, 0 ≤ t → G (t • w) = t * G w)
  (hFp : ∀ w, w ≠ 0 → 0 < F w) (hFG : ∀ w, w ≠ 0 → F w < G w)

omit [NormedSpace ℝ E] in
include hFp hFG in
theorem annLam_pos {w : E} (hw : w ≠ 0) : 0 < annLam F G w := by
  have hF := hFp w hw
  have hG := hFG w hw
  unfold annLam
  have : 0 ≤ F w * max (G w - 1) 0 / (G w - F w) :=
    div_nonneg (mul_nonneg hF.le (le_max_right _ _)) (by linarith)
  have : 0 < min (G w) 1 := lt_min (by linarith) one_pos
  positivity

include hFp hFG in
theorem norm_annMap {w : E} (hw : w ≠ 0) : ‖annMap F G w‖ = annLam F G w := by
  rw [annMap, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (annLam_pos hFp hFG hw)
    (norm_pos_iff.2 hw)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

omit [NormedSpace ℝ E] in
include hFp hFG in
/-- The profile `λ` against `½` and `1`. -/
theorem annLam_iff {w : E} (hw : w ≠ 0) :
    (annLam F G w ≤ 1 / 2 ↔ G w ≤ 1) ∧ (annLam F G w < 1 / 2 ↔ G w < 1) ∧
      (F w ≤ 1 → annLam F G w ≤ 1) ∧ (F w ≤ 1 → (annLam F G w = 1 ↔ F w = 1)) := by
  have hF := hFp w hw
  have hG := hFG w hw
  have hGF : 0 < G w - F w := by linarith
  unfold annLam
  rcases le_or_gt (G w) 1 with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), mul_zero, zero_div, mul_zero, add_zero]
    refine ⟨⟨fun _ => h1, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
      fun _ => by linarith, fun _ => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · rw [min_eq_right h1.le, max_eq_left (by linarith)]
    have hpos : 0 < F w * (G w - 1) / (G w - F w) := div_pos (mul_pos hF (by linarith)) hGF
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith,
      fun h => by linarith⟩, fun hF1 => ?_, fun hF1 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have : F w * (G w - 1) / (G w - F w) ≤ 1 := by
        rw [div_le_one hGF]; nlinarith
      linarith
    · have h2 : F w * (G w - 1) / (G w - F w) = 1 := by linarith
      rw [div_eq_one_iff_eq hGF.ne'] at h2
      nlinarith
    · rw [h, one_mul, div_self (show G w - 1 ≠ 0 by linarith)]; norm_num

include hGh hFh hFp hFG in
/-- `R⁻¹ ∘ R = id`. -/
theorem annInv_annMap (w : E) : annInv F G (annMap F G w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [annInv, annMap]
  have hF := hFp w hw
  have hG := hFG w hw
  have hGF : 0 < G w - F w := by linarith
  have hGne : G w ≠ 0 := by linarith
  have hFne : F w ≠ 0 := hF.ne'
  have hl := annLam_pos hFp hFG hw
  have hnw := norm_pos_iff.2 hw
  set c := annLam F G w / ‖w‖ with hc
  have hc0 : 0 < c := div_pos hl hnw
  have hu : annMap F G w = c • w := rfl
  have hnu : ‖annMap F G w‖ = annLam F G w := norm_annMap hFp hFG hw
  rw [annInv, annTau, hnu, hu, hFh _ _ hc0.le, hGh _ _ hc0.le, smul_smul]
  convert one_smul ℝ w using 2
  have hlam : annLam F G w = 1 / 2 * min (G w) 1 + 1 / 2 * (F w * max (G w - 1) 0 /
    (G w - F w)) := rfl
  rcases le_or_gt (G w) 1 with h1 | h1
  · have hl' : annLam F G w = G w / 2 := by
      rw [hlam, min_eq_left h1, max_eq_right (by linarith)]; ring
    rw [hl', min_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp
    ring
  · have hl' : 2 * annLam F G w = 1 + F w * (G w - 1) / (G w - F w) := by
      rw [hlam, min_eq_right h1.le, max_eq_left (by linarith)]; ring
    have hq : 0 < F w * (G w - 1) / (G w - F w) := div_pos (mul_pos hF (by linarith)) hGF
    rw [hl', min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp
    ring

include hGh hFh hFp hFG in
/-- `R ∘ R⁻¹ = id`, with `R⁻¹ u` in `{F ≤ 1}` for `‖u‖ ≤ 1`. -/
theorem annMap_annInv {u : E} (hu : ‖u‖ ≤ 1) :
    annMap F G (annInv F G u) = u ∧ F (annInv F G u) ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [annInv, annMap, show F 0 = 0 by simpa using hFh 0 0 le_rfl]
  have hF := hFp u hu0
  have hG := hFG u hu0
  have hGF : 0 < G u - F u := by linarith
  have hGne : G u ≠ 0 := by linarith
  have hFne : F u ≠ 0 := hF.ne'
  have hnu := norm_pos_iff.2 hu0
  set t := annTau F G u with ht
  have htau : t = min (2 * ‖u‖) 1 / G u + max (2 * ‖u‖ - 1) 0 * (G u - F u) / (F u * G u) := rfl
  have ht0 : 0 < t := by
    have : 0 < min (2 * ‖u‖) 1 / G u := div_pos (lt_min (by linarith) one_pos) (by linarith)
    have : 0 ≤ max (2 * ‖u‖ - 1) 0 * (G u - F u) / (F u * G u) :=
      div_nonneg (mul_nonneg (le_max_right _ _) hGF.le) (mul_pos hF (by linarith)).le
    linarith
  have hw : annInv F G u = t • u := rfl
  have hw0 : t • u ≠ 0 := smul_ne_zero ht0.ne' hu0
  rw [hw]
  -- `λ(t u) = ‖u‖`
  have hlam : annLam F G (t • u) = ‖u‖ := by
    unfold annLam
    rw [hFh _ _ ht0.le, hGh _ _ ht0.le]
    rcases le_or_gt (2 * ‖u‖) 1 with h1 | h1
    · have ht' : t = 2 * ‖u‖ / G u := by
        rw [htau, min_eq_left h1, max_eq_right (by linarith)]; ring
      have hGt : t * G u = 2 * ‖u‖ := by rw [ht']; field_simp
      rw [hGt, min_eq_left h1, max_eq_right (by linarith)]; ring
    · have ht' : t * G u = 1 + (2 * ‖u‖ - 1) * (G u - F u) / F u := by
        rw [htau, min_eq_right h1.le, max_eq_left (by linarith)]; field_simp
      have hq : 0 < (2 * ‖u‖ - 1) * (G u - F u) / F u := div_pos (mul_pos (by linarith) hGF) hF
      rw [ht', min_eq_right (by linarith), max_eq_left (by linarith)]
      have : t * F u = F u / G u * (t * G u) := by field_simp
      rw [this, ht']
      field_simp
      ring
  refine ⟨?_, ?_⟩
  · rw [annMap, hlam, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, smul_smul]
    convert one_smul ℝ u using 2
    field_simp
  · rw [hFh _ _ ht0.le]
    rcases le_or_gt (2 * ‖u‖) 1 with h1 | h1
    · have ht' : t = 2 * ‖u‖ / G u := by
        rw [htau, min_eq_left h1, max_eq_right (by linarith)]; ring
      rw [ht', div_mul_eq_mul_div, div_le_one (by linarith)]
      nlinarith
    · have ht' : t * G u = 1 + (2 * ‖u‖ - 1) * (G u - F u) / F u := by
        rw [htau, min_eq_right h1.le, max_eq_left (by linarith)]; field_simp
      have : t * F u = F u / G u * (t * G u) := by field_simp
      rw [this, ht']
      have hG0 : 0 < G u := by linarith
      rw [div_mul_eq_mul_div, div_le_one hG0]
      have : F u * (1 + (2 * ‖u‖ - 1) * (G u - F u) / F u) = F u + (2 * ‖u‖ - 1) * (G u - F u) := by
        field_simp
      rw [this]
      nlinarith

omit [NormedSpace ℝ E] in
include hFG in
theorem continuousAt_annLam (hF : Continuous F) (hG : Continuous G) {w : E} (hw : w ≠ 0) :
    ContinuousAt (annLam F G) w := by
  have hne : G w - F w ≠ 0 := by linarith [hFG w hw]
  unfold annLam
  exact (continuousAt_const.mul (hG.continuousAt.min continuousAt_const)).add
    (continuousAt_const.mul ((hF.continuousAt.mul ((hG.continuousAt.sub continuousAt_const).max
      continuousAt_const)).div (hG.continuousAt.sub hF.continuousAt) hne))

include hGh hFp hFG in
theorem continuous_annMap (hF : Continuous F) (hG : Continuous G) : Continuous (annMap F G) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : annMap F G 0 = 0 := by simp [annMap]
    have hG0 : G 0 = 0 := by simpa using hGh 0 0 le_rfl
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlt : ∀ᶠ x in 𝓝 (0 : E), G x < 1 :=
      hG.continuousAt.eventually (gt_mem_nhds (hG0 ▸ one_pos))
    have : Tendsto (fun x => G x / 2) (𝓝 (0 : E)) (𝓝 0) := by
      simpa [hG0] using (hG.tendsto 0).div_const 2
    refine this.congr' ?_
    filter_upwards [hlt] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [annMap, hG0]
    · rw [norm_annMap hFp hFG hx0, annLam, min_eq_left hx.le, max_eq_right (by linarith)]
      ring
  · exact ((continuousAt_annLam hFG hF hG hw).div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hw)).smul continuousAt_id

include hFp hFG in
theorem continuous_annInv (hF : Continuous F) (hG : Continuous G)
    (hμ : ∃ μ > 0, ∀ w, μ * ‖w‖ ≤ G w) : Continuous (annInv F G) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · obtain ⟨μ, hμ0, hμ⟩ := hμ
    have h0 : annInv F G 0 = 0 := by simp [annInv]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlt : ∀ᶠ x in 𝓝 (0 : E), 2 * ‖x‖ < 1 := by
      have : Tendsto (fun x : E => 2 * ‖x‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : E)).const_mul 2
      exact this.eventually (gt_mem_nhds one_pos)
    have hlim : Tendsto (fun x : E => 2 / μ * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : E)).const_mul (2 / μ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hlt] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [annInv]
    have hGx : 0 < G x := lt_trans (hFp x hx0) (hFG x hx0)
    have hnx := norm_pos_iff.2 hx0
    rw [annInv, annTau, min_eq_left hx.le, max_eq_right (by linarith), zero_mul, zero_div,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := hμ x
    rw [div_mul_eq_mul_div, div_le_iff₀ hGx]
    have : 2 / μ * ‖x‖ * G x ≥ 2 / μ * ‖x‖ * (μ * ‖x‖) := by gcongr
    calc 2 * ‖x‖ * ‖x‖ = 2 / μ * ‖x‖ * (μ * ‖x‖) := by field_simp
      _ ≤ _ := this
  · have hF0 := (hFp u hu).ne'
    have hG0 : G u ≠ 0 := (lt_trans (hFp u hu) (hFG u hu)).ne'
    unfold annInv annTau
    refine ContinuousAt.smul ?_ continuousAt_id
    have hn : ContinuousAt (fun x : E => ‖x‖) u := continuous_norm.continuousAt
    exact (((continuousAt_const.mul hn).min continuousAt_const).div hG.continuousAt hG0).add
      ((((continuousAt_const.mul hn).sub continuousAt_const).max continuousAt_const).mul
        (hG.continuousAt.sub hF.continuousAt) |>.div (hF.continuousAt.mul hG.continuousAt)
        (mul_ne_zero hF0 hG0))

end Radial

section Face

variable {N : ℕ} {σ : Finset (Fin (N + 1))} {n : ℕ}

theorem coords_faceChart (hσn : #σ = n + 1) (y : Fin n → ℝ) :
    (fun j => faceChart σ hσn y (faceVert σ hσn j.succ)) = y := by
  funext j
  rw [faceChart_apply, Pi.add_apply, faceChartLin_apply_vert,
    Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero j (faceVert_injective hσn h)), add_zero]

theorem faceChartLin_eq_sub (hσn : #σ = n + 1) (z : Fin n → ℝ) :
    faceChartLin σ hσn z = faceChart σ hσn z - faceChart σ hσn 0 := by
  rw [faceChart_apply, faceChart_apply, map_zero, zero_add, add_sub_cancel_right]

/-- **The annulus model of a face.** Let `p` be a point of the open face `σ` and `γ` a
homogeneous gauge, positive off `0`, whose body `{x ∈ σ | γ (x - p) ≤ 1}` lies in the open face.
Then there is a homeomorphism `Λ : σ ≅ [-1,1]^{dim σ}` carrying the body, its interior and the
relative boundary of `σ` onto `closedBall 0 ½`, `ball 0 ½` and the unit sphere. -/
theorem exists_annulus_face (hσ : σ.Nonempty) {p : Fin (N + 1) → ℝ} (hp : p ∈ openFace σ)
    {γ : (Fin (N + 1) → ℝ) → ℝ} (hγc : Continuous γ)
    (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) (hpos : ∀ x, x ≠ 0 → 0 < γ x)
    (hS : {x | x ∈ face σ ∧ γ (x - p) ≤ 1} ⊆ openFace σ) :
    ∃ (Λ : (Fin (N + 1) → ℝ) → Fin (#σ - 1) → ℝ) (Λ' : (Fin (#σ - 1) → ℝ) → Fin (N + 1) → ℝ),
      Continuous Λ ∧ Continuous Λ' ∧ MapsTo Λ (face σ) (closedBall 0 1) ∧
      MapsTo Λ' (closedBall 0 1) (face σ) ∧ (∀ x ∈ face σ, Λ' (Λ x) = x) ∧
      (∀ u ∈ closedBall (0 : Fin (#σ - 1) → ℝ) 1, Λ (Λ' u) = u) ∧
      ∀ x ∈ face σ, (‖Λ x‖ ≤ 1 / 2 ↔ γ (x - p) ≤ 1) ∧ (‖Λ x‖ < 1 / 2 ↔ γ (x - p) < 1) ∧
        (‖Λ x‖ = 1 ↔ x ∉ openFace σ) := by
  set n := #σ - 1
  have hσn : #σ = n + 1 := by have := hσ.card_pos; omega
  have hpA := inAff_of_mem_face (openFace_subset_face σ hp)
  set L := faceChartLin σ hσn
  set φ := faceChart σ hσn
  set cd : (Fin (N + 1) → ℝ) → Fin n → ℝ := fun x j => x (faceVert σ hσn j.succ)
  set yp := cd p
  have hφp : φ yp = p := faceChart_coords hσn hpA
  have hφsub : ∀ z, φ (yp + z) - p = L z := fun z => by
    have h := φ.map_vadd yp z
    rw [vadd_eq_add, vadd_eq_add, faceChart_linear hσn] at h
    rw [← hφp, add_comm yp z, h, add_sub_cancel_right]
  have hcd : ∀ y, cd (φ y) = y := coords_faceChart hσn
  have hxsub : ∀ x, InAff σ x → x - p = L (cd x - yp) := fun x hx => by
    rw [← hφsub, add_sub_cancel, faceChart_coords hσn hx]
  have hLin : ∀ z, (∀ u ∉ σ, L z u = 0) ∧ ∑ u, L z u = 0 := fun z => by
    have h1 := inAff_faceChart hσn z
    have h0 := inAff_faceChart hσn 0
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [faceChartLin_eq_sub, Pi.sub_apply, h1.1 u hu, h0.1 u hu, sub_self]
    · simp only [L, faceChartLin_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, h1.2, h0.2,
        sub_self]
  have hLinj := faceChartLin_injective hσn
  -- the two gauges in the chart
  set F : (Fin n → ℝ) → ℝ := fun z => faceGauge σ hσ p (L z)
  set G : (Fin n → ℝ) → ℝ := fun z => γ (L z)
  have hFh : ∀ (t : ℝ) z, 0 ≤ t → F (t • z) = t * F z := fun t z ht => by
    simp only [F, map_smul, faceGauge_smul hσ ht]
  have hGh : ∀ (t : ℝ) z, 0 ≤ t → G (t • z) = t * G z := fun t z ht => by
    simp only [G, map_smul, hhom _ _ ht]
  have hLne : ∀ z, z ≠ 0 → L z ≠ 0 := fun z hz h => hz (hLinj (by rw [h, map_zero]))
  have hFp : ∀ z, z ≠ 0 → 0 < F z := fun z hz =>
    faceGauge_pos hσ hp (hLin z).1 (hLin z).2 (hLne z hz)
  have hGp : ∀ z, z ≠ 0 → 0 < G z := fun z hz => hpos _ (hLne z hz)
  have hFG : ∀ z, z ≠ 0 → F z < G z := fun z hz => by
    have hG := hGp z hz
    set x := φ (yp + (G z)⁻¹ • z)
    have hxA : InAff σ x := inAff_faceChart hσn _
    have hx1 : x - p = (G z)⁻¹ • L z := by rw [hφsub, map_smul]
    have hγx : γ (x - p) = 1 := by
      rw [hx1, hhom _ _ (inv_nonneg.2 hG.le), inv_mul_cancel₀ hG.ne']
    have hxf : x ∈ face σ := mem_face_of_star hσ hp hhom hS hxA hγx.le
    have := (mem_openFace_iff_faceGauge hσ hp hxA).1 (hS ⟨hxf, hγx.le⟩)
    rw [hx1, faceGauge_smul hσ (inv_nonneg.2 hG.le), inv_mul_lt_iff₀ hG, mul_one] at this
    exact this
  have hFc : Continuous F := (continuous_faceGauge hσ p).comp L.continuous_of_finiteDimensional
  have hGc : Continuous G := hγc.comp L.continuous_of_finiteDimensional
  have hμ : ∃ μ > 0, ∀ w, μ * ‖w‖ ≤ G w := exists_mul_norm_le hGc hGh hGp
  have hF0 : F 0 = 0 := by simpa using hFh 0 0 le_rfl
  have hG0 : G 0 = 0 := by simpa using hGh 0 0 le_rfl
  -- membership in the face through the chart
  have hface : ∀ x, x ∈ face σ ↔ InAff σ x ∧ F (cd x - yp) ≤ 1 := fun x =>
    ⟨fun hx => ⟨inAff_of_mem_face hx, by
      simpa only [F, ← hxsub x (inAff_of_mem_face hx)] using
        (mem_face_iff_faceGauge hσ hp (inAff_of_mem_face hx)).1 hx⟩,
     fun ⟨hx, h⟩ => (mem_face_iff_faceGauge hσ hp hx).2 (by simpa only [F, hxsub x hx] using h)⟩
  have hoface : ∀ x, InAff σ x → (x ∈ openFace σ ↔ F (cd x - yp) < 1) := fun x hx => by
    rw [mem_openFace_iff_faceGauge hσ hp hx, hxsub x hx]
  have hcdc : Continuous cd := continuous_pi fun j => continuous_apply _
  refine ⟨fun x => annMap F G (cd x - yp), fun u => φ (yp + annInv F G u),
    (continuous_annMap hGh hFp hFG hFc hGc).comp (hcdc.sub continuous_const),
    φ.continuous_of_finiteDimensional.comp (continuous_const.add
      (continuous_annInv hFp hFG hFc hGc hμ)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hF1 := ((hface x).1 hx).2
    show annMap F G (cd x - yp) ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne (cd x - yp) 0 with h | h
    · rw [h]; simp [annMap]
    · rw [norm_annMap hFp hFG h]
      exact (annLam_iff hFp hFG h).2.2.1 hF1
  · intro u hu
    rw [mem_closedBall_zero_iff] at hu
    refine (hface _).2 ⟨inAff_faceChart hσn _, ?_⟩
    rw [hcd, add_sub_cancel_left]
    exact (annMap_annInv hFh hGh hFp hFG hu).2
  · intro x hx
    simp only
    rw [annInv_annMap hFh hGh hFp hFG, add_sub_cancel, faceChart_coords hσn (inAff_of_mem_face hx)]
  · intro u hu
    simp only
    rw [hcd, add_sub_cancel_left]
    exact (annMap_annInv hFh hGh hFp hFG (mem_closedBall_zero_iff.1 hu)).1
  · intro x hx
    have hxA := inAff_of_mem_face hx
    have hγ : γ (x - p) = G (cd x - yp) := by rw [hxsub x hxA]
    show (‖annMap F G (cd x - yp)‖ ≤ 1 / 2 ↔ _) ∧ (‖annMap F G (cd x - yp)‖ < 1 / 2 ↔ _) ∧
      (‖annMap F G (cd x - yp)‖ = 1 ↔ _)
    rw [hγ, hoface x hxA]
    have hF1 := ((hface x).1 hx).2
    rcases eq_or_ne (cd x - yp) 0 with h | h
    · rw [h]; simp [annMap, hF0, hG0]
    · rw [norm_annMap hFp hFG h]
      obtain ⟨h1, h2, -, h4⟩ := annLam_iff hFp hFG h
      refine ⟨h1, h2, ?_⟩
      rw [h4 hF1, not_lt]
      exact ⟨fun h => h.ge, fun h => le_antisymm hF1 h⟩

end Face

end TopComb.MW
