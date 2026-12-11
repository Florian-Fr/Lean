module

public import TopComb.MW.Global.Model
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Bounded

@[expose] public section

/-!
# Concentrating a homotopy class in a small ball (a step of local realization for `r ≥ 3`)

Let `C = closedBall z ρ` lie in the open unit ball of a real normed space `E`, and let `Ψ`, `Φ`
be maps of the closed unit ball into `Y` that agree on the unit sphere. Then `Ψ` is homotopic in
`Y`, rel the unit sphere, to a map equal to `Φ` off the interior of `C`
(`TopComb.MW.L4.LR.exists_concentrate`).

* On the shell `S = closedBall 0 1 \ ball z ρ`, the radial deformation `retr` from `z` (pushing
  out to the unit sphere along rays, with the gauge of the unit ball about `z`) retracts `S`
  onto the sphere; `Ψ ∘ retr` followed by `Φ ∘ retr` backwards goes from `Ψ` to `Φ` rel the
  sphere.
* The homotopy extension property of `(C, ∂C)` extends this over `C`.
* `TopComb.MW.L4.LR.IsHtpy.paste`: pasting a homotopy on `closedBall z ρ` with one on `S`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4.LR

section Paste

variable {E α : Type*} [NormedAddCommGroup E] [TopologicalSpace α]

open Classical in
/-- Pasting a homotopy on a closed ball with one on the rest of a closed set `S`. -/
theorem IsHtpy.paste {A B : ℝ → E → α} {S : Set E} {Y : Set α} {z : E} {R : ℝ}
    (hS : IsClosed S) (hsub : closedBall z R ⊆ S) (hA : IsHtpy A (closedBall z R) Y)
    (hB : IsHtpy B (S \ ball z R) Y)
    (hAB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, x ∈ sphere z R → A t x = B t x) :
    IsHtpy (fun t x => if x ∈ closedBall z R then A t x else B t x) S Y := by
  have hU : S = closedBall z R ∪ (S \ ball z R) := by
    ext x
    by_cases h : x ∈ ball z R
    · simp only [mem_union, mem_sdiff, h, not_true_eq_false, and_false, or_false]
      exact ⟨fun _ => ball_subset_closedBall h, fun h' => hsub h'⟩
    · simp only [mem_union, mem_sdiff, h, not_false_eq_true, and_true]
      exact ⟨Or.inr, fun h' => h'.elim (fun h'' => hsub h'') id⟩
  rw [hU]
  refine IsHtpy.union (hA.congr fun t _ x hx => by simp only [hx, ite_true])
    (hB.congr fun t ht x hx => ?_) isClosed_closedBall (hS.sdiff isOpen_ball)
  by_cases h : x ∈ closedBall z R
  · simp only [h, ite_true]
    have hs : x ∈ sphere z R := by
      rw [← closedBall_sdiff_ball]; exact ⟨h, hx.2⟩
    exact hAB t ht x hx.1 hs
  · simp only [h, ite_false]

end Paste

section Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

/-- The unit ball, seen from `z`. -/
def kz (z : E) : Set E := closedBall (-z) 1

/-- Its gauge. -/
def gz (z : E) (v : E) : ℝ := gauge (kz z) v

omit [NormedSpace ℝ E] in
theorem mem_kz {v : E} : v ∈ kz z ↔ ‖v + z‖ ≤ 1 := by
  simp [kz, mem_closedBall, dist_eq_norm]

omit [NormedSpace ℝ E] in
theorem kz_mem_nhds (hz : ‖z‖ < 1) : kz z ∈ nhds (0 : E) := by
  refine Filter.mem_of_superset (isOpen_ball.mem_nhds (x := 0) (s := ball (-z) 1) ?_)
    ball_subset_closedBall
  simpa [mem_ball, dist_eq_norm] using hz

theorem continuous_gz (hz : ‖z‖ < 1) : Continuous (gz z) :=
  continuous_gauge (convex_closedBall _ _) (kz_mem_nhds hz)

theorem gz_le_one_iff (hz : ‖z‖ < 1) {v : E} : gz z v ≤ 1 ↔ ‖v + z‖ ≤ 1 := by
  rw [← mem_kz]
  refine ⟨fun h => ?_, gauge_le_one_of_mem⟩
  have := mem_closure_of_gauge_le_one (convex_closedBall _ _)
    (mem_of_mem_nhds (kz_mem_nhds hz)) (absorbent_nhds_zero (kz_mem_nhds hz)) h
  rwa [isClosed_closedBall.closure_eq] at this

theorem norm_lt_of_gz_lt_one (hz : ‖z‖ < 1) {v : E} (h : gz z v < 1) : ‖v + z‖ < 1 := by
  obtain ⟨b, hb0, hb1, k, hk, rfl⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero (kz_mem_nhds hz)) h
  have hk' : ‖k + z‖ ≤ 1 := mem_kz.1 hk
  have : b • k + z = b • (k + z) + (1 - b) • z := by module
  rw [this]
  calc ‖b • (k + z) + (1 - b) • z‖ ≤ b * ‖k + z‖ + (1 - b) * ‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0.le, Real.norm_of_nonneg (by linarith)]
    _ < 1 := by nlinarith

theorem gz_pos (hz : ‖z‖ < 1) {v : E} (hv : v ≠ 0) : 0 < gz z v :=
  (gauge_pos (absorbent_nhds_zero (kz_mem_nhds hz))
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)).2 hv

theorem gz_lt_one_of_norm_lt {v : E} (h : ‖v + z‖ < 1) : gz z v < 1 := by
  refine interior_subset_gauge_lt_one (kz z) (ball_subset_interior_closedBall ?_)
  simpa [mem_ball, dist_eq_norm] using h

/-- The radial deformation from `z`: at time `1` it pushes a point out to the unit sphere. -/
def retr (z : E) (s : ℝ) (x : E) : E := z + ((1 - s) + s / gz z (x - z)) • (x - z)

theorem retr_zero (x : E) : retr z 0 x = x := by simp [retr]

theorem gz_sub_le (hz : ‖z‖ < 1) {x : E} (hx : x ∈ closedBall (0 : E) 1) : gz z (x - z) ≤ 1 :=
  (gz_le_one_iff hz).2 (by simpa using hx)

theorem gz_sub_eq_one (hz : ‖z‖ < 1) {x : E} (hx : x ∈ sphere (0 : E) 1) : gz z (x - z) = 1 := by
  refine le_antisymm (gz_sub_le hz (sphere_subset_closedBall hx)) (not_lt.1 fun h => ?_)
  have := norm_lt_of_gz_lt_one hz h
  simp only [sub_add_cancel] at this
  rw [mem_sphere_zero_iff_norm] at hx
  linarith

theorem retr_of_mem_sphere (hz : ‖z‖ < 1) (s : ℝ) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    retr z s x = x := by
  simp [retr, gz_sub_eq_one hz hx]

theorem gz_retr (hz : ‖z‖ < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : E} (hxz : x ≠ z) :
    gz z (retr z s x - z) = (1 - s) * gz z (x - z) + s := by
  have hg := gz_pos hz (sub_ne_zero.2 hxz)
  have hμ : 0 ≤ (1 - s) + s / gz z (x - z) :=
    add_nonneg (by linarith [hs.2]) (div_nonneg hs.1 hg.le)
  simp only [retr, add_sub_cancel_left]
  unfold gz at hg hμ ⊢
  rw [gauge_smul_of_nonneg hμ, smul_eq_mul, add_mul, div_mul_cancel₀ _ hg.ne']

theorem norm_retr_le (hz : ‖z‖ < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) (hxz : x ≠ z) : retr z s x ∈ closedBall (0 : E) 1 := by
  have h1 := gz_sub_le hz hx
  have h2 : gz z (retr z s x - z) ≤ 1 := by
    rw [gz_retr hz hs hxz]; nlinarith [hs.1, hs.2]
  have := (gz_le_one_iff hz).1 h2
  simpa using this

theorem retr_one_mem_sphere (hz : ‖z‖ < 1) {x : E} (hx : x ∈ closedBall (0 : E) 1)
    (hxz : x ≠ z) : retr z 1 x ∈ sphere (0 : E) 1 := by
  have hle := mem_closedBall_zero_iff.1 (norm_retr_le hz ⟨zero_le_one, le_rfl⟩ hx hxz)
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm hle (not_lt.1 fun h => ?_)
  have := gz_lt_one_of_norm_lt (z := z) (v := retr z 1 x - z) (by simpa using h)
  rw [gz_retr hz ⟨zero_le_one, le_rfl⟩ hxz] at this
  linarith

theorem continuousOn_retr (hz : ‖z‖ < 1) :
    ContinuousOn (fun p : ℝ × E => retr z p.1 p.2) (univ ×ˢ {x | x ≠ z}) := by
  have hg : ContinuousOn (fun p : ℝ × E => gz z (p.2 - z)) (univ ×ˢ {x | x ≠ z}) :=
    ((continuous_gz hz).comp (continuous_snd.sub continuous_const)).continuousOn
  have hd : ContinuousOn (fun p : ℝ × E => p.1 / gz z (p.2 - z)) (univ ×ˢ {x | x ≠ z}) :=
    continuous_fst.continuousOn.div hg fun p hp => (gz_pos hz (sub_ne_zero.2 hp.2)).ne'
  exact continuousOn_const.add (((continuous_const.sub continuous_fst).continuousOn.add hd).smul
    (continuous_snd.sub continuous_const).continuousOn)

end Retract

section Concentrate

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]

open Classical in
/-- **Concentration.** If `Ψ` and `Φ` map the closed unit ball into `Y` and agree on the unit
sphere, and `closedBall z ρ` lies in the open unit ball, then `Ψ` is homotopic in `Y`, rel the unit
sphere (where the homotopy is `Φ`), to a map equal to `Φ` off `ball z ρ`. -/
theorem exists_concentrate {z : E} {ρ : ℝ} (hρ : 0 < ρ) (hC : closedBall z ρ ⊆ ball 0 1)
    {Y : Set α} {Ψ Φ : E → α} (hΨ : ContinuousOn Ψ (closedBall 0 1))
    (hΨY : MapsTo Ψ (closedBall 0 1) Y) (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hΦY : MapsTo Φ (closedBall 0 1) Y) (hb : EqOn Ψ Φ (sphere 0 1)) :
    ∃ H : ℝ → E → α, IsHtpy H (closedBall 0 1) Y ∧ (∀ x ∈ closedBall (0 : E) 1, H 0 x = Ψ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, H t x = Φ x) ∧
      (∀ x ∈ closedBall (0 : E) 1, x ∉ ball z ρ → H 1 x = Φ x) := by
  have hz : ‖z‖ < 1 := mem_ball_zero_iff.1 (hC (mem_closedBall_self hρ.le))
  set S : Set E := closedBall 0 1 \ ball z ρ
  have hSz : ∀ x ∈ S, x ≠ z := fun x hx h => hx.2 (h ▸ mem_ball_self hρ)
  have hSc : IsClosed S := isClosed_closedBall.sdiff isOpen_ball
  have hr : IsHtpy (fun s x => retr z s x) S (closedBall 0 1) :=
    ⟨(continuousOn_retr hz).mono fun p hp => ⟨mem_univ _, hSz _ hp.2⟩,
      fun s hs x hx => norm_retr_le hz hs hx.1 (hSz x hx)⟩
  have h₁ := hr.comp_left hΨ hΨY
  have h₂ := (hr.comp_left hΦ hΦY).reparam (τ := fun s => 1 - s) (by fun_prop)
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hh := h₁.concat h₂ (fun x hx => by
    simp only [sub_zero]
    exact hb (retr_one_mem_sphere hz hx.1 (hSz x hx))) hSc
  set h := htpyConcat (fun s x => Ψ (retr z s x)) (fun s x => Φ (retr z (1 - s) x))
  have hh0 : ∀ x, h 0 x = Ψ x := fun x => by simp [h, retr_zero]
  have hh1 : ∀ x, h 1 x = Φ x := fun x => by simp [h, retr_zero]
  have hadd : Continuous fun u : E => z + u := continuous_const.add continuous_id
  have hK : IsHtpy (fun t u => h t (z + u)) (sphere 0 ρ) Y :=
    hh.comp_right hadd.continuousOn fun u hu => by
      have hu' : z + u ∈ sphere z ρ := by simpa [mem_sphere, dist_eq_norm] using hu
      exact ⟨ball_subset_closedBall (hC (sphere_subset_closedBall hu')),
        fun hb' => by simp [mem_ball] at hb' hu'; linarith⟩
  obtain ⟨G, hG, hG0, hGS⟩ := exists_hep_closedBall (E := E) hρ (φ := fun u => Ψ (z + u))
    (hΨ.comp hadd.continuousOn fun u hu => ball_subset_closedBall
      (hC (by simpa [mem_closedBall, dist_eq_norm] using hu)))
    (fun u hu => hΨY (ball_subset_closedBall
      (hC (by simpa [mem_closedBall, dist_eq_norm] using hu)))) hK
    (fun u _ => hh0 _)
  have hsub : closedBall z ρ ⊆ closedBall (0 : E) 1 := hC.trans ball_subset_closedBall
  refine ⟨fun t x => if x ∈ closedBall z ρ then G t (x - z) else h t x,
    IsHtpy.paste isClosed_closedBall hsub
      (hG.comp_right (continuous_id.sub continuous_const).continuousOn
        fun x hx => by simpa [mem_closedBall, dist_eq_norm] using hx) hh
      fun t ht x hx hxs => ?_, fun x hx => ?_, fun t ht x hx => ?_, fun x hx hxb => ?_⟩
  · rw [hGS t ht (x - z) (by simpa [mem_sphere, dist_eq_norm] using hxs), add_sub_cancel]
  · by_cases hxc : x ∈ closedBall z ρ
    · simp only [hxc, ite_true, hG0 _ (by simpa [mem_closedBall, dist_eq_norm] using hxc),
        add_sub_cancel]
    · simp only [hxc, ite_false, hh0]
  · have hxc : x ∉ closedBall z ρ := fun h' => by
      have := hC h'; rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at hx; linarith
    simp only [hxc, ite_false, h, htpyConcat]
    split_ifs
    · rw [retr_of_mem_sphere hz _ hx]; exact hb hx
    · rw [retr_of_mem_sphere hz _ hx]
  · by_cases hxc : x ∈ closedBall z ρ
    · simp only [hxc, ite_true]
      have hxs : x ∈ sphere z ρ := by rw [← closedBall_sdiff_ball]; exact ⟨hxc, hxb⟩
      rw [hGS 1 ⟨zero_le_one, le_rfl⟩ (x - z) (by simpa [mem_sphere, dist_eq_norm] using hxs),
        add_sub_cancel, hh1]
    · simp only [hxc, ite_false, hh1]

end Concentrate

end TopComb.MW.L4.LR
