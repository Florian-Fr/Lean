module

public import Mathlib.Analysis.Convex.Join
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Chapter 12: The Brunn–Minkowski inequality

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.2, pp. 296–301.

`slice C t` is the slice of `C ⊆ ℝ^(n+1)` by the hyperplane on which the first coordinate is `t`. It
is regarded as a subset of `ℝ^n`. -/

@[expose] public section

open MeasureTheory

open scoped ENNReal Pointwise

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- The slice of `C` by the hyperplane `{x₁ = t}` (p. 296), as a subset of `ℝ^n`. -/
def slice (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | WithLp.toLp 2 (Fin.cons t y : Fin (n + 1) → ℝ) ∈ C}

/-- The equivalent radius of `C` at `t` (p. 297): `r(t) = R_n v(t)^(1/n)`, where `v(t)` is the
volume of the slice and `R_n` is the radius of a ball of volume `1` in `ℝ^n`. -/
noncomputable def equivalentRadius (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (t : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (-(n : ℝ)⁻¹) *
    volume.real (slice C t) ^ (n : ℝ)⁻¹

/-- **The equivalent radius** (pp. 296–297): for `n ≥ 1` the ball of radius `r(t)` in `ℝ^n` has the
same volume as the slice of `C` at `t`. -/
theorem page_297_equivalent_radius (hn : 1 ≤ n) (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (t : ℝ) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (equivalentRadius C t)) =
      volume.real (slice C t) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : n ≠ 0 := by omega
  have hb : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hr : 0 ≤ equivalentRadius C t := by
    unfold equivalentRadius
    positivity
  rw [Measure.addHaar_real_closedBall _ _ hr, finrank_euclideanSpace_fin, equivalentRadius, mul_pow,
    Real.rpow_neg hb.le, inv_pow, Real.rpow_inv_natCast_pow hb.le hn0,
    Real.rpow_inv_natCast_pow measureReal_nonneg hn0]
  field_simp

/-- The set `C` in the coordinates `(t, y)`. -/
private theorem slice_eq (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ s : Set (ℝ × EuclideanSpace ℝ (Fin n)), (∀ t, Prod.mk t ⁻¹' s = slice C t) ∧
      Prod.fst '' s = (fun x => x 0) '' C ∧ (Convex ℝ C → Convex ℝ s) := by
  let L : ℝ × EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }
  refine ⟨L ⁻¹' C, fun t => rfl, ?_, fun h => h.linear_preimage L⟩
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨L p, hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x 0, WithLp.toLp 2 fun i => x i.succ), ?_, rfl⟩
    have : L (x 0, WithLp.toLp 2 fun i => x i.succ) = x := by
      ext i
      refine Fin.cases rfl (fun i => rfl) i
    rwa [Set.mem_preimage, this]

/-- **Theorem 12.2.2** (p. 297), the Brunn–Minkowski inequality: `vol(A + B)^(1/n) ≥ vol(A)^(1/n) +
vol(B)^(1/n)` for nonempty compact sets `A` and `B` in `ℝ^n`, `n ≥ 1`. -/
theorem theorem_12_2_2 (hn : 1 ≤ n) {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAc : IsCompact A) (hBc : IsCompact B) :
    volume.real A ^ (1 / n : ℝ) + volume.real B ^ (1 / n : ℝ) ≤
      volume.real (A + B) ^ (1 / n : ℝ) := by
  have h := TauCeti.volume_real_rpow_add_volume_real_rpow_le (by simp; omega) hA hB
    hBc.measurableSet.nullMeasurableSet (hAc.add hBc).measure_lt_top.ne
  simpa using h

private theorem volume_slice_ne_top {C : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC : IsCompact C) (t : ℝ) : volume (slice C t) ≠ ∞ := by
  let π : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun x =>
    WithLp.toLp 2 fun i => x i.succ
  have hπ : Continuous π := by fun_prop
  have h : slice C t ⊆ π '' C := fun y hy => ⟨_, hy, rfl⟩
  exact ((measure_mono h).trans_lt (hC.image hπ).measure_lt_top).ne

/-- **Theorem 12.2.1** (p. 297), Brunn's inequality for slice volumes. Let `C` be a compact convex
set in `ℝ^(n+1)`, `n ≥ 1`, and let `v(t)` be the volume of the slice of `C` at `t`. The function
`v(t)^(1/n)`, and so the equivalent radius `r(t)`, is concave on the projection of `C` on the first
axis. It follows that `v(t) ≥ min (v(t₁)) (v(t₂))` for `t₁ < t < t₂`. -/
theorem theorem_12_2_1 (hn : 1 ≤ n) {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : Convex ℝ C)
    (hCc : IsCompact C) :
    ConcaveOn ℝ ((fun x => x 0) '' C) (fun t => volume.real (slice C t) ^ (1 / n : ℝ)) ∧
      ConcaveOn ℝ ((fun x => x 0) '' C) (equivalentRadius C) ∧
      ∀ t₁ t t₂, t₁ < t → t < t₂ →
        min (volume.real (slice C t₁)) (volume.real (slice C t₂)) ≤ volume.real (slice C t) := by
  obtain ⟨s, h1, h2, h3⟩ := slice_eq C
  have h4 := (h3 hC).concaveOn_volume_real_preimage_prodMk_rpow
    fun t => by rw [h1]; exact volume_slice_ne_top hCc t
  simp only [h1, h2, finrank_euclideanSpace_fin] at h4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by simpa only [one_div] using h4, ?_, fun t₁ t t₂ h5 h6 => ?_⟩
  · exact h4.smul (by positivity)
  · by_cases ht₁ : t₁ ∈ (fun x => x 0) '' C
    · by_cases ht₂ : t₂ ∈ (fun x => x 0) '' C
      · have h7 := h4.min_le_of_mem_Icc ht₁ ht₂ ⟨h5.le, h6.le⟩
        by_contra! h8
        obtain ⟨h9, h10⟩ := lt_min_iff.1 h8
        exact absurd h7 (not_le.2 (lt_min
          (Real.rpow_lt_rpow measureReal_nonneg h9 (inv_pos.2 hn0))
          (Real.rpow_lt_rpow measureReal_nonneg h10 (inv_pos.2 hn0))))
      · have : slice C t₂ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => ht₂ ⟨_, hy, rfl⟩
        rw [this]
        exact (min_le_right _ _).trans (by simp)
    · have : slice C t₁ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => ht₁ ⟨_, hy, rfl⟩
      rw [this]
      exact (min_le_left _ _).trans (by simp)

/-- **From the Brunn–Minkowski inequality to slices** (pp. 297–298). If the nonempty convex sets `A`
and `B` of `ℝ^n` are placed in the hyperplanes `{x₁ = 0}` and `{x₁ = 1}` of `ℝ^(n+1)`, then the
slice of the convex hull of the union at `t ∈ [0, 1]` is `(1 - t) A + t B`. -/
theorem page_297_slices {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    slice (convexHull ℝ
      ((fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (Fin.cons 0 y : Fin (n + 1) → ℝ)) '' A ∪
        (fun y : EuclideanSpace ℝ (Fin n) =>
          WithLp.toLp 2 (Fin.cons 1 y : Fin (n + 1) → ℝ)) '' B)) t = (1 - t) • A + t • B := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun c y =>
    WithLp.toLp 2 (Fin.cons c y : Fin (n + 1) → ℝ)
  have hψ : ∀ a b c c' : ℝ, ∀ y z, a • ψ c y + b • ψ c' z =
      ψ (a * c + b * c') (a • y + b • z) := fun a b c c' y z => by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [ψ]
  have hconv : ∀ (c : ℝ) {S : Set (EuclideanSpace ℝ (Fin n))},
      Convex ℝ S → Convex ℝ (ψ c '' S) := by
    rintro c S hS _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    refine ⟨a • y + b • z, hS hy hz ha hb hab, ?_⟩
    rw [hψ, ← add_mul, hab, one_mul]
  change slice (convexHull ℝ (ψ 0 '' A ∪ ψ 1 '' B)) t = _
  rw [convexHull_union (hA0.image _) (hB0.image _), (hconv 0 hA).convexHull_eq,
    (hconv 1 hB).convexHull_eq]
  ext y
  rw [Set.mem_add]
  constructor
  · intro hy
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, u, v, hu, hv, huv, h⟩ := mem_convexJoin.1 hy
    rw [hψ] at h
    have h0 : u * 0 + v * 1 = t := congrArg (fun x => x 0) h
    have h1 : u • a + v • b = y := by
      ext i
      exact congrArg (fun x => x i.succ) h
    obtain rfl : v = t := by linarith
    obtain rfl : u = 1 - v := by linarith
    exact ⟨_, Set.smul_mem_smul_set ha, _, Set.smul_mem_smul_set hb, h1⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine mem_convexJoin.2 ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, 1 - t, t, by linarith [ht.2], ht.1,
      by ring, ?_⟩
    rw [hψ]
    simp [ψ]

/-- **The Prékopa–Leindler inequality** (p. 300). Let `0 < t < 1`, and let `f`, `g`, `h` be
nonnegative measurable functions on `ℝ^n` with `h((1 - t) x + t y) ≥ f(x)^(1 - t) g(y)^t` for all
`x`, `y`. Then `∫ h ≥ (∫ f)^(1 - t) (∫ g)^t`. Only `h` has to be measurable; for the
other functions the lower integral is taken. The values and the integrals may be infinite. -/
theorem page_300_prekopa_leindler {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : Measurable h)
    (hfg : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have h1 := TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin n)) ht0.le ht1.le
  exact h1.lintegral ht0.le ht1.le hh.aemeasurable hfg

/-- **The dimension-free form of the Brunn–Minkowski inequality** (p. 300):
`vol((1 - t) A + t B) ≥ vol(A)^(1 - t) vol(B)^t` for measurable sets `A`, `B` in `ℝ^n` and
`0 < t < 1`. -/
theorem page_300_dimension_free {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    volume A ^ (1 - t) * volume B ^ t ≤ volume ((1 - t) • A + t • B) :=
  TauCeti.volume_rpow_mul_volume_rpow_le hB.nullMeasurableSet ht0 ht1

end LecturesOnDiscreteGeometry
