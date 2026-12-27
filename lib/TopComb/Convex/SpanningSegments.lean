module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Crosspolytope

/-!
# The volume of a convex set that contains segments in all directions of a basis

If a convex set `Q` in an `n`-dimensional Euclidean space contains translates of the segments
`[0, dᵢ]` for a basis `d₁, …, dₙ`, then its volume is at least `|det (d₁, …, dₙ)| / n!`. This is the
volume of the crosspolytope with the diagonals `dᵢ`.

After a linear map the vectors `dᵢ` form an orthonormal basis. Steiner symmetrization in the
direction `dᵢ` preserves the volume, the convexity, the assumption on the segments and the
symmetries in the other coordinate hyperplanes. After `n` symmetrizations `Q` is symmetric with
respect to all coordinate hyperplanes, and then it contains the interior of the crosspolytope with
the vertices `± dᵢ / 2`.

## Main results

* `TopComb.ofReal_abs_det_div_factorial_le_volume`: the bound.

## References

* U. Betke, M. Henk, *Approximating the volume of convex bodies*, 1993
* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, p. 321
-/

public section

open Module Set Metric MeasureTheory TauCeti
open scoped RealInnerProductSpace ENNReal

namespace TopComb

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- A convex set with interior points that contains two points `p` and `p + e` contains such points
in its interior for every shorter vector. -/
private theorem exists_mem_interior_segment {Q : Set E} (hQ : Convex ℝ Q)
    (hi : (interior Q).Nonempty) {e : E}
    (hs : ∀ l : ℝ, 0 < l → l < 1 → ∃ p ∈ Q, p + l • e ∈ Q) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ p ∈ interior Q, p + l • e ∈ interior Q := by
  obtain ⟨z, hz⟩ := hi
  set m := (1 + l) / 2 with hm
  have hm0 : 0 < m := by linarith
  have hlm : l < m := by linarith
  obtain ⟨p, hp, hpm⟩ := hs m hm0 (by linarith)
  set θ := l / m with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hm0).2 hlm
  refine ⟨(1 - θ) • z + θ • p, hQ.combo_interior_self_mem_interior hz hp (by linarith) hθ0.le
    (by ring), ?_⟩
  have h1 := hQ.combo_interior_self_mem_interior hz hpm (sub_pos.2 hθ1) hθ0.le (by ring)
  have h2 : θ * m = l := div_mul_cancel₀ l hm0.ne'
  convert h1 using 1
  rw [smul_add, smul_smul, h2, add_assoc]

omit [Fintype ι] in
private theorem interior_nonempty_of_volume_ne_zero {Q : Set E} (hQ : Convex ℝ Q)
    (h : volume Q ≠ 0) : (interior Q).Nonempty := by
  rw [hQ.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  exact h (measure_mono_null (subset_affineSpan ℝ Q) (Measure.addHaar_affineSubspace volume _ hne))

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The projection of a point of the interior of `Q` along `e` lies in the Steiner symmetral. -/
private theorem sub_inner_smul_mem_steinerSymmetrization {Q : Set E} {e : E} (he : ‖e‖ = 1) {x : E}
    (hx : x ∈ interior Q) : x - ⟪e, x⟫ • e ∈ steinerSymmetrization e he Q := by
  have h1 : ⟪e, x - ⟪e, x⟫ • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  rw [mem_steinerSymmetrization_iff, h1, sub_eq_add_neg, ← neg_smul, volume_lineSection_add_smul]
  refine mem_eball_self (ENNReal.div_pos ?_ (by norm_num))
  have h2 : IsOpen {t : ℝ | x + t • e ∈ interior Q} := isOpen_interior.preimage (by fun_prop)
  exact ((h2.measure_pos volume ⟨0, by simpa using hx⟩).trans_le
    (measure_mono fun t (ht : x + t • e ∈ interior Q) ↦
      show x + t • e ∈ Q from interior_subset ht)).ne'

/-- One step of the symmetrization: a set with segments in all directions `bᵢ` that is symmetric
with respect to the hyperplanes `bᵢ^⊥` for `i ∈ s` is replaced by one with one more symmetry. -/
private theorem exists_symmetric_set (b : OrthonormalBasis ι ℝ E) {Q : Set E} (hQ : Convex ℝ Q)
    (hi : (interior Q).Nonempty)
    (hs : ∀ i, ∀ l : ℝ, 0 < l → l < 1 → ∃ p ∈ Q, p + l • b i ∈ Q) (s : Finset ι) :
    ∃ Q' : Set E, Convex ℝ Q' ∧ volume Q' = volume Q ∧
      (∀ i, ∀ l : ℝ, 0 < l → l < 1 → ∃ p ∈ Q', p + l • b i ∈ Q') ∧
        ∀ i ∈ s, ∀ x ∈ Q', x - (2 * ⟪b i, x⟫) • b i ∈ Q' := by
  classical
  have hvol : volume Q ≠ 0 :=
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
  induction s using Finset.induction_on with
  | empty => exact ⟨Q, hQ, rfl, hs, by simp⟩
  | insert j s hj ih =>
    obtain ⟨R, hR, hRv, hRs, hRr⟩ := ih
    have hRi := interior_nonempty_of_volume_ne_zero hR (hRv ▸ hvol)
    have he : ‖b j‖ = 1 := b.norm_eq_one j
    have hbij {i : ι} (hij : i ≠ j) : ⟪b i, b j⟫ = 0 ∧ ⟪b j, b i⟫ = 0 :=
      ⟨b.inner_eq_zero hij, b.inner_eq_zero hij.symm⟩
    refine ⟨steinerSymmetrization (b j) he R, convex_steinerSymmetrization _ he hR,
      (volume_steinerSymmetrization _ he (hR.nullMeasurableSet volume)).trans hRv, ?_, ?_⟩
    · intro i l hl0 hl1
      rcases eq_or_ne i j with rfl | hij
      · obtain ⟨p, hp, hpl⟩ := hRs i ((1 + l) / 2) (by linarith) (by linarith)
        set a := ⟪b i, p⟫
        have hsec : ENNReal.ofReal ((1 + l) / 2) ≤ volume {t : ℝ | p + t • b i ∈ R} := by
          have h1 : Icc 0 ((1 + l) / 2) ⊆ {t : ℝ | p + t • b i ∈ R} := by
            intro t ht
            have h2 : 0 < (1 + l) / 2 := by linarith
            have h3 := hR hp hpl (a := 1 - t / ((1 + l) / 2)) (b := t / ((1 + l) / 2))
              (sub_nonneg.2 ((div_le_one h2).2 ht.2)) (div_nonneg ht.1 h2.le) (by ring)
            change p + t • b i ∈ R
            convert h3 using 1
            rw [smul_add, smul_smul, div_mul_cancel₀ t h2.ne', ← add_assoc, ← add_smul,
              sub_add_cancel, one_smul]
          simpa using measure_mono (μ := volume) h1
        have hmem (u : ℝ) (hu : |u| ≤ l / 2) :
            p - a • b i + u • b i ∈ steinerSymmetrization (b i) he R := by
          have h1 : ⟪b i, p - a • b i + u • b i⟫ = u := by
            rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he]
            ring
          have h2 : p - a • b i + u • b i = p + (u - a) • b i := by module
          rw [mem_steinerSymmetrization_iff, h1, h2, volume_lineSection_add_smul, mem_eball,
            edist_zero_right, Real.eNorm_eq_ofReal_abs]
          refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_right hsec 2)
          rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (abs_nonneg u)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        refine ⟨_, hmem (-(l / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]), ?_⟩
        have h1 := hmem (l / 2) (by rw [abs_of_pos (by linarith)])
        convert h1 using 1
        module
      · obtain ⟨p, hp, hpl⟩ := exists_mem_interior_segment hR hRi (hRs i) hl0 hl1
        refine ⟨_, sub_inner_smul_mem_steinerSymmetrization he hp, ?_⟩
        have h1 := sub_inner_smul_mem_steinerSymmetrization he hpl
        rw [inner_add_right, real_inner_smul_right, (hbij hij).2, mul_zero, add_zero] at h1
        convert h1 using 1
        abel
    · intro i hi x hx
      rcases eq_or_ne i j with rfl | hij
      · rw [mem_steinerSymmetrization_iff] at hx ⊢
        have h1 : ⟪b i, x - (2 * ⟪b i, x⟫) • b i⟫ = -⟪b i, x⟫ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
          ring
        rw [h1, sub_eq_add_neg, ← neg_smul, volume_lineSection_add_smul]
        simpa [mem_eball, edist_zero_right] using hx
      · have hsi := Finset.mem_of_mem_insert_of_ne hi hij
        rw [mem_steinerSymmetrization_iff] at hx ⊢
        have h1 : ⟪b j, x - (2 * ⟪b i, x⟫) • b i⟫ = ⟪b j, x⟫ := by
          rw [inner_sub_right, real_inner_smul_right, (hbij hij).2]
          ring
        rw [h1]
        refine eball_subset_eball (ENNReal.div_le_div_right (measure_mono fun t ht ↦ ?_) 2) hx
        have h2 := hRr i hsi _ ht
        rw [inner_add_right, real_inner_smul_right, (hbij hij).1, mul_zero, add_zero] at h2
        change x - (2 * ⟪b i, x⟫) • b i + t • b j ∈ R
        convert h2 using 1
        abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex set that is symmetric with respect to all hyperplanes `bᵢ^⊥` and contains translates of
`l bᵢ` contains the crosspolytope with the vertices `± (l / 2) bᵢ`. -/
private theorem crosspolytope_subset (b : OrthonormalBasis ι ℝ E) {Q : Set E} (hQ : Convex ℝ Q)
    {l : ℝ} (hl : 0 < l) (hs : ∀ i, ∃ p ∈ Q, p + l • b i ∈ Q)
    (hr : ∀ i, ∀ x ∈ Q, x - (2 * ⟪b i, x⟫) • b i ∈ Q) (h0 : Q.Nonempty) :
    {x : E | ∑ i, 2 / l * |⟪b i, x⟫| ≤ 1} ⊆ Q := by
  classical
  -- Coordinates may be replaced by zero.
  have hproj (s : Finset ι) (x : E) (hx : x ∈ Q) : x - ∑ i ∈ s, ⟪b i, x⟫ • b i ∈ Q := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert j s hj ih =>
      set y := x - ∑ i ∈ s, ⟪b i, x⟫ • b i with hy
      have h1 : ⟪b j, y⟫ = ⟪b j, x⟫ := by
        rw [hy, inner_sub_right, inner_sum, Finset.sum_eq_zero, sub_zero]
        intro i hi
        rw [real_inner_smul_right, b.inner_eq_zero (ne_of_mem_of_not_mem hi hj).symm, mul_zero]
      have h2 := hQ ih (hr j y ih) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
      rw [h1] at h2
      rw [Finset.sum_insert hj]
      convert h2 using 1
      rw [hy]
      module
  have hsingle (i : ι) (x : E) (hx : x ∈ Q) : ⟪b i, x⟫ • b i ∈ Q := by
    have h1 := hproj (Finset.univ.erase i) x hx
    have h2 : ∑ j, ⟪b j, x⟫ • b j = x := by simpa [b.repr_apply_apply] using b.sum_repr x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    rwa [← eq_sub_iff_add_eq.2 h2] at h1
  have hzero : (0 : E) ∈ Q := by
    obtain ⟨x, hx⟩ := h0
    have h1 := hproj Finset.univ x hx
    have h2 : ∑ j, ⟪b j, x⟫ • b j = x := by simpa [b.repr_apply_apply] using b.sum_repr x
    rwa [h2, sub_self] at h1
  have hneg (i : ι) {t : ℝ} (ht : t • b i ∈ Q) : (-t) • b i ∈ Q := by
    have h1 := hr i _ ht
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one] at h1
    convert h1 using 1
    module
  have hle (i : ι) {t m : ℝ} (hm : m • b i ∈ Q) (htm : |t| ≤ |m|) : t • b i ∈ Q := by
    have hm' : |m| • b i ∈ Q := by
      rcases abs_choice m with h | h
      · rwa [h]
      · rw [h]
        exact hneg i hm
    have ht' : |t| • b i ∈ Q := by
      rcases (abs_nonneg m).eq_or_lt with h1 | h1
      · rw [le_antisymm (h1 ▸ htm) (abs_nonneg t), zero_smul]
        exact hzero
      · have h2 := hQ.smul_mem_of_zero_mem hzero hm' (t := |t| / |m|)
          ⟨by positivity, (div_le_one h1).2 htm⟩
        rwa [smul_smul, div_mul_cancel₀ _ h1.ne'] at h2
    rcases abs_choice t with h | h
    · rwa [h] at ht'
    · rw [h] at ht'
      simpa using hneg i ht'
  have hhalf (i : ι) {t : ℝ} (ht : |t| ≤ l / 2) : t • b i ∈ Q := by
    obtain ⟨p, hp, hpl⟩ := hs i
    have h1 := hsingle i p hp
    have h2 := hsingle i _ hpl
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow,
      mul_one] at h2
    set a := ⟪b i, p⟫
    rcases le_total 0 a with ha | ha
    · refine hle i h2 (ht.trans ?_)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rcases le_total (l / 2) |a| with h3 | h3
      · exact hle i h1 (ht.trans h3)
      · refine hle i h2 (ht.trans ?_)
        rw [abs_of_nonpos ha] at h3
        exact le_trans (by linarith) (le_abs_self _)
  intro x hx
  let w : ι → ℝ := fun i ↦ 2 / l * |⟪b i, x⟫|
  have hw (i) : 0 ≤ w i := by positivity
  let z : ι → E := fun i ↦ (l / 2 * SignType.sign ⟪b i, x⟫) • b i
  have hz (i) : z i ∈ Q := hhalf i (by
    rw [abs_mul, abs_of_pos (by linarith)]
    refine mul_le_of_le_one_right (by linarith) ?_
    rcases lt_trichotomy ⟪b i, x⟫ 0 with h | h | h <;> simp [h])
  have hwz : ∑ i, w i • z i = x := by
    have h2 : ∑ j, ⟪b j, x⟫ • b j = x := by simpa [b.repr_apply_apply] using b.sum_repr x
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    have h3 := sign_mul_abs ⟪b i, x⟫
    calc 2 / l * |⟪b i, x⟫| * (l / 2 * SignType.sign ⟪b i, x⟫)
        = SignType.sign ⟪b i, x⟫ * |⟪b i, x⟫| := by field_simp
      _ = _ := h3
  have hsum : ∑ i, w i ≤ 1 := hx
  have hmem := hQ.sum_mem (t := (Finset.univ : Finset (Option ι)))
    (w := fun i ↦ i.elim (1 - ∑ i, w i) w) (z := fun i ↦ i.elim 0 z)
    (fun i _ ↦ by
      cases i with
      | none => simpa using hsum
      | some i => exact hw i)
    (by simp [Fintype.sum_option])
    (fun i _ ↦ by
      cases i with
      | none => exact hzero
      | some i => exact hz i)
  simpa [Fintype.sum_option, hwz] using hmem

/-- The bound for an orthonormal basis: a convex set that contains translates of the segments
`[0, bᵢ]` has volume at least `1 / n!`. -/
private theorem ofReal_inv_factorial_le_volume (b : OrthonormalBasis ι ℝ E) {Q : Set E}
    (hQ : Convex ℝ Q) (hi : (interior Q).Nonempty) (hs : ∀ i, ∃ p ∈ Q, p + b i ∈ Q) :
    ENNReal.ofReal ((Fintype.card ι).factorial : ℝ)⁻¹ ≤ volume Q := by
  classical
  have hs' (i) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) : ∃ p ∈ Q, p + l • b i ∈ Q := by
    obtain ⟨p, hp, hpb⟩ := hs i
    refine ⟨p, hp, ?_⟩
    convert hQ hp hpb (a := 1 - l) (b := l) (by linarith) hl0.le (by ring) using 1
    module
  obtain ⟨R, hR, hRv, hRs, hRr⟩ := exists_symmetric_set b hQ hi hs' Finset.univ
  have hRne : R.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [hRv]
    exact ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
  have key (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (l ^ Fintype.card ι * ((Fintype.card ι).factorial : ℝ)⁻¹) ≤ volume Q := by
    have h1 := measure_mono (μ := volume) (crosspolytope_subset b hR hl.1
      (fun i ↦ hRs i l hl.1 hl.2) (fun i ↦ hRr i (Finset.mem_univ i)) hRne)
    have h2 := b.volume_weighted_crosspolytope b.toBasis (fun _ ↦ 2 / l)
      (fun _ ↦ div_pos two_pos hl.1)
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply] at h2
    rw [h2, hRv] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    have h3 : b.toBasis.det b.toBasis = 1 := b.toBasis.det_self
    rw [h3, abs_one, Finset.prod_const, Finset.card_univ, div_pow]
    have := hl.1.ne'
    field_simp
  have hlim : Filter.Tendsto
      (fun l : ℝ ↦ ENNReal.ofReal (l ^ Fintype.card ι * ((Fintype.card ι).factorial : ℝ)⁻¹))
      (nhdsWithin 1 (Iio 1)) (nhds (ENNReal.ofReal ((Fintype.card ι).factorial : ℝ)⁻¹)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Continuous fun l : ℝ ↦ l ^ Fintype.card ι * ((Fintype.card ι).factorial : ℝ)⁻¹ := by
      fun_prop
    exact (h1.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with l hl using key l hl

/-- **Volume of a convex set with segments in the directions of a basis.** If a convex set `Q` in an
`n`-dimensional Euclidean space contains translates of the segments `[0, dᵢ]` for the vectors of a
basis `d₁, …, dₙ`, then its volume is at least `|det (d₁, …, dₙ)| / n!`. The bound is attained by
the crosspolytopes with the diagonals `dᵢ`. -/
theorem ofReal_abs_det_div_factorial_le_volume [DecidableEq ι] (o : OrthonormalBasis ι ℝ E)
    (d : Basis ι ℝ E) {Q : Set E} (hQ : Convex ℝ Q) (hne : Q.Nonempty)
    (hs : ∀ i, ∃ p ∈ Q, p + d i ∈ Q) :
    ENNReal.ofReal (|o.toBasis.det d| / (Fintype.card ι).factorial) ≤ volume Q := by
  have hi : (interior Q).Nonempty := by
    rw [hQ.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne), eq_top_iff,
      ← d.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpd⟩ := hs i
    simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hpd)
      (subset_affineSpan ℝ Q hp)
  let A : E ≃ₗ[ℝ] E := o.toBasis.equiv d (Equiv.refl ι)
  have hA (i) : A (o i) = d i := by
    rw [← o.coe_toBasis]
    simp only [A, Basis.equiv_apply, Equiv.refl_apply]
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = o.toBasis.det d := by
    have h := o.toBasis.det_comp (A : E →ₗ[ℝ] E) o.toBasis
    rw [o.toBasis.det_self, mul_one] at h
    rw [← h]
    congr 1
    funext i
    simp [hA]
  have hi' : (interior ((A : E →ₗ[ℝ] E) ⁻¹' Q)).Nonempty := by
    obtain ⟨z, hz⟩ := hi
    refine ⟨A.symm z, preimage_interior_subset_interior_preimage
      (LinearMap.continuous_of_finiteDimensional (A : E →ₗ[ℝ] E)) ?_⟩
    simpa using hz
  have h1 := ofReal_inv_factorial_le_volume o (hQ.linear_preimage (A : E →ₗ[ℝ] E)) hi' fun i ↦ by
      obtain ⟨p, hp, hpd⟩ := hs i
      exact ⟨A.symm p, by simpa using hp, by simpa [hA] using hpd⟩
  have h2 : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := A.isUnit_det'.ne_zero
  rw [Measure.addHaar_preimage_linearMap volume h2, hdet] at h1
  rw [hdet] at h2
  calc ENNReal.ofReal (|o.toBasis.det d| / (Fintype.card ι).factorial)
      = ENNReal.ofReal |o.toBasis.det d| * ENNReal.ofReal ((Fintype.card ι).factorial : ℝ)⁻¹ := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv]
    _ ≤ ENNReal.ofReal |o.toBasis.det d| * (ENNReal.ofReal |(o.toBasis.det d)⁻¹| * volume Q) := by
        gcongr
    _ = volume Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ h2,
          abs_one, ENNReal.ofReal_one, one_mul]

end TopComb
