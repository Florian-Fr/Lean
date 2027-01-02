import SphericalRips.RipsStackTransY
import SphericalRips.RipsStackFacet

/-!
# Radial parametrization of balancing polygons

Manuscript, proof of Proposition `prop:stacksphere`, second paragraph: "Along the path, transport
the polygon of weights … The vertices are balancing weights of positive bases, which depend
continuously on the tuple, so this transport is continuous and preserves the boundaries."

We transport by radial projection from the centre instead of barycentric subdivisions. Let
`x : ι → ℝ^m` be a labeled tuple, `c` a weight vector with all coordinates positive and sum one
(the centre of `P(x)`), and `u₁, u₂` two weight vectors with sum zero such that
`T s = s₀ u₁ + s₁ u₂` is injective on `ℝ²` (the frame). With the gauge
`γ(w) = maxᵢ (-wᵢ / cᵢ)` of `P(x) - c` along the plane of `u₁, u₂`, the radial map of the unit disk
`D ⊂ ℝ²` is

  `Φ(s) = c + ‖s‖ • T s / γ(T s)`  (`radMap`).

* `radMap_nonneg`, `sum_radMap`: `Φ(s)` is a weight vector (nonnegative, sum one) for `‖s‖ ≤ 1`;
* `radMap_pos_of_lt`, `exists_radMap_eq_zero`: some coordinate of `Φ(s)` vanishes iff `‖s‖ = 1`;
* `norm_radMap_sub_le`: `‖Φ(s) - c‖ ≤ ‖s‖`, which gives joint continuity in `s` and in the data
  at the centre (`continuous_radMap_fam`);
* `radMap_injective`, `exists_radMap_eq`: `Φ` is injective, and maps `D` onto the weight vectors
  `p` with `p - c` in the plane of the frame.

For a tuple `x` with two positive bases `B₁ ≠ B₂` missing a common label `k` (two adjacent
vertices of `P(x)`), the centre is the balancing tilt `cenW x` of the uniform vector and the frame
is `vtxW x Bⱼ - cenW x`, `vtxW x B` the balancing vector of `B` (`PolyFrame`); these depend
continuously on `x` as long as the `Bⱼ` stay positive bases, so that the radial map `polyMap`
is jointly continuous along such families (`continuous_polyMap_fam`), the frame is injective
(`frameL_poly_injective`), and when `P(x)` has dimension two the radial map is onto `P(x)`
(`exists_polyMap_eq`).
-/

noncomputable section

open Finset Topology Filter Module
open SphericalRips.Law SphericalRips.AttHom

namespace SphericalRips.StackTrans

/-! ### The frame and the gauge -/

section Alg

variable {ι : Type} [Fintype ι]

/-- The linear frame `s ↦ s₀ u₁ + s₁ u₂` of the plane of `P(x)`. -/
def frameL (u₁ u₂ : ι → ℝ) : Eu 2 →ₗ[ℝ] (ι → ℝ) where
  toFun s := s 0 • u₁ + s 1 • u₂
  map_add' s t := by
    simp only [PiLp.add_apply, add_smul]; abel
  map_smul' a s := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

omit [Fintype ι] in
theorem frameL_apply (u₁ u₂ : ι → ℝ) (s : Eu 2) : frameL u₁ u₂ s = s 0 • u₁ + s 1 • u₂ := rfl

theorem sum_frameL {u₁ u₂ : ι → ℝ} (h₁ : ∑ i, u₁ i = 0) (h₂ : ∑ i, u₂ i = 0) (s : Eu 2) :
    ∑ i, frameL u₁ u₂ s i = 0 := by
  simp only [frameL_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, h₁, h₂, mul_zero, add_zero]

variable [Nonempty ι]

/-- The gauge `γ(w) = maxᵢ (-wᵢ / cᵢ)` of `P - c`. -/
def radG (c w : ι → ℝ) : ℝ := univ.sup' univ_nonempty fun i => -w i / c i

theorem le_radG (c w : ι → ℝ) (i : ι) : -w i / c i ≤ radG c w :=
  le_sup' (fun i => -w i / c i) (mem_univ i)

theorem exists_radG_eq (c w : ι → ℝ) : ∃ i, radG c w = -w i / c i := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => -w i / c i
  exact ⟨i, hi⟩

theorem radG_smul (c w : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : radG c (a • w) = a * radG c w := by
  apply le_antisymm
  · refine (sup'_le_iff _ _).2 fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (le_radG c w i) ha
    simp only [Pi.smul_apply, smul_eq_mul]
    calc -(a * w i) / c i = a * (-w i / c i) := by ring
      _ ≤ _ := this
  · obtain ⟨i, hi⟩ := exists_radG_eq c w
    rw [hi]
    calc a * (-w i / c i) = -(a • w) i / c i := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ _ := le_radG c _ i

variable {c : ι → ℝ} (hc : ∀ i, 0 < c i)
include hc

/-- The gauge is positive on nonzero vectors of sum zero. -/
theorem radG_pos {w : ι → ℝ} (hw : w ≠ 0) (hs : ∑ i, w i = 0) : 0 < radG c w := by
  by_contra hle
  push Not at hle
  have hnn : ∀ i, 0 ≤ w i := fun i => by
    have h1 := (le_radG c w i).trans hle
    have h2 := hc i
    rw [div_le_iff₀ h2, zero_mul] at h1
    linarith
  have h0 : ∀ i, w i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 hs i (mem_univ i)
  exact hw (funext h0)

/-- `c + w / γ(w)` is nonnegative. -/
theorem add_div_radG_nonneg {w : ι → ℝ} (hg : 0 < radG c w) (i : ι) :
    0 ≤ c i + w i / radG c w := by
  have h1 : -w i ≤ radG c w * c i := by
    have := le_radG c w i; rwa [div_le_iff₀ (hc i)] at this
  have : c i + w i / radG c w = (radG c w * c i + w i) / radG c w := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) hg.le

omit hc in
/-- **The radial map** `Φ(s) = c + ‖s‖ • T s / γ(T s)` of the unit disk onto `P(x)`. -/
def radMap (c u₁ u₂ : ι → ℝ) (s : Eu 2) : ι → ℝ :=
  c + (‖s‖ / radG c (frameL u₁ u₂ s)) • frameL u₁ u₂ s

omit hc in
theorem radMap_zero (c u₁ u₂ : ι → ℝ) : radMap c u₁ u₂ 0 = c := by
  simp [radMap]

variable {u₁ u₂ : ι → ℝ} (h₁ : ∑ i, u₁ i = 0) (h₂ : ∑ i, u₂ i = 0)
  (hT : Function.Injective (frameL u₁ u₂))
include h₁ h₂ hT

theorem radG_frameL_pos {s : Eu 2} (hs : s ≠ 0) : 0 < radG c (frameL u₁ u₂ s) :=
  radG_pos hc (fun h => hs (hT (h.trans (map_zero _).symm))) (sum_frameL h₁ h₂ s)

omit hc h₁ h₂ hT in
/-- `Φ(s) = (1 - ‖s‖) c + ‖s‖ (c + T s / γ(T s))`. -/
theorem radMap_apply_eq (s : Eu 2) (i : ι) :
    radMap c u₁ u₂ s i = (1 - ‖s‖) * c i +
      ‖s‖ * (c i + frameL u₁ u₂ s i / radG c (frameL u₁ u₂ s)) := by
  simp only [radMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem radMap_nonneg {s : Eu 2} (hs : ‖s‖ ≤ 1) (i : ι) : 0 ≤ radMap c u₁ u₂ s i := by
  by_cases h0 : s = 0
  · rw [h0, radMap_zero]; exact (hc i).le
  rw [radMap_apply_eq s]
  have := add_div_radG_nonneg hc (radG_frameL_pos hc h₁ h₂ hT h0) i
  have := hc i
  have := norm_nonneg s
  nlinarith

theorem radMap_pos_of_lt {s : Eu 2} (hs : ‖s‖ < 1) (i : ι) : 0 < radMap c u₁ u₂ s i := by
  by_cases h0 : s = 0
  · rw [h0, radMap_zero]; exact hc i
  rw [radMap_apply_eq s]
  have := add_div_radG_nonneg hc (radG_frameL_pos hc h₁ h₂ hT h0) i
  have := hc i
  have := norm_nonneg s
  nlinarith

theorem exists_radMap_eq_zero {s : Eu 2} (hs : ‖s‖ = 1) : ∃ i, radMap c u₁ u₂ s i = 0 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := radG_frameL_pos hc h₁ h₂ hT h0
  obtain ⟨i, hi⟩ := exists_radG_eq c (frameL u₁ u₂ s)
  refine ⟨i, ?_⟩
  simp only [radMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs]
  rw [hi]
  have := (hc i).ne'
  have hw : frameL u₁ u₂ s i ≠ 0 := by
    intro hw; rw [hi, hw] at hg; simp at hg
  field_simp
  ring

theorem radMap_eq_zero_iff {s : Eu 2} (hs : ‖s‖ ≤ 1) :
    (∃ i, radMap c u₁ u₂ s i = 0) ↔ ‖s‖ = 1 := by
  refine ⟨fun ⟨i, hi⟩ => ?_, exists_radMap_eq_zero hc h₁ h₂ hT⟩
  by_contra hne
  exact (radMap_pos_of_lt hc h₁ h₂ hT (lt_of_le_of_ne hs hne) i).ne' hi

omit hT hc in
theorem sum_radMap (hc1 : ∑ i, c i = 1) (s : Eu 2) : ∑ i, radMap c u₁ u₂ s i = 1 := by
  simp only [radMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_frameL h₁ h₂, mul_zero, add_zero, hc1]

/-- `‖Φ(s) - c‖ ≤ ‖s‖`. -/
theorem norm_radMap_sub_le (hc1 : ∑ i, c i = 1) (s : Eu 2) :
    ‖radMap c u₁ u₂ s - c‖ ≤ ‖s‖ := by
  by_cases h0 : s = 0
  · rw [h0, radMap_zero, sub_self, norm_zero, norm_zero]
  set w := frameL u₁ u₂ s
  have hg := radG_frameL_pos hc h₁ h₂ hT h0
  have hnn := add_div_radG_nonneg hc hg (w := w)
  have hsum : ∑ i, (c i + w i / radG c w) = 1 := by
    rw [sum_add_distrib, ← sum_div, sum_frameL h₁ h₂, zero_div, add_zero, hc1]
  have hle : ∀ i, |w i / radG c w| ≤ 1 := by
    intro i
    have hci : c i ≤ 1 := by
      rw [← hc1]; exact single_le_sum (fun j _ => (hc j).le) (mem_univ i)
    have hup : c i + w i / radG c w ≤ 1 := by
      rw [← hsum]; exact single_le_sum (fun j _ => hnn j) (mem_univ i)
    rw [abs_le]
    constructor <;> nlinarith [hnn i, hc i]
  have : radMap c u₁ u₂ s - c = ‖s‖ • (radG c w)⁻¹ • w := by
    simp only [radMap, add_sub_cancel_left, smul_smul, div_eq_mul_inv]
    rfl
  rw [this, norm_smul, norm_norm]
  refine mul_le_of_le_one_right (norm_nonneg s) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div]
  exact hle i

/-- The radial map is injective. -/
theorem radMap_injective : Function.Injective (radMap c u₁ u₂) := by
  intro s s' hss
  have hR : (‖s‖ / radG c (frameL u₁ u₂ s)) • frameL u₁ u₂ s =
      (‖s'‖ / radG c (frameL u₁ u₂ s')) • frameL u₁ u₂ s' := by
    simpa only [radMap, add_right_inj] using hss
  have hpos : ∀ t : Eu 2, t ≠ 0 → 0 < ‖t‖ / radG c (frameL u₁ u₂ t) := fun t ht =>
    div_pos (norm_pos_iff.2 ht) (radG_frameL_pos hc h₁ h₂ hT ht)
  have hne : ∀ t : Eu 2, t ≠ 0 → (‖t‖ / radG c (frameL u₁ u₂ t)) • frameL u₁ u₂ t ≠ 0 :=
    fun t ht h => by
      rcases smul_eq_zero.1 h with h | h
      · exact (hpos t ht).ne' h
      · exact ht (hT (h.trans (map_zero _).symm))
  by_cases h0 : s = 0
  · by_cases h0' : s' = 0
    · rw [h0, h0']
    · exact absurd (hR.symm.trans (by rw [h0]; simp)) (hne s' h0')
  by_cases h0' : s' = 0
  · exact absurd (hR.trans (by rw [h0']; simp)) (hne s h0)
  set a := ‖s‖ / radG c (frameL u₁ u₂ s)
  set a' := ‖s'‖ / radG c (frameL u₁ u₂ s')
  have ha := hpos s h0
  have ha' := hpos s' h0'
  have hs' : s' = (a / a') • s := by
    apply hT
    rw [map_smul]
    have : frameL u₁ u₂ s' = (a'⁻¹ * a) • frameL u₁ u₂ s := by
      rw [mul_smul, hR, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
    rw [this, div_eq_inv_mul]
  have hl : 0 < a / a' := div_pos ha ha'
  have ha'' : a' = a := by
    change ‖s'‖ / radG c (frameL u₁ u₂ s') = a
    rw [hs', norm_smul, map_smul, radG_smul c _ hl.le, Real.norm_of_nonneg hl.le,
      mul_div_mul_left _ _ hl.ne']
  rw [hs', ha'', div_self ha.ne', one_smul]

/-- The radial map is onto the weight vectors `p ≥ 0` with `p - c` in the plane of the
frame. -/
theorem exists_radMap_eq {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {s₀ : Eu 2}
    (hs₀ : frameL u₁ u₂ s₀ = p - c) : ∃ s : Eu 2, ‖s‖ ≤ 1 ∧ radMap c u₁ u₂ s = p := by
  by_cases h0 : s₀ = 0
  · refine ⟨0, by simp, ?_⟩
    rw [radMap_zero]
    rw [h0, map_zero] at hs₀
    exact (sub_eq_zero.1 hs₀.symm).symm
  set w := frameL u₁ u₂ s₀
  have hg := radG_frameL_pos hc h₁ h₂ hT h0
  have hg1 : radG c w ≤ 1 := by
    refine (sup'_le_iff _ _).2 fun i _ => ?_
    rw [div_le_iff₀ (hc i), one_mul]
    have := hp i
    have : w i = p i - c i := by rw [hs₀]; rfl
    linarith
  have hn := norm_pos_iff.2 h0
  set a := radG c w / ‖s₀‖
  have ha : 0 < a := div_pos hg hn
  refine ⟨a • s₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc a * ‖s₀‖ = radG c w := div_mul_cancel₀ _ hn.ne'
      _ ≤ 1 := hg1
  · have e1 : frameL u₁ u₂ (a • s₀) = a • w := map_smul _ _ _
    simp only [radMap]
    rw [norm_smul, Real.norm_of_nonneg ha.le, e1, radG_smul c _ ha.le, smul_smul]
    have : a * ‖s₀‖ / (a * radG c w) * a = 1 := by
      simp only [a]; field_simp; exact div_self hg.ne'
    rw [this, one_smul, hs₀, add_sub_cancel]

end Alg

/-! ### Continuity in families -/

section Fam

variable {ι : Type} [Fintype ι] [Nonempty ι] {T : Type} [TopologicalSpace T]
  {c u₁ u₂ : T → ι → ℝ}

omit [Fintype ι] [Nonempty ι] in
theorem continuous_frameL_fam (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) :
    Continuous fun q : T × Eu 2 => frameL (u₁ q.1) (u₂ q.1) q.2 := by
  simp only [frameL_apply]
  have h0 : Continuous fun s : Eu 2 => s 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun s : Eu 2 => s 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact ((h0.comp continuous_snd).smul (hu₁.comp continuous_fst)).add
    ((h1.comp continuous_snd).smul (hu₂.comp continuous_fst))

theorem continuous_radG_fam (hc : Continuous c) (hpos : ∀ t i, 0 < c t i) {W : T × Eu 2 → ι → ℝ}
    (hW : Continuous W) : Continuous fun q : T × Eu 2 => radG (c q.1) (W q) := by
  unfold radG
  refine Continuous.finset_sup'_apply univ_nonempty fun i _ => ?_
  exact ((continuous_apply i).comp hW).neg.div ((continuous_apply i).comp
    (hc.comp continuous_fst)) fun q => (hpos q.1 i).ne'

/-- **The radial maps of a continuous family of centres and frames are jointly continuous.** -/
theorem continuous_radMap_fam (hc : Continuous c) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hpos : ∀ t i, 0 < c t i) (hc1 : ∀ t, ∑ i, c t i = 1) (h₁ : ∀ t, ∑ i, u₁ t i = 0)
    (h₂ : ∀ t, ∑ i, u₂ t i = 0) (hT : ∀ t, Function.Injective (frameL (u₁ t) (u₂ t))) :
    Continuous fun q : T × Eu 2 => radMap (c q.1) (u₁ q.1) (u₂ q.1) q.2 := by
  have hW := continuous_frameL_fam hu₁ hu₂
  have hG := continuous_radG_fam hc hpos hW
  rw [continuous_iff_continuousAt]
  rintro ⟨t, s⟩
  by_cases hs : s = 0
  · subst hs
    have hsub : Tendsto (fun q : T × Eu 2 => radMap (c q.1) (u₁ q.1) (u₂ q.1) q.2 - c q.1)
        (𝓝 (t, 0)) (𝓝 0) := by
      refine squeeze_zero_norm (fun q => norm_radMap_sub_le (hpos q.1) (h₁ q.1) (h₂ q.1)
        (hT q.1) (hc1 q.1) q.2) ?_
      have : Tendsto (fun q : T × Eu 2 => ‖q.2‖) (𝓝 (t, 0)) (𝓝 ‖(0 : Eu 2)‖) :=
        (continuous_norm.comp continuous_snd).continuousAt
      rwa [norm_zero] at this
    have hct : Tendsto (fun q : T × Eu 2 => c q.1) (𝓝 (t, 0)) (𝓝 (c t)) :=
      (hc.comp continuous_fst).continuousAt
    have := hct.add hsub
    simp only [add_sub_cancel, add_zero] at this
    change Tendsto _ _ (𝓝 (radMap (c t) (u₁ t) (u₂ t) 0))
    rwa [radMap_zero]
  · have hG0 : radG (c t) (frameL (u₁ t) (u₂ t) s) ≠ 0 :=
      (radG_frameL_pos (hpos t) (h₁ t) (h₂ t) (hT t) hs).ne'
    have e1 : ContinuousAt (fun q : T × Eu 2 =>
        ‖q.2‖ / radG (c q.1) (frameL (u₁ q.1) (u₂ q.1) q.2)) (t, s) :=
      (continuous_norm.comp continuous_snd).continuousAt.div hG.continuousAt hG0
    have e2 : ContinuousAt (fun q : T × Eu 2 => frameL (u₁ q.1) (u₂ q.1) q.2) (t, s) :=
      hW.continuousAt
    have e3 : ContinuousAt (fun q : T × Eu 2 => c q.1) (t, s) :=
      (hc.comp continuous_fst).continuousAt
    show ContinuousAt (fun q : T × Eu 2 => c q.1 +
      (‖q.2‖ / radG (c q.1) (frameL (u₁ q.1) (u₂ q.1) q.2)) • frameL (u₁ q.1) (u₂ q.1) q.2) (t, s)
    exact e3.add (e1.smul e2)

/-- The radial map of fixed data is continuous. -/
theorem continuous_radMap {c u₁ u₂ : ι → ℝ} (hpos : ∀ i, 0 < c i) (hc1 : ∑ i, c i = 1)
    (h₁ : ∑ i, u₁ i = 0) (h₂ : ∑ i, u₂ i = 0) (hT : Function.Injective (frameL u₁ u₂)) :
    Continuous (radMap c u₁ u₂) := by
  have h := continuous_radMap_fam (T := Unit) (c := fun _ => c) (u₁ := fun _ => u₁)
    (u₂ := fun _ => u₂) continuous_const continuous_const continuous_const (fun _ => hpos)
    (fun _ => hc1) (fun _ => h₁) (fun _ => h₂) fun _ => hT
  have h2 : Continuous fun s : Eu 2 => ((), s) := continuous_const.prodMk continuous_id
  exact (h.comp h2).congr fun s => rfl

end Fam

/-! ### Centres and vertices of balancing polytopes -/

section Poly

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The uniform weight vector. -/
def unifI : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

/-- The centre of `P(x)`: the balancing tilt of the uniform vector. -/
def cenW (x : ι → Eu m) : ι → ℝ := balTilt x unifI

/-- The indicator weights of a label set. -/
def basW (B : Finset ι) : ι → ℝ := fun i => if i ∈ B then 1 else 0

/-- The vertex of `P(x)` carried by a positive basis `B`: the balancing tilt of the indicator
of `B`. -/
def vtxW (x : ι → Eu m) (B : Finset ι) : ι → ℝ := balTilt x (basW B)

/-- **Frame data**: two positive bases `B₁ ≠ B₂` of `x` missing a common label `k` (two
adjacent vertices of `P(x)`). -/
structure PolyFrame (x : ι → Eu m) (B₁ B₂ : Finset ι) (k : ι) : Prop where
  pos₁ : IsPosBasis x B₁
  pos₂ : IsPosBasis x B₂
  ne : B₁ ≠ B₂
  k₁ : k ∉ B₁
  k₂ : k ∉ B₂

omit [DecidableEq ι] in
theorem isTiltable_unifI {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) :
    IsTiltable x unifI :=
  ⟨fun _ => by simp [unifI], B, hB, fun _ _ => by simp [unifI]; exact Fintype.card_pos⟩

omit [Fintype ι] [Nonempty ι] in
theorem isTiltable_basW {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) :
    IsTiltable x (basW B) :=
  ⟨fun i => by unfold basW; split_ifs <;> norm_num, B, hB, fun i hi => by simp [basW, hi]⟩

omit [DecidableEq ι] in
theorem cenW_isBal {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) :
    IsBal x univ (cenW x) := balTilt_isBal (isTiltable_unifI hB)

omit [DecidableEq ι] in
theorem cenW_pos {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) (i : ι) :
    0 < cenW x i := by
  rw [cenW, balTilt_pos_iff (isTiltable_unifI hB)]
  simp [unifI]; exact Fintype.card_pos

omit [Nonempty ι] in
theorem vtxW_isBal {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) :
    IsBal x univ (vtxW x B) := balTilt_isBal (isTiltable_basW hB)

omit [Nonempty ι] in
theorem vtxW_pos_iff {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) (i : ι) :
    0 < vtxW x B i ↔ i ∈ B := by
  rw [vtxW, balTilt_pos_iff (isTiltable_basW hB)]
  unfold basW; split_ifs with h <;> simp [h]

omit [Nonempty ι] in
theorem vtxW_eq_zero {x : ι → Eu m} {B : Finset ι} (hB : IsPosBasis x B) {i : ι} (hi : i ∉ B) :
    vtxW x B i = 0 :=
  le_antisymm (not_lt.1 fun h => hi ((vtxW_pos_iff hB i).1 h)) ((vtxW_isBal hB).1 i)

omit [DecidableEq ι] [Nonempty ι] in
/-- A weight vector whose difference with a balanced vector is an affine dependence is
balanced as soon as it is nonnegative. -/
theorem isBal_of_sub_mem {x : ι → Eu m} {c p : ι → ℝ} (hc : IsBal x univ c)
    (hd : p - c ∈ depSub x univ) (hp : ∀ i, 0 ≤ p i) : IsBal x univ p := by
  obtain ⟨-, hd1, hd2⟩ := hd
  refine ⟨hp, fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
  · have : ∑ i, p i = ∑ i, c i + ∑ i, (p - c) i := by
      rw [← sum_add_distrib]; congr 1; funext i; simp
    rw [this, hc.2.2.1, hd1, add_zero]
  · have : ∑ i, p i • x i = ∑ i, c i • x i + ∑ i, (p - c) i • x i := by
      rw [← sum_add_distrib]; congr 1; funext i; simp [sub_smul]
    rw [this, hc.2.2.2, hd2, add_zero]

omit [DecidableEq ι] [Nonempty ι] in
theorem sub_mem_depSub {x : ι → Eu m} {p q : ι → ℝ} (hp : IsBal x univ p) (hq : IsBal x univ q) :
    p - q ∈ depSub x univ := by
  refine ⟨fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
  · simp [sum_sub_distrib, hp.2.2.1, hq.2.2.1]
  · simp [sub_smul, sum_sub_distrib, hp.2.2.2, hq.2.2.2]

variable {x : ι → Eu m} {B₁ B₂ : Finset ι} {k : ι}

/-- The frame of `P(x)` at two adjacent vertices. -/
abbrev polyU₁ (x : ι → Eu m) (B₁ : Finset ι) : ι → ℝ := vtxW x B₁ - cenW x

/-- **The radial map of `P(x)`** for the frame of two adjacent vertices. -/
abbrev polyMap (x : ι → Eu m) (B₁ B₂ : Finset ι) : Eu 2 → ι → ℝ :=
  radMap (cenW x) (polyU₁ x B₁) (polyU₁ x B₂)

theorem sum_polyU₁ (hB : IsPosBasis x B₁) : ∑ i, polyU₁ x B₁ i = 0 := by
  simp [sum_sub_distrib, (vtxW_isBal hB).2.2.1, (cenW_isBal hB).2.2.1]

theorem polyU₁_mem (hB : IsPosBasis x B₁) : polyU₁ x B₁ ∈ depSub x univ :=
  sub_mem_depSub (vtxW_isBal hB) (cenW_isBal hB)

theorem frameL_poly_mem (hB₁ : IsPosBasis x B₁) (hB₂ : IsPosBasis x B₂) (s : Eu 2) :
    frameL (polyU₁ x B₁) (polyU₁ x B₂) s ∈ depSub x univ :=
  (depSub x univ).add_mem ((depSub x univ).smul_mem _ (polyU₁_mem hB₁))
    ((depSub x univ).smul_mem _ (polyU₁_mem hB₂))

/-- **The frame is injective.** -/
theorem frameL_poly_injective (h : PolyFrame x B₁ B₂ k) :
    Function.Injective (frameL (polyU₁ x B₁) (polyU₁ x B₂)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  have hk := congrFun hs k
  simp only [frameL_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    vtxW_eq_zero h.pos₁ h.k₁, vtxW_eq_zero h.pos₂ h.k₂, Pi.zero_apply] at hk
  have hck := cenW_pos h.pos₁ k
  have h10 : s 1 = -s 0 := by
    have : (s 0 + s 1) * cenW x k = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hck.ne'
    linarith
  have hV : s 0 • (vtxW x B₁ - vtxW x B₂) = 0 := by
    rw [frameL_apply, h10] at hs
    rw [← hs]; funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hne : vtxW x B₁ - vtxW x B₂ ≠ 0 := by
    intro h0
    have hVV : vtxW x B₁ = vtxW x B₂ := sub_eq_zero.1 h0
    apply h.ne
    ext i
    rw [← vtxW_pos_iff h.pos₁, ← vtxW_pos_iff h.pos₂, hVV]
  have h0 : s 0 = 0 := (smul_eq_zero.1 hV).resolve_right hne
  have h1 : s 1 = 0 := by rw [h10, h0, neg_zero]
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The radial map of `P(x)` takes values in `P(x)` on the unit disk. -/
theorem polyMap_isBal (h : PolyFrame x B₁ B₂ k) {s : Eu 2} (hs : ‖s‖ ≤ 1) :
    IsBal x univ (polyMap x B₁ B₂ s) := by
  refine isBal_of_sub_mem (cenW_isBal h.pos₁) ?_ (radMap_nonneg (cenW_pos h.pos₁)
    (sum_polyU₁ h.pos₁) (sum_polyU₁ h.pos₂) (frameL_poly_injective h) hs)
  have : polyMap x B₁ B₂ s - cenW x = (‖s‖ / radG (cenW x)
      (frameL (polyU₁ x B₁) (polyU₁ x B₂) s)) • frameL (polyU₁ x B₁) (polyU₁ x B₂) s := by
    simp only [radMap, add_sub_cancel_left]
  rw [this]
  exact (depSub x univ).smul_mem _ (frameL_poly_mem h.pos₁ h.pos₂ s)

/-- On the unit disk, a coordinate of the radial map vanishes exactly on the unit circle. -/
theorem polyMap_eq_zero_iff (h : PolyFrame x B₁ B₂ k) {s : Eu 2} (hs : ‖s‖ ≤ 1) :
    (∃ i, polyMap x B₁ B₂ s i = 0) ↔ ‖s‖ = 1 :=
  radMap_eq_zero_iff (cenW_pos h.pos₁) (sum_polyU₁ h.pos₁) (sum_polyU₁ h.pos₂)
    (frameL_poly_injective h) hs

theorem polyMap_injective (h : PolyFrame x B₁ B₂ k) : Function.Injective (polyMap x B₁ B₂) :=
  radMap_injective (cenW_pos h.pos₁) (sum_polyU₁ h.pos₁) (sum_polyU₁ h.pos₂)
    (frameL_poly_injective h)

/-- **When `P(x)` has dimension two, the radial map is onto `P(x)`.** -/
theorem exists_polyMap_eq (h : PolyFrame x B₁ B₂ k) (hdim : finrank ℝ (depSub x univ) = 2)
    {p : ι → ℝ} (hp : IsBal x univ p) : ∃ s : Eu 2, ‖s‖ ≤ 1 ∧ polyMap x B₁ B₂ s = p := by
  have hr : LinearMap.range (frameL (polyU₁ x B₁) (polyU₁ x B₂)) = depSub x univ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨s, rfl⟩; exact frameL_poly_mem h.pos₁ h.pos₂ s
    · rw [LinearMap.finrank_range_of_inj (frameL_poly_injective h), hdim, finrank_euclideanSpace,
        Fintype.card_fin]
  have hmem : p - cenW x ∈ LinearMap.range (frameL (polyU₁ x B₁) (polyU₁ x B₂)) := by
    rw [hr]; exact sub_mem_depSub hp (cenW_isBal h.pos₁)
  obtain ⟨s₀, hs₀⟩ := hmem
  exact exists_radMap_eq (cenW_pos h.pos₁) (sum_polyU₁ h.pos₁) (sum_polyU₁ h.pos₂)
    (frameL_poly_injective h) hp.1 hs₀

/-- **Continuity along a family of tuples** on which `B₁`, `B₂` stay positive bases and `k`
stays a common missing label. -/
theorem continuous_polyMap_fam {T : Type} [TopologicalSpace T] {γ : T → ι → Eu m}
    (hγ : Continuous γ) (h : ∀ t, PolyFrame (γ t) B₁ B₂ k) :
    Continuous fun q : T × Eu 2 => polyMap (γ q.1) B₁ B₂ q.2 := by
  have hcen : Continuous fun t => cenW (γ t) :=
    continuousOn_balTilt.comp_continuous (hγ.prodMk continuous_const)
      fun t => isTiltable_unifI (h t).pos₁
  have hv : ∀ B : Finset ι, (∀ t, IsPosBasis (γ t) B) → Continuous fun t => vtxW (γ t) B :=
    fun B hB => continuousOn_balTilt.comp_continuous (hγ.prodMk continuous_const)
      fun t => isTiltable_basW (hB t)
  exact continuous_radMap_fam (c := fun t => cenW (γ t)) (u₁ := fun t => polyU₁ (γ t) B₁)
    (u₂ := fun t => polyU₁ (γ t) B₂) hcen ((hv B₁ fun t => (h t).pos₁).sub hcen)
    ((hv B₂ fun t => (h t).pos₂).sub hcen) (fun t => cenW_pos (h t).pos₁)
    (fun t => (cenW_isBal (h t).pos₁).2.2.1) (fun t => sum_polyU₁ (h t).pos₁)
    (fun t => sum_polyU₁ (h t).pos₂) fun t => frameL_poly_injective (h t)

end Poly

end SphericalRips.StackTrans
