module

public import TopComb.SpacesWithCenters.LengthMetric
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# The largest shortcut

For a subset `X` of a metric space `E`, the length distance of the thickening `X^ε` can be shorter
than the one of `X`. Statement numbers refer to R. Komendarczyk, *Homotopy stability and
Vietoris–Rips reconstruction for spaces with centers*, arXiv:2612.46767.

* `largestShortcut ε R X` (Definition 3.6): the supremum `ν_R^ε(X)` of the differences
  `d_X^L(x₁, x₂) - d_{X^ε}^L(x₁, x₂)` over the pairs in `X` with `d_{X^ε}^L(x₁, x₂) ≤ R`.
* `largestShortcut_mono` (Lemma 3.7 (1)): it does not decrease when `ε` or `R` grows.
* `tendsto_largestShortcut` (Lemma 3.7 (2)): if `(X, d_X^L)` is compact, then `ν_R^ε(X) → 0` as
  `ε → 0`. By `exists_lengthEDist_le_add` the convergence `d_{X^ε}^L → d_X^L` is uniform on `X × X`.
* `largeScaleDistortion ε R X` and `largestShortcut_le_max`, `largeScaleDistortion_le_div`
  (Remark 3.9): the comparison with the supremum `δ_R^ε(X)` of the ratios
  `d_X^L(x₁, x₂) / d_{X^ε}^L(x₁, x₂)` over the pairs with `d_X^L(x₁, x₂) ≥ R`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.SpacesWithCenters

section Defs

variable {E : Type*} [PseudoEMetricSpace E]

/-- The **largest `(ε, R)`-shortcut** `ν_R^ε(X)` of `X`, with values in `[0, ∞]`: the supremum of
`d_X^L(x₁, x₂) - d_{X^ε}^L(x₁, x₂)` over the pairs of points of `X` with
`d_{X^ε}^L(x₁, x₂) ≤ R` (Definition 3.6 of arXiv:2612.46767). -/
def largestShortcut (ε R : ℝ) (X : Set E) : ℝ≥0∞ :=
  ⨆ (x₁ ∈ X) (x₂ ∈ X) (_ : lengthEDist (thickening ε X) x₁ x₂ ≤ ENNReal.ofReal R),
    lengthEDist X x₁ x₂ - lengthEDist (thickening ε X) x₁ x₂

/-- The **large-scale distortion** `δ_R^ε(X)`: the supremum of the ratios
`d_X^L(x₁, x₂) / d_{X^ε}^L(x₁, x₂)` over the pairs of points of `X` with `d_X^L(x₁, x₂) ≥ R`
(Remark 3.9 of arXiv:2612.46767). -/
def largeScaleDistortion (ε R : ℝ) (X : Set E) : ℝ≥0∞ :=
  ⨆ (x₁ ∈ X) (x₂ ∈ X) (_ : ENNReal.ofReal R ≤ lengthEDist X x₁ x₂),
    lengthEDist X x₁ x₂ / lengthEDist (thickening ε X) x₁ x₂

variable {X : Set E} {ε ε' R R' : ℝ} {x₁ x₂ : E}

/-- On `X` the length distance of the thickening is at most the one of `X`. -/
theorem lengthEDist_thickening_le (hε : 0 < ε) (x₁ x₂ : E) :
    lengthEDist (thickening ε X) x₁ x₂ ≤ lengthEDist X x₁ x₂ :=
  lengthEDist_anti (self_subset_thickening hε X) x₁ x₂

theorem le_largestShortcut (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (h : lengthEDist (thickening ε X) x₁ x₂ ≤ ENNReal.ofReal R) :
    lengthEDist X x₁ x₂ - lengthEDist (thickening ε X) x₁ x₂ ≤ largestShortcut ε R X :=
  le_iSup₂_of_le x₁ h₁ (le_iSup₂_of_le x₂ h₂ (le_iSup_of_le h le_rfl))

theorem lengthEDist_le_add_largestShortcut (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (h : lengthEDist (thickening ε X) x₁ x₂ ≤ ENNReal.ofReal R) :
    lengthEDist X x₁ x₂ ≤ lengthEDist (thickening ε X) x₁ x₂ + largestShortcut ε R X :=
  tsub_le_iff_left.1 (le_largestShortcut h₁ h₂ h)

/-- **Lemma 3.7 (1) of arXiv:2612.46767**: `ν_R^ε(X)` does not decrease when `ε` or `R` grows. -/
theorem largestShortcut_mono (hε : ε ≤ ε') (hR : R ≤ R') :
    largestShortcut ε R X ≤ largestShortcut ε' R' X := by
  refine iSup₂_le fun x₁ h₁ => iSup₂_le fun x₂ h₂ => iSup_le fun h => ?_
  have hle : lengthEDist (thickening ε' X) x₁ x₂ ≤ lengthEDist (thickening ε X) x₁ x₂ :=
    lengthEDist_anti (thickening_mono hε X) x₁ x₂
  exact (tsub_le_tsub_left hle _).trans
    (le_largestShortcut h₁ h₂ (hle.trans (h.trans (ENNReal.ofReal_le_ofReal hR))))

end Defs

section Limit

variable {E : Type*} [MetricSpace E] [ProperSpace E] {X : Set E}

/-- If `(X, d_X^L)` is compact, then `d_{X^ε}^L → d_X^L` uniformly on `X × X` as `ε → 0`. -/
theorem exists_lengthEDist_le_add (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞)
    [CompactSpace (LengthSubspace X h)] {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ ε > 0, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      lengthEDist X x₁ x₂ ≤ lengthEDist (thickening ε X) x₁ x₂ + c := by
  by_contra! H
  have hXc : IsCompact X := by
    have : CompactSpace X := (LengthSubspace.homeomorph h).compactSpace
    exact isCompact_iff_compactSpace.2 this
  choose x hx y hy hxy using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  let u : ℕ → LengthSubspace X h × LengthSubspace X h := fun n =>
    (LengthSubspace.of ⟨x n, hx n⟩, LengthSubspace.of ⟨y n, hy n⟩)
  obtain ⟨⟨p, q⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  have hu : ∀ n, edist (u n).1 (u n).2 = lengthEDist X (x n) (y n) := fun n =>
    LengthSubspace.edist_of _ _
  have hp : Tendsto (fun n => x (φ n)) atTop (𝓝 ((LengthSubspace.of (h := h)).symm p : E)) :=
    ((continuous_subtype_val.comp LengthSubspace.continuous_of_symm).tendsto p).comp
      ((continuous_fst.tendsto _).comp hlim)
  have hq : Tendsto (fun n => y (φ n)) atTop (𝓝 ((LengthSubspace.of (h := h)).symm q : E)) :=
    ((continuous_subtype_val.comp LengthSubspace.continuous_of_symm).tendsto q).comp
      ((continuous_snd.tendsto _).comp hlim)
  have hd : Tendsto (fun n => lengthEDist X (x (φ n)) (y (φ n))) atTop (𝓝 (edist p q)) := by
    refine Tendsto.congr (fun n => hu (φ n)) ?_
    exact ((continuous_fst.tendsto _).comp hlim).edist ((continuous_snd.tendsto _).comp hlim)
  -- paths in the thickenings that are shorter by `c`
  choose γ hγ hγX hγl using fun n => lengthEDist_lt_iff.1 (lt_tsub_iff_right.2 (hxy (φ n)))
  have hdiam : ediam (univ : Set (LengthSubspace X h)) ≠ ∞ :=
    isCompact_univ.isBounded.ediam_ne_top
  obtain ⟨g, k, hk, hg, hgl, hlen⟩ := exists_curve_of_tendsto (hXc.cthickening (r := 1)) hγ
    (fun n => (hγX n).mono_right ((thickening_mono (by
      rw [div_le_one (by positivity)]
      linarith [(φ n).cast_nonneg (α := ℝ)]) X).trans (thickening_subset_cthickening 1 X)))
    (C := (ediam (univ : Set (LengthSubspace X h))).toNNReal) (fun n => by
      rw [ENNReal.coe_toNNReal hdiam]
      refine (hγl n).le.trans (tsub_le_self.trans ?_)
      rw [← hu]
      exact edist_le_ediam_of_mem (mem_univ _) (mem_univ _)) hp hq
  have hgX : MapsTo g (Icc 0 1) X := fun t ht => by
    obtain ⟨s, hs, hst⟩ := hgl t ht
    rw [← hXc.isClosed.closure_eq, mem_closure_iff_infEDist_zero, ← nonpos_iff_eq_zero]
    have h1 : Tendsto (fun n => infEDist (s n) X) atTop (𝓝 (infEDist (g t) X)) :=
      ((continuous_infEDist (s := X)).tendsto (g t)).comp hst
    refine le_of_tendsto_of_tendsto (g := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) h1 ?_
      (.of_forall fun n => ?_)
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · obtain ⟨r, hr, hrs⟩ := hs n
      beta_reduce
      rw [← hrs]
      refine (mem_thickening_iff_infEDist_lt.1 (hγX (k n) hr)).le.trans ?_
      refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
      have h1 := (hφ.comp hk).le_apply (x := n)
      have : (n : ℝ) ≤ φ (k n) := by exact_mod_cast h1
      linarith
  have hle : edist p q ≤ edist p q - c := by
    calc edist p q = lengthEDist X ((LengthSubspace.of (h := h)).symm p : E)
          ((LengthSubspace.of (h := h)).symm q : E) := LengthSubspace.edist_of (h := h) _ _
      _ ≤ _ := lengthEDist_le hg hgX
      _ ≤ _ := hlen
      _ ≤ liminf (fun n => lengthEDist X (x (φ (k n))) (y (φ (k n))) - c) atTop :=
          liminf_le_liminf (.of_forall fun n => (hγl (k n)).le)
      _ = edist p q - c := (ENNReal.Tendsto.sub (hd.comp hk.tendsto_atTop) tendsto_const_nhds
          (.inl (edist_ne_top p q))).liminf_eq
  have hcle : c ≤ edist p q := ge_of_tendsto hd
    (.of_forall fun n => (le_add_self.trans_lt (hxy (φ n))).le)
  exact hle.not_gt (ENNReal.sub_lt_self (edist_ne_top p q) (hc.trans_le hcle).ne' hc.ne')

/-- **Lemma 3.7 (2) of arXiv:2612.46767**: if `(X, d_X^L)` is compact, then `ν_R^ε(X) → 0` as
`ε → 0`, for every `R`. -/
theorem tendsto_largestShortcut (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞)
    [CompactSpace (LengthSubspace X h)] (R : ℝ) :
    Tendsto (fun ε => largestShortcut ε R X) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
  obtain ⟨ε₀, hε₀, hle⟩ := exists_lengthEDist_le_add h hc
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  refine (largestShortcut_mono hε.2.le le_rfl).trans ?_
  exact iSup₂_le fun x₁ h₁ => iSup₂_le fun x₂ h₂ => iSup_le fun _ =>
    tsub_le_iff_left.2 (hle x₁ h₁ x₂ h₂)

end Limit

section Distortion

variable {E : Type*} [EMetricSpace E] {X : Set E} {ε R R' : ℝ}

/-- **Remark 3.9 of arXiv:2612.46767**: `ν_R^ε(X) ≤ max {R', (δ_{R'}^ε(X) - 1) R}`. -/
theorem largestShortcut_le_max :
    largestShortcut ε R X ≤
      max (ENNReal.ofReal R') ((largeScaleDistortion ε R' X - 1) * ENNReal.ofReal R) := by
  refine iSup₂_le fun x₁ h₁ => iSup₂_le fun x₂ h₂ => iSup_le fun h => ?_
  set d := lengthEDist X x₁ x₂
  set e := lengthEDist (thickening ε X) x₁ x₂
  rcases le_total d (ENNReal.ofReal R') with hd | hd
  · exact le_max_of_le_left (tsub_le_self.trans hd)
  refine le_max_of_le_right (le_trans ?_ (mul_le_mul_right h _))
  have hδ : d / e ≤ largeScaleDistortion ε R' X :=
    le_iSup₂_of_le x₁ h₁ (le_iSup₂_of_le x₂ h₂ (le_iSup_of_le hd le_rfl))
  have he : e ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [ENNReal.sub_mul fun _ _ => he, one_mul]
  refine tsub_le_tsub_right ?_ _
  by_cases h0 : e = 0
  · have hx : x₁ = x₂ :=
      edist_eq_zero.1 (nonpos_iff_eq_zero.1 ((edist_le_lengthEDist _ _ _).trans_eq h0))
    have : d = 0 := by
      subst hx
      exact lengthEDist_self h₁
    simp [this]
  · exact (ENNReal.div_le_iff h0 he).1 hδ

/-- **Remark 3.9 of arXiv:2612.46767**: if `ν := sup_{R'} ν_{R'}^ε(X) < R`, then
`δ_R^ε(X) ≤ R / (R - ν)`. -/
theorem largeScaleDistortion_le_div (hX : IsGeodesicSubspace X) (hε : 0 < ε)
    (hν : ⨆ R', largestShortcut ε R' X < ENNReal.ofReal R) :
    largeScaleDistortion ε R X ≤
      ENNReal.ofReal R / (ENNReal.ofReal R - ⨆ R', largestShortcut ε R' X) := by
  refine iSup₂_le fun x₁ h₁ => iSup₂_le fun x₂ h₂ => iSup_le fun h => ?_
  set ν := ⨆ R', largestShortcut ε R' X
  have hd := hX.ne_top x₁ h₁ x₂ h₂
  have he : lengthEDist (thickening ε X) x₁ x₂ ≠ ∞ :=
    ne_top_of_le_ne_top hd (lengthEDist_thickening_le hε x₁ x₂)
  have hνt : ν ≠ ∞ := (hν.trans_le le_top).ne
  have hle : lengthEDist X x₁ x₂ ≤ lengthEDist (thickening ε X) x₁ x₂ + ν := by
    refine (lengthEDist_le_add_largestShortcut (R := (lengthEDist (thickening ε X) x₁ x₂).toReal)
      h₁ h₂ (ENNReal.ofReal_toReal he).ge).trans ?_
    gcongr
    exact le_iSup (fun R' => largestShortcut ε R' X) _
  have hRt : ENNReal.ofReal R ≠ ∞ := ENNReal.ofReal_ne_top
  generalize lengthEDist X x₁ x₂ = d at *
  generalize lengthEDist (thickening ε X) x₁ x₂ = e at *
  generalize ENNReal.ofReal R = r at *
  generalize ν = n at *
  lift d to ℝ≥0 using hd
  lift e to ℝ≥0 using he
  lift r to ℝ≥0 using hRt
  lift n to ℝ≥0 using hνt
  norm_cast at *
  have hrn : 0 < r - n := tsub_pos_of_lt hν
  have he0 : 0 < e := by
    by_contra h0
    have : e = 0 := by simpa using h0
    subst this
    rw [zero_add] at hle
    exact absurd (h.trans hle) (not_le.2 hν)
  rw [← ENNReal.coe_div he0.ne', ← ENNReal.coe_div hrn.ne', ENNReal.coe_le_coe,
    div_le_div_iff₀ he0 hrn, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_sub hν.le]
  have h1 : (d : ℝ) ≤ e + n := by exact_mod_cast hle
  have h2 : (r : ℝ) ≤ d := by exact_mod_cast h
  nlinarith [mul_nonneg n.coe_nonneg (sub_nonneg.2 h2), mul_nonneg r.coe_nonneg (sub_nonneg.2 h1)]

end Distortion

end TopComb.SpacesWithCenters
