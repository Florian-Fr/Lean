module

public import TopComb.WarpedProducts.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The fibres of a warped product

The fibre `Y` enters the distances of the warped product `X ×_f Y` only through its distances: if
`Y` and `Y'` are length spaces and `d(z, z') ≤ d(y, y')`, then the distance of `(x, z)` and
`(x', z')` in `X ×_f Y'` is at most the distance of `(x, y)` and `(x', y')` in `X ×_f Y`
(`warpedEDist_le_of_edist_le`). So the distance is the one of `(x, 0)` and `(x', d(y, y'))` in the
warped product `X ×_f ℝ` (`warpedEDist_eq_real`).

Shortest paths behave in the same way. Let `γ` be a shortest path of `X ×_f Y` along which `f` has
no zeros. Then its projection to the fibre is a shortest path of `Y`
(`eVariationOn_snd_eq_edist`), and its projection to the base is also the projection of a shortest
path in every other warped product `X ×_f Y'`, between any two points of `Y'` that have the same
distance as the projections of the ends of `γ` (`exists_shortest_of_edist_eq`).

A path is changed in the fibre as follows: a path `σ` in `Y'` of length `W` is traversed with a
given speed `w` of integral `W` (`exists_path_of_speed`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Subsection 3.6.4.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal Interval

noncomputable section

namespace TopComb.WarpedProducts

/-! ### Paths with a given speed -/

section Speed

variable {Z : Type*} [MetricSpace Z] {z z' : Z}

/-- A path on `[0, 1]` with Lipschitz constant `L > 0`, read on `[0, L]`. -/
theorem exists_lipschitzWith_one_of_lipschitzOnWith {β : ℝ → Z} {L : ℝ≥0} (hL : 0 < L)
    (h : LipschitzOnWith L β (Icc 0 1)) :
    ∃ σ : ℝ → Z, LipschitzWith 1 σ ∧ σ 0 = β 0 ∧ σ L = β 1 := by
  have hL' : (L : ℝ) ≠ 0 := (NNReal.coe_pos.2 hL).ne'
  have h1 : LipschitzWith L⁻¹ fun s : ℝ => s / L := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, ← sub_div, abs_div, NNReal.abs_eq, NNReal.coe_inv, Real.dist_eq,
      div_eq_inv_mul]
  have h2 : LipschitzWith 1 fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) := by
    simpa [Function.comp_def] using (LipschitzWith.subtype_val (Icc (0 : ℝ) 1)).comp
      (LipschitzWith.projIcc zero_le_one)
  have h3 := h.comp (s := univ) (h2.comp h1).lipschitzOnWith
    (fun s _ => (projIcc (0 : ℝ) 1 zero_le_one (s / L)).2)
  refine ⟨fun s => β (projIcc (0 : ℝ) 1 zero_le_one (s / L)), ?_, ?_, ?_⟩
  · rw [lipschitzOnWith_univ, one_mul, mul_inv_cancel₀ hL.ne'] at h3
    exact h3
  · simp
  · simp [hL']

/-- Points at distance less than `L` are the ends of a path on `[0, L]` with Lipschitz constant
`1`. -/
theorem exists_lipschitzWith_one [IsLengthSpace Z] {L : ℝ≥0} (h : edist z z' < L) :
    ∃ σ : ℝ → Z, LipschitzWith 1 σ ∧ σ 0 = z ∧ σ L = z' := by
  obtain ⟨β, hβ, hβ'⟩ := exists_lipschitzOnWith h
  have hL : 0 < L := ENNReal.coe_pos.1 (pos_of_gt h)
  obtain ⟨σ, h1, h2, h3⟩ := exists_lipschitzWith_one_of_lipschitzOnWith hL hβ'
  exact ⟨σ, h1, h2.trans hβ.source, h3.trans hβ.target⟩

/-- In a strictly intrinsic space points at distance `L` are the ends of a path on `[0, L]` with
Lipschitz constant `1`. -/
theorem exists_lipschitzWith_one_of_edist_eq [IsStrictlyIntrinsic Z] {L : ℝ≥0}
    (h : edist z z' = L) : ∃ σ : ℝ → Z, LipschitzWith 1 σ ∧ σ 0 = z ∧ σ L = z' := by
  rcases eq_zero_or_pos L with rfl | hL
  · refine ⟨fun _ => z, LipschitzWith.const' z, rfl, ?_⟩
    exact edist_eq_zero.1 (by simpa using h)
  · obtain ⟨β, hβ, hβ'⟩ := IsStrictlyIntrinsic.exists_constant_speed (h.trans_ne ENNReal.coe_ne_top)
    obtain ⟨σ, h1, h2, h3⟩ := exists_lipschitzWith_one_of_lipschitzOnWith (β := β) hL
      fun s hs t ht => by
        rw [hβ' s hs t ht, h, mul_comm, edist_dist s t, Real.dist_eq]
    exact ⟨σ, h1, h2.trans hβ.source, h3.trans hβ.target⟩

/-- **A path with a given bound of the speed.** Let `w` be bounded on `[a, b]` with integral `W`,
and let `σ` be a path on `[0, W]` with Lipschitz constant `1`. There is a path on `[a, b]` with the
same ends whose speed is at most `w` almost everywhere. -/
theorem exists_path_of_speed {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ≥0∞} {C : ℝ≥0}
    (hw : AEMeasurable w (volume.restrict (Ioc a b)))
    (hC : ∀ᵐ t ∂volume.restrict (Ioc a b), w t ≤ C) {σ : ℝ → Z} (hσ : LipschitzWith 1 σ) :
    ∃ η : ℝ → Z, LipschitzOnWith C η (Icc a b) ∧ η a = σ 0 ∧
      η b = σ (∫⁻ t in Ioc a b, w t).toReal ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), metricDerivative η t ≤ w t := by
  have hle (s u : ℝ) (hs : a ≤ s) (hu : u ≤ b) :
      ∫⁻ t in Ioc s u, w t ≤ C * ENNReal.ofReal (u - s) := by
    refine (lintegral_mono_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs hu) le_rfl)
      hC)).trans_eq ?_
    simp
  have hfin (s u : ℝ) (hs : a ≤ s) (hu : u ≤ b) : ∫⁻ t in Ioc s u, w t ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (hle s u hs hu)
  let φ : ℝ → ℝ := fun t => (∫⁻ r in Ioc a t, w r).toReal
  have key (s u : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u) :
      edist (σ (φ s)) (σ (φ u)) ≤ ∫⁻ t in Ioc s u, w t := by
    have h1 : φ u = φ s + (∫⁻ t in Ioc s u, w t).toReal := by
      rw [← ENNReal.toReal_add (hfin a s le_rfl hs.2) (hfin s u hs.1 hu.2),
        ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc hs.1 hsu]
    have h2 := hσ (φ s) (φ u)
    rw [ENNReal.coe_one, one_mul, edist_dist (φ s), Real.dist_eq, h1, sub_add_cancel_left, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin s u hs.1 hu.2)] at h2
    rwa [h1]
  have key' (s : ℝ) (hs : s ∈ uIcc a b) (u : ℝ) (hu : u ∈ uIcc a b) :
      edist (σ (φ s)) (σ (φ u)) ≤ ∫⁻ t in Ι s u, w t := by
    rw [uIcc_of_le hab] at hs hu
    rcases le_total s u with hsu | hsu
    · rw [uIoc_of_le hsu]
      exact key s u hs hu hsu
    · rw [uIoc_comm, uIoc_of_le hsu, edist_comm]
      exact key u s hu hs hsu
  refine ⟨σ ∘ φ, fun s hs u hu => ?_, by simp [φ], rfl, ?_⟩
  · refine (key' s (uIcc_of_le hab ▸ hs) u (uIcc_of_le hab ▸ hu)).trans ?_
    rcases le_total s u with hsu | hsu
    · rw [uIoc_of_le hsu, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsu)]
      exact hle s u hs.1 hu.2
    · rw [uIoc_comm, uIoc_of_le hsu, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsu)]
      exact hle u s hu.1 hs.2
  · have h := ae_metricDerivative_le (γ := σ ∘ φ) (m := w) (a := a) (b := b)
      (by rwa [uIoc_of_le hab]) (by rw [uIoc_of_le hab]; exact hfin a b le_rfl le_rfl) key'
    refine (ae_restrict_iff' measurableSet_Ioc).2 (h.mono fun t ht htI => ht ?_)
    rw [uIcc_of_le hab]
    exact Ioc_subset_Icc_self htI

end Speed

variable {X Y Y' : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Y'] {f : C(X, ℝ)}
  {γ : ℝ → X × Y} {a b : ℝ} {K : ℝ≥0}

/-! ### Comparison of fibres -/

/-- **Comparison of fibres.** Let `Y'` be a length space with `d(z, z') ≤ d(y, y')`. Then the
distance of `(x, z)` and `(x', z')` in `X ×_f Y'` is at most the distance of `(x, y)` and
`(x', y')` in `X ×_f Y`. -/
theorem warpedEDist_le_of_edist_le [IsLengthSpace Y'] (f : C(X, ℝ)) (x x' : X) {y y' : Y}
    {z z' : Y'} (h : edist z z' ≤ edist y y') :
    warpedEDist f (x, z) (x', z') ≤ warpedEDist f (x, y) (x', y') := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, K, hK, h0, h1, hl⟩ := exists_path_of_warpedEDist_lt hr
  refine le_trans ?_ hl.le
  obtain ⟨M, hM⟩ := exists_enorm_le f hK.continuousOn
  refine le_of_forall_le_add_mul (C := M) fun ε hε => ?_
  have hK2 := lipschitzOnWith_snd hK
  have hv := ae_metricDerivative_le_of_lipschitzOnWith hK2
  have hm := aemeasurable_metricDerivative zero_le_one hK2
  have hℓ := le_lintegral_metricDerivative zero_le_one hK2
  simp only [h0, h1] at hℓ
  -- The speed in the new fibre is larger by `ε`.
  let w : ℝ → ℝ≥0∞ := fun t => metricDerivative (fun s => (γ s).2) t + ε
  have hW : ∫⁻ t in Ioc (0 : ℝ) 1, w t =
      (∫⁻ t in Ioc (0 : ℝ) 1, metricDerivative (fun s => (γ s).2) t) + ε := by
    rw [lintegral_add_left' hm]
    simp
  have hfin : ∫⁻ t in Ioc (0 : ℝ) 1, metricDerivative (fun s => (γ s).2) t ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (lintegral_mono_ae hv)
  have hW' : ∫⁻ t in Ioc (0 : ℝ) 1, w t ≠ ∞ := by
    rw [hW]
    exact ENNReal.add_ne_top.2 ⟨hfin, ENNReal.coe_ne_top⟩
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_lipschitzWith_one (z := z) (z' := z')
    (L := (∫⁻ t in Ioc (0 : ℝ) 1, w t).toNNReal) (by
      rw [ENNReal.coe_toNNReal hW', hW]
      exact (h.trans hℓ).trans_lt (ENNReal.lt_add_right hfin (ENNReal.coe_pos.2 hε).ne'))
  obtain ⟨η, hη, hη0, hη1, hηw⟩ := exists_path_of_speed zero_le_one (hm.add_const _)
    (C := K + ε) (by
      filter_upwards [hv] with t ht
      push_cast
      gcongr) hσ
  have h2 := warpedEDist_le (f := f) zero_le_one
    (lipschitzOnWith_prodMk (lipschitzOnWith_fst hK) hη)
  have hσ1' : σ (∫⁻ t in Ioc (0 : ℝ) 1, w t).toReal = z' := hσ1
  rw [hη0, hσ0, hη1, hσ1', h0, h1] at h2
  refine h2.trans ?_
  calc warpedLength f (fun t => ((γ t).1, η t)) 0 1
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (warpedSpeed f γ t + M * ε) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hηw, ae_mem_Ioo 0 1] with t ht htI
        refine (combine_mono le_rfl le_rfl ht).trans ((combine_add_le _ _ _ _).trans ?_)
        unfold warpedSpeed
        gcongr
        exact hM t (Ioo_subset_Icc_self htI)
    _ = warpedLength f γ 0 1 + M * ε := by
        rw [lintegral_add_right _ measurable_const]
        simp [warpedLength]

/-- **The fibre enters only through its distances.** -/
theorem warpedEDist_eq_of_edist_eq [IsLengthSpace Y] [IsLengthSpace Y'] (f : C(X, ℝ)) (x x' : X)
    {y y' : Y} {z z' : Y'} (h : edist z z' = edist y y') :
    warpedEDist f (x, z) (x', z') = warpedEDist f (x, y) (x', y') :=
  le_antisymm (warpedEDist_le_of_edist_le f x x' h.le) (warpedEDist_le_of_edist_le f x x' h.ge)

/-- **Reduction to the fibre `ℝ`.** The distance of `(x, y)` and `(x', y')` in `X ×_f Y` is the
distance of `(x, 0)` and `(x', d(y, y'))` in `X ×_f ℝ`. -/
theorem warpedEDist_eq_real [IsLengthSpace Y] (f : C(X, ℝ)) (x x' : X) (y y' : Y) :
    warpedEDist f (x, y) (x', y') = warpedEDist f (x, (0 : ℝ)) (x', dist y y') :=
  warpedEDist_eq_of_edist_eq f x x' (by
    rw [edist_dist, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg])

/-- An isometric map of the fibres, which are length spaces, induces an isometric map of the warped
products. -/
theorem WarpedProduct.exists_isometry_of_isometry [IsLengthSpace Y] [IsLengthSpace Y']
    (f : C(X, ℝ)) {j : Y' → Y} (hj : Isometry j) :
    ∃ F : WarpedProduct f Y' → WarpedProduct f Y, Isometry F ∧
      ∀ x y, F (mk f x y) = mk f x (j y) := by
  have h (p q : (warpedStructure f Y').Space) :
      edist (mk f ((warpedStructure f Y').toSpace.symm p).1
        (j ((warpedStructure f Y').toSpace.symm p).2))
        (mk f ((warpedStructure f Y').toSpace.symm q).1
        (j ((warpedStructure f Y').toSpace.symm q).2)) = edist p q :=
    warpedEDist_eq_of_edist_eq f _ _ (hj _ _)
  refine ⟨SeparationQuotient.lift (fun p => mk f ((warpedStructure f Y').toSpace.symm p).1
    (j ((warpedStructure f Y').toSpace.symm p).2)) fun p q hpq => ?_, fun p q => ?_,
    fun _ _ => rfl⟩
  · rw [← edist_eq_zero, h]
    exact EMetric.inseparable_iff.1 hpq
  · obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
    exact h p q

/-! ### Shortest paths -/

theorem combine_lt {m u v v' : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ∞) (hu : u ≠ ∞) (h : v < v') :
    combine m u v < combine m u v' := by
  unfold combine
  refine ENNReal.rpow_lt_rpow ?_ (by norm_num)
  refine ENNReal.add_lt_add_left (ENNReal.pow_ne_top hu) ?_
  exact ENNReal.pow_lt_pow_left two_ne_zero ((ENNReal.mul_lt_mul_iff_right hm hm').2 h)

/-- **The projection of a shortest path to the fibre is a shortest path.** Let `γ` be a Lipschitz
path whose length in `X ×_f Y` is the distance of its ends, and let `f` be different from zero at
almost all points of its projection to `X`. Then the length of its projection to the length space
`Y` is the distance of the ends of the projection. -/
theorem eVariationOn_snd_eq_edist [IsLengthSpace Y] (hab : a ≤ b)
    (hγ : LipschitzOnWith K γ (Icc a b)) (h : warpedLength f γ a b ≤ warpedEDist f (γ a) (γ b))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc a b), f (γ t).1 ≠ 0) :
    eVariationOn (fun t => (γ t).2) (Icc a b) = edist (γ a).2 (γ b).2 := by
  have hK1 := lipschitzOnWith_fst hγ
  have hK2 := lipschitzOnWith_snd hγ
  have hv := ae_metricDerivative_le_of_lipschitzOnWith hK2
  have hm := aemeasurable_metricDerivative hab hK2
  have hℓ := le_lintegral_metricDerivative hab hK2
  rw [eVariationOn_eq_lintegral_metricDerivative hab hK2]
  refine le_antisymm (not_lt.1 fun hlt => ?_) hℓ
  set ℓ := ∫⁻ t in Ioc a b, metricDerivative (fun s => (γ s).2) t with hℓdef
  have hfin : ℓ ≠ ∞ := ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (lintegral_mono_ae hv)
  have hℓ0 : ℓ ≠ 0 := (pos_of_gt hlt).ne'
  -- The path in the fibre can be replaced by one that is slower by a factor `c < 1`.
  obtain ⟨c, hc, hc1⟩ := exists_between
    ((ENNReal.div_lt_iff (.inl hℓ0) (.inl hfin)).2 (by rwa [one_mul]) : _ / ℓ < 1)
  have hc' : c ≠ ∞ := (hc1.trans ENNReal.one_lt_top).ne
  lift c to ℝ≥0 using hc'
  have hW : ∫⁻ t in Ioc a b, c * metricDerivative (fun s => (γ s).2) t = c * ℓ :=
    lintegral_const_mul'' _ hm
  have hW' : (c : ℝ≥0∞) * ℓ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_lipschitzWith_one (z := (γ a).2) (z' := (γ b).2)
    (L := (c * ℓ).toNNReal) (by
      rw [ENNReal.coe_toNNReal hW']
      exact (ENNReal.div_lt_iff (.inl hℓ0) (.inl hfin)).1 hc)
  obtain ⟨η, hη, hη0, hη1, hηw⟩ := exists_path_of_speed hab (hm.const_mul (c : ℝ≥0∞))
    (C := c * K) (by
      filter_upwards [hv] with t ht
      push_cast
      gcongr) hσ
  have h2 := warpedEDist_le (f := f) hab (lipschitzOnWith_prodMk hK1 hη)
  have hσ1' : σ (c * ℓ).toReal = (γ b).2 := hσ1
  rw [hη0, hσ0, hη1, hW, hσ1'] at h2
  refine absurd (h2.trans_lt ?_) (not_lt.2 h)
  have hle : ∀ᵐ t ∂volume.restrict (Ioc a b),
      metricDerivative η t ≤ metricDerivative (fun s => (γ s).2) t := by
    filter_upwards [hηw] with t ht
    exact ht.trans (mul_le_of_le_one_left' hc1.le)
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (aemeasurable_warpedSpeed f hab hγ)
    (warpedLength_ne_top f (lipschitzOnWith_prodMk hK1 hη)) ?_
    (s := {t | metricDerivative (fun s => (γ s).2) t ≠ 0}) ?_ ?_
  · filter_upwards [hle] with t ht
    exact combine_mono le_rfl le_rfl ht
  · intro h0
    refine hℓ0 ((lintegral_eq_zero_iff' hm).2 ?_)
    exact measure_mono_null (fun t ht => ht) h0
  · filter_upwards [hηw, hf, hv, ae_metricDerivative_le_of_lipschitzOnWith hK1]
      with t h3 h4 h5 h6 h7
    refine combine_lt (by simpa using h4) eNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top h6)
      (h3.trans_lt ?_)
    calc (c : ℝ≥0∞) * _ < 1 * metricDerivative (fun s => (γ s).2) t :=
          (ENNReal.mul_lt_mul_iff_left h7 (ne_top_of_le_ne_top ENNReal.coe_ne_top h5)).2 hc1
      _ = _ := one_mul _

/-- **The curve in the base does not depend on the fibre.** Let `γ` be a shortest path of `X ×_f Y`
as in `eVariationOn_snd_eq_edist`, and let `z`, `z'` be points of a strictly intrinsic space `Y'`
whose distance is the distance of the projections of the ends of `γ` to `Y`. Then there is a
shortest path of `X ×_f Y'` with the same projection to `X` whose projection to `Y'` joins `z` and
`z'`. -/
theorem exists_shortest_of_edist_eq [IsLengthSpace Y] [IsStrictlyIntrinsic Y'] (hab : a ≤ b)
    (hγ : LipschitzOnWith K γ (Icc a b)) (h : warpedLength f γ a b ≤ warpedEDist f (γ a) (γ b))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc a b), f (γ t).1 ≠ 0) {z z' : Y'}
    (hz : edist z z' = edist (γ a).2 (γ b).2) :
    ∃ η : ℝ → Y', LipschitzOnWith K η (Icc a b) ∧ η a = z ∧ η b = z' ∧
      warpedLength f (fun t => ((γ t).1, η t)) a b =
        warpedEDist f ((γ a).1, z) ((γ b).1, z') := by
  have hK2 := lipschitzOnWith_snd hγ
  have hv := ae_metricDerivative_le_of_lipschitzOnWith hK2
  have hm := aemeasurable_metricDerivative hab hK2
  have hℓ := eVariationOn_snd_eq_edist hab hγ h hf
  rw [eVariationOn_eq_lintegral_metricDerivative hab hK2, ← hz] at hℓ
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_lipschitzWith_one_of_edist_eq (z := z) (z' := z')
    (L := (edist z z').toNNReal) (ENNReal.coe_toNNReal (edist_ne_top _ _)).symm
  obtain ⟨η, hη, hη0, hη1, hηw⟩ := exists_path_of_speed hab hm hv hσ
  rw [hσ0] at hη0
  have hσ1' : σ (edist z z').toReal = z' := hσ1
  rw [hℓ, hσ1'] at hη1
  refine ⟨η, hη, hη0, hη1, le_antisymm ?_ ?_⟩
  · rw [warpedEDist_eq_of_edist_eq f _ _ hz]
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hηw] with t ht
    exact combine_mono le_rfl le_rfl ht
  · have h2 := warpedEDist_le (f := f) hab (lipschitzOnWith_prodMk (lipschitzOnWith_fst hγ) hη)
    rwa [hη0, hη1] at h2

end TopComb.WarpedProducts
