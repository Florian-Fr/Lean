module

public import TopComb.WarpedProducts.Fibres
public import TopComb.LengthSpaces.HopfRinow
import TopComb.MetricGluing.PointwiseLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Topology and shortest paths of warped products

Let `X` and `Y` be length spaces and `f : X → ℝ` a continuous function.

* `warpedEDist_eq_zero_iff`: two points `(x, y) ≠ (x', y')` have distance zero if and only if
  `x = x'` and `f x = 0`. So the warped product arises from `X × Y` by the identification of the
  points of each fibre over a zero of `f` (`WarpedProduct.mk_eq_mk_iff'`).
* `WarpedProduct.homeomorph`: if `f` has no zeros, then `X ×_f Y` has the topology of the product.
* `WarpedProduct.completeSpace`: if `X` and `Y` are complete, then `X ×_f Y` is complete, also if
  `f` has zeros. If they are in addition locally compact and `f` has no zeros, then any two points
  are joined by a shortest path (`WarpedProduct.isGeodesicSpace`).
* `WarpedProduct.eVariationOn_mk`: the length of a Lipschitz path of `X × Y` for the metric of
  `X ×_f Y` is the integral by which the metric was defined.
* `WarpedProduct.exists_lift`: Lipschitz paths of `X ×_f Y` that avoid the zeros of `f` come from
  Lipschitz paths of `X × Y`. So the statements on the projections of shortest paths hold for all
  shortest paths of the metric space `X ×_f Y` (`WarpedProduct.exists_components`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Subsection 3.6.4.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal

noncomputable section

namespace TopComb.WarpedProducts

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : C(X, ℝ)} {γ : ℝ → X × Y} {a b : ℝ}
  {K : ℝ≥0} {x x' : X} {y y' : Y}

/-! ### Local lower bounds -/

/-- The projection of a path to the base stays near the start. -/
theorem edist_fst_le_warpedLength (hγ : LipschitzOnWith K γ (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : edist (γ a).1 (γ t).1 ≤ warpedLength f γ a b := by
  have h := hγ.mono (Icc_subset_Icc le_rfl ht.2)
  refine (le_lintegral_metricDerivative ht.1 (lipschitzOnWith_fst h)).trans
    ((lintegral_fst_le_warpedLength f γ a t).trans ?_)
  rw [← warpedLength_add ht.1 ht.2]
  exact le_self_add

/-- **Local lower bound of the distance.** Let `m ≤ |f|` on the ball of radius `r` about `x`. If the
distance of `(x', y)` and `q` is less than `r - d(x, x')`, it is at least the distance in the direct
product, where the distances of `Y` are multiplied by `m`. -/
theorem combine_edist_le_warpedEDist {r m : ℝ≥0∞} (hm : ∀ z, edist x z < r → m ≤ ‖f z‖ₑ)
    {q : X × Y} (hq : edist x x' + warpedEDist f (x', y) q < r) :
    combine m (edist x' q.1) (edist y q.2) ≤ warpedEDist f (x', y) q := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  have h1 : warpedEDist f (x', y) q < r - edist x x' := lt_tsub_iff_left.2 hq
  obtain ⟨γ, K, hK, h0, h1, hl⟩ := exists_path_of_warpedEDist_lt (lt_min hs h1)
  have h2 := combine_edist_le_warpedLength (f := f) (m := m) zero_le_one hK fun t ht => hm _ ?_
  · rw [h0, h1] at h2
    exact h2.trans (hl.le.trans (min_le_left _ _))
  · refine (edist_triangle x x' _).trans_lt (lt_tsub_iff_left.1 ?_)
    have h3 := edist_fst_le_warpedLength (f := f) hK ht
    rw [h0] at h3
    exact h3.trans_lt (hl.trans_le (min_le_right _ _))

theorem exists_ball_of_eventually {P : X → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ z, edist x z < r → P z := by
  obtain ⟨r, hr, hr'⟩ := EMetric.mem_nhds_iff.1 h
  exact ⟨r, hr, fun z hz => hr' (by rwa [Metric.mem_eball, edist_comm])⟩

theorem exists_ball_le (h : f x ≠ 0) : ∃ m : ℝ≥0, 0 < m ∧ ∃ r : ℝ≥0∞, 0 < r ∧
    ∀ z, edist x z < r → (m : ℝ≥0∞) ≤ ‖f z‖ₑ := by
  have h0 : 0 < ‖f x‖₊ := nnNorm_pos.2 h
  have h1 : Tendsto (fun z => ‖f z‖₊) (𝓝 x) (𝓝 ‖f x‖₊) := (f.continuous.nnNorm).tendsto x
  obtain ⟨r, hr, hr'⟩ := exists_ball_of_eventually
    (h1.eventually_const_lt (half_lt_self h0))
  refine ⟨‖f x‖₊ / 2, half_pos h0, r, hr, fun z hz => ?_⟩
  exact ENNReal.coe_le_coe.2 (hr' z hz).le

/-- **Points at distance zero.** Two points of `X × Y` have distance zero in the warped product if
and only if they are equal, or lie over the same zero of `f`. -/
theorem warpedEDist_eq_zero_iff [IsLengthSpace Y] :
    warpedEDist f (x, y) (x', y') = 0 ↔ x = x' ∧ (y = y' ∨ f x = 0) := by
  constructor
  · intro h
    have h1 : x = x' := edist_eq_zero.1
      (nonpos_iff_eq_zero.1 ((edist_fst_le_warpedEDist f (x, y) (x', y')).trans_eq h))
    refine ⟨h1, or_iff_not_imp_right.2 fun hf => ?_⟩
    obtain ⟨m, hm, r, hr, hr'⟩ := exists_ball_le hf
    have h2 := combine_edist_le_warpedEDist (x' := x) (y := y) (q := (x', y')) hr'
      (by rwa [h, edist_self, add_zero])
    have h3 := (mul_le_combine _ _ _).trans (h2.trans_eq h)
    exact edist_eq_zero.1 ((mul_eq_zero.1 (nonpos_iff_eq_zero.1 h3)).resolve_left
      (ENNReal.coe_pos.2 hm).ne')
  · rintro ⟨rfl, rfl | h⟩
    · exact warpedEDist_self _
    · exact warpedEDist_same_fst_of_eq_zero h _ _

/-! ### Lipschitz maps on an interval -/

/-- A path on `[a, b]` with `d(g t, g s) ≤ C |t - s|` for all `t` and all `s` near `t` has the
Lipschitz constant `C`. -/
theorem lipschitzOnWith_Icc_of_eventually {Z : Type*} [PseudoEMetricSpace Z] {g : ℝ → Z} {C : ℝ≥0}
    (hC : C ≠ 0) (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, edist (g t) (g s) ≤ C * edist t s) :
    LipschitzOnWith C g (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  have hp : LipschitzWith 1 fun s : ℝ => (projIcc a b hab s : ℝ) := by
    simpa [Function.comp_def] using (LipschitzWith.subtype_val (Icc a b)).comp
      (LipschitzWith.projIcc hab)
  have h1 : LipschitzWith C fun s : ℝ => g (projIcc a b hab s) := by
    refine MetricGluing.lipschitzWith_of_eventually hC fun s => ?_
    have h2 : Tendsto (fun s : ℝ => (projIcc a b hab s : ℝ)) (𝓝 s)
        (𝓝[Icc a b] (projIcc a b hab s : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hp.continuous.tendsto s, .of_forall fun u => (projIcc a b hab u).2⟩
    filter_upwards [h2.eventually (h _ (projIcc a b hab s).2)] with u hu
    refine hu.trans ?_
    gcongr
    simpa using hp s u
  intro s hs t ht
  simpa [projIcc_of_mem hab hs, projIcc_of_mem hab ht] using h1 s t

namespace WarpedProduct

/-! ### The topology -/

/-- **Which points are identified**: `(x, y)` and `(x', y')` give the same point of the warped
product if and only if they are equal, or lie over the same zero of `f`. -/
theorem mk_eq_mk_iff' [IsLengthSpace Y] :
    mk f x y = mk f x' y' ↔ x = x' ∧ (y = y' ∨ f x = 0) :=
  mk_eq_mk_iff.trans warpedEDist_eq_zero_iff

variable [IsLengthSpace X] [IsLengthSpace Y]

theorem edist_mk_le (f : C(X, ℝ)) (x x' : X) (y y' : Y) :
    edist (mk f x y) (mk f x' y') ≤ edist x x' + ‖f x'‖ₑ * edist y y' :=
  (warpedEDist_triangle (x, y) (x', y) (x', y')).trans
    (add_le_add (warpedEDist_same_snd f x x' y).le (warpedEDist_same_fst_le f x' y y'))

/-- The map from the product to the warped product is continuous. -/
theorem continuous_mk (f : C(X, ℝ)) : Continuous fun p : X × Y => mk f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_edist_tendsto_0.2 ?_
  have h1 : Tendsto (fun q : X × Y => edist q.1 p.1 + ‖f p.1‖ₑ * edist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have h2 : Tendsto (fun q : X × Y => edist q.1 p.1) (𝓝 p) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 (continuous_fst.tendsto p)
    have h3 : Tendsto (fun q : X × Y => edist q.2 p.2) (𝓝 p) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 (continuous_snd.tendsto p)
    simpa using h2.add (ENNReal.Tendsto.const_mul h3 (.inr (eNorm_ne_top (x := f p.1))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun q => edist_mk_le f _ _ _ _

omit [IsLengthSpace X] in
theorem bijective_mk (hf : ∀ x, f x ≠ 0) :
    Function.Bijective fun p : X × Y => mk f p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · have h1 := mk_eq_mk_iff'.1 h
    exact Prod.ext h1.1 (h1.2.resolve_right (hf _))
  · obtain ⟨x, y, rfl⟩ := p.exists_eq_mk
    exact ⟨(x, y), rfl⟩

/-- **The topology of the warped product.** If `f` has no zeros, the warped product of length spaces
is homeomorphic to the product. -/
def homeomorph (f : C(X, ℝ)) (hf : ∀ x, f x ≠ 0) : X × Y ≃ₜ WarpedProduct f Y where
  toEquiv := Equiv.ofBijective _ (bijective_mk hf)
  continuous_toFun := continuous_mk f
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    change ContinuousAt (Equiv.ofBijective _ (bijective_mk (Y := Y) hf)).symm p
    generalize he : Equiv.ofBijective _ (bijective_mk (Y := Y) hf) = e
    have he' (p : X × Y) : e p = mk f p.1 p.2 := by rw [← he]; rfl
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective p
    refine EMetric.tendsto_nhds.2 fun ε hε => ?_
    change ∀ᶠ q in _, edist (e.symm q) (e.symm (e (x, y))) < ε
    rw [e.symm_apply_apply]
    obtain ⟨m, hm, r, hr, hr'⟩ := exists_ball_le (hf x)
    have hm' : (m : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 hm).ne'
    filter_upwards [Metric.eball_mem_nhds (e (x, y)) (lt_min hr (lt_min hε
      (ENNReal.mul_pos hm' hε.ne')))] with q hq
    obtain ⟨⟨x', y'⟩, rfl⟩ := e.surjective q
    rw [e.symm_apply_apply]
    have hq' : warpedEDist f (x, y) (x', y') < min r (min ε (m * ε)) := by
      rw [Metric.mem_eball, edist_comm, he', he'] at hq
      exact hq
    have h1 := combine_edist_le_warpedEDist (x' := x) (y := y) (q := (x', y')) hr'
      (by rw [edist_self, zero_add]; exact hq'.trans_le (min_le_left _ _))
    have h2 := (le_combine _ _ _).trans_lt (h1.trans_lt (hq'.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))))
    have h3 := (mul_le_combine _ _ _).trans_lt (h1.trans_lt (hq'.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))
    rw [edist_comm, Prod.edist_eq]
    exact max_lt h2 ((ENNReal.mul_lt_mul_iff_right hm' ENNReal.coe_ne_top).1 h3)

@[simp]
theorem homeomorph_apply (f : C(X, ℝ)) (hf : ∀ x, f x ≠ 0) (p : X × Y) :
    homeomorph f hf p = mk f p.1 p.2 := rfl

/-- **The warped product of complete length spaces is complete**, also if the function has zeros. -/
instance completeSpace [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (WarpedProduct f Y) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose x y hxy using fun n => (u n).exists_eq_mk
  have hx : CauchySeq x := by
    have h := lipschitzWith_fst.uniformContinuous.comp_cauchySeq hu
    have h1 : fst ∘ u = x := funext fun n => by rw [Function.comp_apply, hxy, fst_mk]
    rwa [h1] at h
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx
  by_cases hf : f x₀ = 0
  · -- The points approach a fibre that is a single point of the warped product.
    refine ⟨mk f x₀ (y 0), tendsto_iff_edist_tendsto_0.2 ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hx₀) (fun _ => zero_le) fun n => ?_
    simpa [hxy n, hf] using edist_mk_le f (x n) x₀ (y n) (y 0)
  · obtain ⟨m, hm, r, hr, hr'⟩ := exists_ball_le hf
    have hm' : (m : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 hm).ne'
    have hy : CauchySeq y := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N₁, hN₁⟩ := EMetric.cauchySeq_iff.1 hu (min (r / 2) (m * ε))
        (lt_min (ENNReal.half_pos hr.ne') (ENNReal.mul_pos hm' hε.ne'))
      obtain ⟨N₂, hN₂⟩ := EMetric.tendsto_atTop.1 hx₀ (r / 2) (ENNReal.half_pos hr.ne')
      refine ⟨max N₁ N₂, fun k hk l hl => ?_⟩
      have h1 := hN₁ k (le_of_max_le_left hk) l (le_of_max_le_left hl)
      have h2 := hN₂ k (le_of_max_le_right hk)
      rw [hxy k, hxy l, edist_mk] at h1
      rw [edist_comm] at h2
      have h3 := combine_edist_le_warpedEDist (x' := x k) (y := y k) (q := (x l, y l)) hr' (by
        refine (ENNReal.add_lt_add h2 (h1.trans_le (min_le_left _ _))).trans_eq ?_
        exact ENNReal.add_halves r)
      exact (ENNReal.mul_lt_mul_iff_right hm' ENNReal.coe_ne_top).1
        ((mul_le_combine _ _ _).trans_lt (h3.trans_lt (h1.trans_le (min_le_right _ _))))
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hy
    refine ⟨mk f x₀ y₀, ?_⟩
    have h := ((continuous_mk f).tendsto (x₀, y₀)).comp (hx₀.prodMk_nhds hy₀)
    exact h.congr fun n => (hxy n).symm

/-- **Shortest paths exist** in the warped product of complete, locally compact length spaces, if
the function has no zeros. -/
theorem isGeodesicSpace [CompleteSpace X] [CompleteSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] (hf : ∀ x, f x ≠ 0) : IsGeodesicSpace (WarpedProduct f Y) := by
  have : LocallyCompactSpace (WarpedProduct f Y) :=
    (homeomorph f hf).symm.isClosedEmbedding.locallyCompactSpace
  exact LengthSpaces.isGeodesicSpace_of_completeSpace

/-! ### The length of paths for the metric of the warped product -/

/-- The image of a Lipschitz path is Lipschitz. -/
theorem exists_lipschitzOnWith_mk (f : C(X, ℝ)) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => mk f (γ t).1 (γ t).2) (Icc a b) := by
  obtain ⟨M, hM⟩ := exists_enorm_le f hγ.continuousOn
  refine ⟨K + M * K, fun s hs t ht => (edist_mk_le f _ _ _ _).trans ?_⟩
  push_cast
  rw [add_mul, mul_assoc]
  gcongr
  · exact lipschitzOnWith_fst hγ hs ht
  · exact hM t ht
  · exact lipschitzOnWith_snd hγ hs ht

/-- **The speed for the metric of the warped product** is `√(|γ₁'|² + f(γ₁)² |γ₂'|²)` at almost all
parameters. -/
theorem ae_metricDerivative_mk (f : C(X, ℝ)) (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      metricDerivative (fun t => mk f (γ t).1 (γ t).2) t = warpedSpeed f γ t := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_mk f hγ
  have hK2 := lipschitzOnWith_snd hγ
  -- The upper bound.
  have hle : ∀ᵐ t ∂volume.restrict (Ioc a b),
      metricDerivative (fun t => mk f (γ t).1 (γ t).2) t ≤ warpedSpeed f γ t := by
    have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
        edist (mk f (γ s).1 (γ s).2) (mk f (γ t).1 (γ t).2) ≤
          ∫⁻ r in Ioc s t, warpedSpeed f γ r := by
      rw [edist_mk]
      exact warpedEDist_le (γ := γ) (a := s) (b := t) hst (hγ.mono (Icc_subset_Icc hs.1 ht.2))
    have h := ae_metricDerivative_le (γ := fun t => mk f (γ t).1 (γ t).2) (m := warpedSpeed f γ)
      (a := a) (b := b) (by rw [uIoc_of_le hab]; exact aemeasurable_warpedSpeed f hab hγ)
      (by rw [uIoc_of_le hab]; exact warpedLength_ne_top f hγ) (fun s hs u hu => by
        rw [uIcc_of_le hab] at hs hu
        rcases le_total s u with hsu | hsu
        · rw [uIoc_of_le hsu]
          exact key s u hs hu hsu
        · rw [uIoc_comm, uIoc_of_le hsu, edist_comm]
          exact key u s hu hs hsu)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (h.mono fun t ht htI => ht ?_)
    rw [uIcc_of_le hab]
    exact Ioc_subset_Icc_self htI
  filter_upwards [hle, ae_tendsto_metricDerivative hab (lipschitzOnWith_fst hγ),
    ae_tendsto_metricDerivative hab hK2, ae_tendsto_metricDerivative hab hC,
    ae_metricDerivative_le_of_lipschitzOnWith hK2, ae_mem_Ioo a b] with t h0 h1 h2 h3 h4 ht
  refine le_antisymm h0 ?_
  -- The lower bound, first with a factor `c < 1`.
  set F := ‖f (γ t).1‖ₑ with hF
  set v₁ := metricDerivative (fun s => (γ s).1) t
  set v₂ := metricDerivative (fun s => (γ s).2) t
  have hc (c : ℝ≥0∞) (hc : c < 1) : combine (c * F) v₁ v₂ ≤
      metricDerivative (fun t => mk f (γ t).1 (γ t).2) t := by
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ≥0∞, 0 < r ∧ ∀ z, edist (γ t).1 z < r → c * F ≤ ‖f z‖ₑ := by
      rcases eq_or_ne F 0 with h | h
      · exact ⟨1, one_pos, fun z _ => by simp [h]⟩
      · have h5 : Tendsto (fun z => ‖f z‖ₑ) (𝓝 (γ t).1) (𝓝 F) := (f.continuous.eNorm).tendsto _
        have h6 : c * F < F := by
          conv_rhs => rw [← one_mul F]
          exact (ENNReal.mul_lt_mul_iff_left h eNorm_ne_top).2 hc
        obtain ⟨r, hr, hr'⟩ := exists_ball_of_eventually (h5.eventually_const_lt h6)
        exact ⟨r, hr, fun z hz => (hr' z hz).le⟩
    have hcont : Tendsto (fun s => edist (mk f (γ s).1 (γ s).2) (mk f (γ t).1 (γ t).2)) (𝓝[≠] t)
        (𝓝 0) := tendsto_iff_edist_tendsto_0.1
      ((hC.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)).mono_left nhdsWithin_le_nhds)
    have hlim : Tendsto (fun s => combine 1 (edist (γ s).1 (γ t).1 / edist s t)
        (c * F * (edist (γ s).2 (γ t).2 / edist s t))) (𝓝[≠] t)
        (𝓝 (combine 1 v₁ (c * F * v₂))) :=
      (continuous_combine.tendsto (v₁, c * F * v₂)).comp (h1.prodMk_nhds
        (ENNReal.Tendsto.const_mul h2 (.inr (ENNReal.mul_ne_top (hc.trans ENNReal.one_lt_top).ne
          eNorm_ne_top))))
    rw [combine_eq_one]
    refine le_of_tendsto_of_tendsto hlim h3 ?_
    filter_upwards [hcont.eventually_lt_const hr] with s hs
    rw [edist_comm, edist_mk] at hs
    have h5 := combine_edist_le_warpedEDist (x' := (γ t).1) (y := (γ t).2) (q := γ s) hr'
      (by rwa [edist_self, zero_add])
    rw [← combine_eq_one, div_eq_mul_inv, div_eq_mul_inv, mul_comm _ (edist s t)⁻¹,
      mul_comm _ (edist s t)⁻¹, combine_mul, div_eq_mul_inv, mul_comm _ (edist s t)⁻¹]
    gcongr
    rw [edist_comm, edist_comm (γ s).2, edist_comm (mk f (γ s).1 _), edist_mk]
    exact h5
  have hlim : Tendsto (fun c : ℝ≥0∞ => combine (c * F) v₁ v₂) (𝓝[<] 1) (𝓝 (combine F v₁ v₂)) := by
    have h5 : Tendsto (fun c : ℝ≥0∞ => c * (F * v₂)) (𝓝[<] 1) (𝓝 (1 * (F * v₂))) :=
      (ENNReal.Tendsto.mul_const tendsto_id (.inl one_ne_zero)).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h5
    have h6 := (continuous_combine.tendsto (v₁, F * v₂)).comp
      (tendsto_const_nhds (x := v₁).prodMk_nhds h5)
    rw [combine_eq_one F]
    refine h6.congr fun c => ?_
    rw [Function.comp_apply, combine_eq_one (c * F), mul_assoc]
  have : (𝓝[<] (1 : ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hc)

/-- **The length for the metric of the warped product** of a Lipschitz path of `X × Y` is the
integral `∫ √(|γ₁'|² + f(γ₁)² |γ₂'|²) dt` by which the metric was defined. -/
theorem eVariationOn_mk (f : C(X, ℝ)) (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    eVariationOn (fun t => mk f (γ t).1 (γ t).2) (Icc a b) = warpedLength f γ a b := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_mk f hγ
  rw [eVariationOn_eq_lintegral_metricDerivative hab hC]
  exact lintegral_congr_ae (ae_metricDerivative_mk f hab hγ)

/-! ### Paths that avoid the zeros -/

/-- **Lifts of paths.** A Lipschitz path of the warped product that avoids the fibres over the zeros
of `f` is the image of a Lipschitz path of `X × Y`. -/
theorem exists_lift {Γ : ℝ → WarpedProduct f Y} (hΓ : LipschitzOnWith K Γ (Icc a b))
    (hf : ∀ t ∈ Icc a b, f (fst (Γ t)) ≠ 0) :
    ∃ (γ : ℝ → X × Y) (C : ℝ≥0), LipschitzOnWith C γ (Icc a b) ∧
      ∀ t, Γ t = mk f (γ t).1 (γ t).2 := by
  choose x y hxy using fun t => (Γ t).exists_eq_mk
  have hx (t : ℝ) : fst (Γ t) = x t := by rw [hxy, fst_mk]
  simp only [hx] at hf
  have hx1 : LipschitzOnWith K x (Icc a b) := fun s hs t ht => by
    rw [← hx, ← hx]
    refine (lipschitzWith_fst _ _).trans ?_
    simpa using hΓ hs ht
  rcases (Icc a b).eq_empty_or_nonempty with he | hne
  · exact ⟨fun t => (x t, y t), 0, by simp [he], hxy⟩
  -- A positive lower bound of `|f|` along the path.
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    ((f.continuous.comp_continuousOn hx1.continuousOn).nnNorm)
  set m := ‖f (x t₀)‖₊ / 2 with hm
  have hm0 : 0 < m := half_pos (nnNorm_pos.2 (hf t₀ ht₀))
  have hy : LipschitzOnWith (m⁻¹ * (K + 1)) y (Icc a b) := by
    refine lipschitzOnWith_Icc_of_eventually (by positivity) fun t ht => ?_
    have h1 : m < ‖f (x t)‖₊ := (half_lt_self (nnNorm_pos.2 (hf t₀ ht₀))).trans_le (hmin ht)
    obtain ⟨r, hr, hr'⟩ := exists_ball_of_eventually
      (((f.continuous.nnNorm).tendsto (x t)).eventually_const_lt h1)
    have h2 : Tendsto (fun s => edist (Γ s) (Γ t)) (𝓝[Icc a b] t) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 (hΓ.continuousOn t ht)
    filter_upwards [h2.eventually_lt_const hr, self_mem_nhdsWithin] with s hs hsI
    rw [edist_comm, hxy s, hxy t, edist_mk] at hs
    have h3 := combine_edist_le_warpedEDist (m := m) (x' := x t) (y := y t) (q := (x s, y s))
      (fun z hz => ENNReal.coe_le_coe.2 (hr' z hz).le)
      (by rwa [edist_self, zero_add])
    have h4 := (mul_le_combine _ _ _).trans h3
    rw [← edist_mk, ← hxy, ← hxy] at h4
    have h5 := h4.trans (hΓ ht hsI)
    push_cast
    rw [ENNReal.coe_inv hm0.ne', mul_assoc]
    calc edist (y t) (y s) = (m : ℝ≥0∞)⁻¹ * (m * edist (y t) (y s)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hm0.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ (m : ℝ≥0∞)⁻¹ * ((K + 1) * edist t s) := by
          refine mul_le_mul_right (h5.trans ?_) _
          gcongr
          exact le_self_add
  exact ⟨fun t => (x t, y t), _, lipschitzOnWith_prodMk hx1 hy, hxy⟩

/-- **The components of a shortest path.** Let `Γ` be a shortest path of the warped product that
avoids the fibres over the zeros of `f`. It has the form `Γ t = (α t, β t)`, where `β` is a
shortest path of `Y`, up to the parametrization, and `α` is a Lipschitz path of `X`. If `z` and `z'`
are points of a strictly intrinsic space `Y'` with the distance of the ends of `β`, then there is a
path `η` from `z` to `z'` in `Y'` such that `t ↦ (α t, η t)` is a shortest path of `X ×_f Y'`. -/
theorem exists_components {Γ : ℝ → WarpedProduct f Y} {p q : WarpedProduct f Y}
    (hΓ : IsGeodesicSegment Γ p q) (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (fst (Γ t)) ≠ 0) :
    ∃ (α : ℝ → X) (β : ℝ → Y), ContinuousOn α (Icc 0 1) ∧ ContinuousOn β (Icc 0 1) ∧
      (∀ t, Γ t = mk f (α t) (β t)) ∧ eVariationOn β (Icc 0 1) = edist (β 0) (β 1) ∧
      ∀ {Y' : Type*} [MetricSpace Y'] [IsStrictlyIntrinsic Y'] (z z' : Y'),
        edist z z' = edist (β 0) (β 1) → ∃ η : ℝ → Y', ContinuousOn η (Icc 0 1) ∧ η 0 = z ∧
          η 1 = z' ∧ eVariationOn (fun t => mk f (α t) (η t)) (Icc 0 1) =
            edist (mk f (α 0) z) (mk f (α 1) z') := by
  obtain ⟨γ, C, hγ, hΓγ⟩ := exists_lift hΓ.lipschitzOnWith hf
  have h1 : warpedLength f γ 0 1 ≤ warpedEDist f (γ 0) (γ 1) := by
    rw [← eVariationOn_mk f zero_le_one hγ, ← funext hΓγ, hΓ.eVariationOn_eq, ← hΓ.source,
      ← hΓ.target, hΓγ, hΓγ]
    exact le_rfl
  have h2 : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), f (γ t).1 ≠ 0 := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_)
    have h3 := hf t (Ioc_subset_Icc_self ht)
    rwa [hΓγ, fst_mk] at h3
  refine ⟨fun t => (γ t).1, fun t => (γ t).2, (lipschitzOnWith_fst hγ).continuousOn,
    (lipschitzOnWith_snd hγ).continuousOn, hΓγ, eVariationOn_snd_eq_edist zero_le_one hγ h1 h2,
    fun z z' hz => ?_⟩
  obtain ⟨η, hη, hη0, hη1, hl⟩ := exists_shortest_of_edist_eq zero_le_one hγ h1 h2 hz
  refine ⟨η, hη.continuousOn, hη0, hη1, ?_⟩
  exact (eVariationOn_mk f zero_le_one
    (lipschitzOnWith_prodMk (lipschitzOnWith_fst hγ) hη)).trans hl

end WarpedProduct

end TopComb.WarpedProducts
