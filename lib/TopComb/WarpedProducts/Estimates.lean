module

public import TopComb.WarpedProducts.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Estimates for warped products

Let `X ×_f Y` be a warped product. On a region where `m ≤ |f| ≤ M` its distance lies between the
distances of the direct products of `X` with the spaces `m Y` and `M Y`:

* `combine_edist_le_warpedLength`: a path along which `m ≤ |f|` has at least the length
  `√(d(x, x')² + m² d(y, y')²)`.
* `warpedEDist_le_combine`: an upper bound with the maximum of `|f|` near `x`, for length spaces.

It follows that the projection to the base `X` does not increase distances
(`edist_fst_le_warpedEDist`), that the copies `X × {y}` are isometric to `X`
(`warpedEDist_same_snd`), that the distance grows with `|f|` (`warpedEDist_mono`), and that for a
constant function `f = c` the distance is `√(d(x, x')² + c² d(y, y')²)`
(`warpedEDist_of_abs_eq`). So the direct product is the warped product with `f = 1`
(`WarpedProduct.directProductEquiv`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Subsection 3.6.4.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal

noncomputable section

namespace TopComb.WarpedProducts

/-! ### Inequalities for the Pythagorean sum -/

/-- The inequality of Cauchy and Schwarz for `combine`. -/
theorem mul_add_mul_le_combine_mul (m U V u v : ℝ≥0∞) :
    U * u + m * V * (m * v) ≤ combine m U V * combine m u v := by
  have h := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2)) ![U, m * V] ![u, m * v]
    Real.HolderConjugate.two_two
  simpa [combine, ENNReal.rpow_two] using h

theorem combine_add_left_le (m u v e : ℝ≥0∞) : combine m (u + e) v ≤ combine m u v + e := by
  have h1 : combine m (u + e) v ^ 2 ≤ (combine m u v + e) ^ 2 := by
    rw [combine_sq, add_sq, add_sq, combine_sq]
    have h2 : 2 * u * e ≤ 2 * combine m u v * e := by
      gcongr
      exact le_combine m u v
    calc u ^ 2 + 2 * u * e + e ^ 2 + (m * v) ^ 2
        = (u ^ 2 + (m * v) ^ 2) + 2 * u * e + e ^ 2 := by ring
      _ ≤ _ := by gcongr
  simpa only [sq_rpow_half] using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem le_of_forall_le_add_mul {A B : ℝ≥0∞} {C : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → A ≤ B + C * ε) :
    A ≤ B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h1 : 0 < ε / (C + 1) := div_pos hε (by positivity)
  refine (h _ h1).trans ?_
  gcongr
  rw [← ENNReal.coe_mul]
  refine ENNReal.coe_le_coe.2 ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  gcongr
  exact le_self_add

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f g : C(X, ℝ)}
  {γ : ℝ → X × Y} {a b : ℝ} {K K₁ K₂ : ℝ≥0} {m M : ℝ≥0∞} {x x' : X} {y y' : Y}

/-! ### Lower bounds -/

/-- **Lower bound of the length.** If `m ≤ |f|` along the path, its length is at least the distance
of the ends in the direct product, where the distances of `Y` are multiplied by `m`. -/
theorem combine_edist_le_warpedLength (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b))
    (hm : ∀ t ∈ Icc a b, m ≤ ‖f (γ t).1‖ₑ) :
    combine m (edist (γ a).1 (γ b).1) (edist (γ a).2 (γ b).2) ≤ warpedLength f γ a b := by
  have hm' : m ≠ ∞ := ne_top_of_le_ne_top eNorm_ne_top (hm a (left_mem_Icc.2 hab))
  set U := edist (γ a).1 (γ b).1
  set V := edist (γ a).2 (γ b).2
  have h1 := lipschitzOnWith_fst hγ
  have h2 := lipschitzOnWith_snd hγ
  have hD : combine m U V ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨edist_ne_top _ _,
    ENNReal.mul_ne_top hm' (edist_ne_top _ _)⟩) (combine_le_add _ _ _)
  rcases eq_or_ne (combine m U V) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  refine (ENNReal.mul_le_mul_iff_right h0 hD).1 ?_
  calc combine m U V * combine m U V
      = U * U + m * V * (m * V) := by rw [← sq, combine_sq, sq, sq]
    _ ≤ U * (∫⁻ t in Ioc a b, metricDerivative (fun s => (γ s).1) t) +
        m * V * (m * ∫⁻ t in Ioc a b, metricDerivative (fun s => (γ s).2) t) := by
        gcongr
        · exact le_lintegral_metricDerivative hab h1
        · exact le_lintegral_metricDerivative hab h2
    _ = ∫⁻ t in Ioc a b, (U * metricDerivative (fun s => (γ s).1) t +
        m * V * (m * metricDerivative (fun s => (γ s).2) t)) := by
        rw [lintegral_add_left' ((aemeasurable_metricDerivative hab h1).const_mul _),
          lintegral_const_mul'' _ (aemeasurable_metricDerivative hab h1),
          lintegral_const_mul'' _ ((aemeasurable_metricDerivative hab h2).const_mul _),
          lintegral_const_mul'' _ (aemeasurable_metricDerivative hab h2)]
    _ ≤ ∫⁻ t in Ioc a b, combine m U V * warpedSpeed f γ t := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Ioo a b] with t ht
        refine (mul_add_mul_le_combine_mul m U V _ _).trans ?_
        unfold warpedSpeed
        gcongr
        exact hm t (Ioo_subset_Icc_self ht)
    _ = combine m U V * warpedLength f γ a b := lintegral_const_mul' _ _ hD

/-- A path is at least as long as its projection to the base. -/
theorem lintegral_fst_le_warpedLength (f : C(X, ℝ)) (γ : ℝ → X × Y) (a b : ℝ) :
    ∫⁻ t in Ioc a b, metricDerivative (fun s => (γ s).1) t ≤ warpedLength f γ a b :=
  lintegral_mono fun _ => le_combine _ _ _

/-- **The projection to the base does not increase distances.** -/
theorem edist_fst_le_warpedEDist (f : C(X, ℝ)) (p q : X × Y) :
    edist p.1 q.1 ≤ warpedEDist f p q := by
  refine le_warpedEDist_iff.2 fun γ a b K hab hK h0 h1 => ?_
  rw [← h0, ← h1]
  exact (le_lintegral_metricDerivative hab (lipschitzOnWith_fst hK)).trans
    (lintegral_fst_le_warpedLength f γ a b)

/-- **The distance grows with the function.** -/
theorem warpedEDist_mono (h : ∀ x, |f x| ≤ |g x|) (p q : X × Y) :
    warpedEDist f p q ≤ warpedEDist g p q := by
  refine le_warpedEDist_iff.2 fun γ a b K hab hK h0 h1 => ?_
  rw [← h0, ← h1]
  refine (warpedEDist_le hab hK).trans (lintegral_mono fun t => ?_)
  unfold warpedSpeed
  gcongr
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h _)

/-- The distance depends only on `|f|`. -/
theorem warpedEDist_congr (h : ∀ x, |f x| = |g x|) (p q : X × Y) :
    warpedEDist f p q = warpedEDist g p q :=
  le_antisymm (warpedEDist_mono (fun x => (h x).le) p q) (warpedEDist_mono (fun x => (h x).ge) p q)

/-! ### Upper bounds -/

/-- The length of a path with components of Lipschitz constants `K₁` and `K₂`. -/
theorem warpedLength_le (h₁ : LipschitzOnWith K₁ (fun t => (γ t).1) (Icc a b))
    (h₂ : LipschitzOnWith K₂ (fun t => (γ t).2) (Icc a b))
    (hM : ∀ t ∈ Icc a b, ‖f (γ t).1‖ₑ ≤ M) :
    warpedLength f γ a b ≤ combine M K₁ K₂ * ENNReal.ofReal (b - a) := by
  have h : ∀ᵐ t ∂volume.restrict (Ioc a b), warpedSpeed f γ t ≤ combine M K₁ K₂ := by
    filter_upwards [ae_metricDerivative_le_of_lipschitzOnWith h₁,
      ae_metricDerivative_le_of_lipschitzOnWith h₂, ae_mem_Ioo a b] with t h1 h2 h3
    exact combine_mono (hM t (Ioo_subset_Icc_self h3)) h1 h2
  exact (lintegral_mono_ae h).trans_eq (by simp)

theorem lipschitzOnWith_prodMk {α : ℝ → X} {β : ℝ → Y} {I : Set ℝ} (h₁ : LipschitzOnWith K₁ α I)
    (h₂ : LipschitzOnWith K₂ β I) : LipschitzOnWith (max K₁ K₂) (fun t => (α t, β t)) I :=
  h₁.prodMk h₂

theorem edist_le_of_mem_Icc {α : ℝ → X} (h : LipschitzOnWith K α (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : edist (α 0) (α t) ≤ K := by
  refine (h (left_mem_Icc.2 zero_le_one) ht).trans ?_
  conv_rhs => rw [← mul_one (K : ℝ≥0∞)]
  gcongr
  rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
  exact ENNReal.ofReal_le_one.2 ht.2

/-- **Upper bound of the distance.** Let `|f| ≤ M` at the points at distance at most `K₁` from
`x`. If `d(x, x') < K₁` and `d(y, y') < K₂`, then the distance in the warped product is at most
`√(K₁² + (M K₂)²)`. -/
theorem warpedEDist_le_combine [IsLengthSpace X] [IsLengthSpace Y] (h₁ : edist x x' < K₁)
    (h₂ : edist y y' < K₂) (hM : ∀ z, edist x z ≤ K₁ → ‖f z‖ₑ ≤ M) :
    warpedEDist f (x, y) (x', y') ≤ combine M K₁ K₂ := by
  obtain ⟨α, hα, hα'⟩ := exists_lipschitzOnWith h₁
  obtain ⟨β, hβ, hβ'⟩ := exists_lipschitzOnWith h₂
  have h := warpedEDist_le (f := f) zero_le_one (lipschitzOnWith_prodMk hα' hβ')
  rw [hα.source, hα.target, hβ.source, hβ.target] at h
  refine h.trans ((warpedLength_le hα' hβ' fun t ht => hM _ ?_).trans_eq (by simp))
  simpa [hα.source] using edist_le_of_mem_Icc hα' ht

/-- **The copies of the base** `X × {y}` are isometric to `X`. -/
theorem warpedEDist_same_snd [IsLengthSpace X] (f : C(X, ℝ)) (x x' : X) (y : Y) :
    warpedEDist f (x, y) (x', y) = edist x x' := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    (edist_fst_le_warpedEDist f (x, y) (x', y))
  lift edist x x' to ℝ≥0 using edist_ne_top _ _ with d hd
  have h₁ : edist x x' < (d + ε : ℝ≥0) := by
    rw [← hd]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right d hε)
  obtain ⟨α, hα, hα'⟩ := exists_lipschitzOnWith h₁
  have hβ' : LipschitzOnWith 0 (fun _ : ℝ => y) (Icc 0 1) := (LipschitzWith.const y).lipschitzOnWith
  have hL := lipschitzOnWith_prodMk hα' hβ'
  obtain ⟨M, hM⟩ := exists_enorm_le f hL.continuousOn
  have h := warpedEDist_le (f := f) zero_le_one hL
  rw [hα.source, hα.target] at h
  refine h.trans ((warpedLength_le hα' hβ' hM).trans_eq (by simp))

/-- **The fibres**: two points over the same point `x` of the base have at most the distance
`|f x| d(y, y')`. -/
theorem warpedEDist_same_fst_le [IsLengthSpace Y] (f : C(X, ℝ)) (x : X) (y y' : Y) :
    warpedEDist f (x, y) (x, y') ≤ ‖f x‖ₑ * edist y y' := by
  refine le_of_forall_le_add_mul (C := ‖f x‖₊) fun ε hε => ?_
  lift edist y y' to ℝ≥0 using edist_ne_top _ _ with d hd
  have h₁ : edist y y' < (d + ε : ℝ≥0) := by
    rw [← hd]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right d hε)
  obtain ⟨β, hβ, hβ'⟩ := exists_lipschitzOnWith h₁
  have hα' : LipschitzOnWith 0 (fun _ : ℝ => x) (Icc 0 1) := (LipschitzWith.const x).lipschitzOnWith
  have h := warpedEDist_le (f := f) zero_le_one (lipschitzOnWith_prodMk hα' hβ')
  rw [hβ.source, hβ.target] at h
  refine h.trans ((warpedLength_le hα' hβ' (M := ‖f x‖ₑ) fun _ _ => le_rfl).trans ?_)
  refine (mul_le_mul_left (combine_le_add _ _ _) _).trans_eq ?_
  simp [mul_add, eNorm_eq_nnNorm]

/-- The fibre over a zero of `f` has diameter zero. -/
theorem warpedEDist_same_fst_of_eq_zero [IsLengthSpace Y] (h : f x = 0) (y y' : Y) :
    warpedEDist f (x, y) (x, y') = 0 := by
  simpa [h] using warpedEDist_same_fst_le f x y y'

/-- The warped product of length spaces with finite distances has finite distances. -/
theorem warpedEDist_ne_top [IsLengthSpace X] [IsLengthSpace Y] (f : C(X, ℝ)) (p q : X × Y) :
    warpedEDist f p q ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    (warpedEDist_triangle p (q.1, p.2) q)
  · exact (warpedEDist_same_snd f p.1 q.1 p.2).trans_ne (edist_ne_top _ _)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top eNorm_ne_top (edist_ne_top _ _))
      (warpedEDist_same_fst_le f q.1 p.2 q.2)

/-- **Constant functions.** If `|f| = c`, then the distance in the warped product is
`√(d(x, x')² + c² d(y, y')²)`. -/
theorem warpedEDist_of_abs_eq [IsLengthSpace X] [IsLengthSpace Y] {c : ℝ≥0} (h : ∀ x, |f x| = c)
    (p q : X × Y) : warpedEDist f p q = combine c (edist p.1 q.1) (edist p.2 q.2) := by
  have h' (x : X) : ‖f x‖ₑ = c := by
    rw [Real.eNorm_eq_ofReal_abs, h, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm (le_of_forall_le_add_mul (C := 1 + c) fun ε hε => ?_)
    (le_warpedEDist_iff.2 fun γ a b K hab hK h0 h1 => ?_)
  · have e1 : ((edist p.1 q.1).toNNReal : ℝ≥0∞) = edist p.1 q.1 :=
      ENNReal.coe_toNNReal (edist_ne_top _ _)
    have e2 : ((edist p.2 q.2).toNNReal : ℝ≥0∞) = edist p.2 q.2 :=
      ENNReal.coe_toNNReal (edist_ne_top _ _)
    have hε' : (0 : ℝ≥0∞) ≠ ε := (ENNReal.coe_pos.2 hε).ne
    have h1 : edist p.1 q.1 < ((edist p.1 q.1).toNNReal + ε : ℝ≥0) := by
      rw [ENNReal.coe_add, e1]
      exact ENNReal.lt_add_right (edist_ne_top _ _) hε'.symm
    have h2 : edist p.2 q.2 < ((edist p.2 q.2).toNNReal + ε : ℝ≥0) := by
      rw [ENNReal.coe_add, e2]
      exact ENNReal.lt_add_right (edist_ne_top _ _) hε'.symm
    refine (warpedEDist_le_combine (f := f) h1 h2 fun z _ => (h' z).le).trans ?_
    rw [ENNReal.coe_add, e1, ENNReal.coe_add, e2]
    refine (combine_add_le _ _ _ _).trans ?_
    refine (add_le_add_left (combine_add_left_le _ _ _ _) _).trans_eq ?_
    push_cast
    ring
  · rw [← h0, ← h1]
    exact combine_edist_le_warpedLength hab hK fun t _ => (h' _).ge

namespace WarpedProduct

/-- The distances of a warped product of length spaces are finite. -/
instance [IsLengthSpace X] [IsLengthSpace Y] : MetricSpace (WarpedProduct f Y) :=
  EMetricSpace.toMetricSpace fun p q => by
    obtain ⟨x, y, rfl⟩ := p.exists_eq_mk
    obtain ⟨x', y', rfl⟩ := q.exists_eq_mk
    exact warpedEDist_ne_top f _ _

/-- The projection of the warped product to the base. -/
def fst : WarpedProduct f Y → X :=
  SeparationQuotient.lift (fun p => ((warpedStructure f Y).toSpace.symm p).1) fun p q h => by
    rw [← edist_eq_zero, ← nonpos_iff_eq_zero, ← EMetric.inseparable_iff.1 h]
    exact edist_fst_le_warpedEDist f _ _

@[simp]
theorem fst_mk (x : X) (y : Y) : fst (mk f x y) = x := rfl

theorem lipschitzWith_fst : LipschitzWith 1 (fst : WarpedProduct f Y → X) := fun p q => by
  obtain ⟨x, y, rfl⟩ := p.exists_eq_mk
  obtain ⟨x', y', rfl⟩ := q.exists_eq_mk
  simpa [edist_mk] using edist_fst_le_warpedEDist f (x, y) (x', y')

/-- The base is isometric to each of its copies `X × {y}` in the warped product. -/
theorem isometry_mk_left [IsLengthSpace X] (f : C(X, ℝ)) (y : Y) :
    Isometry fun x => mk f x y := fun x x' => warpedEDist_same_snd f x x' y

/-- **The direct product is a warped product**, with a function of absolute value `1`. -/
def directProductEquiv [IsLengthSpace X] [IsLengthSpace Y] (f : C(X, ℝ)) (hf : ∀ x, |f x| = 1) :
    WarpedProduct f Y ≃ᵢ WithLp 2 (X × Y) :=
  isometryEquivOfMap (WithLp.toLp 2) (WithLp.toLp_surjective 2) fun p q => by
    rw [warpedEDist_of_abs_eq (c := 1) (by simpa using hf), WithLp.prod_edist_eq_add (by simp)]
    simp [combine]

@[simp]
theorem directProductEquiv_mk [IsLengthSpace X] [IsLengthSpace Y] (f : C(X, ℝ))
    (hf : ∀ x, |f x| = 1) (x : X) (y : Y) :
    directProductEquiv f hf (mk f x y) = WithLp.toLp 2 (x, y) := rfl

end WarpedProduct

end TopComb.WarpedProducts
