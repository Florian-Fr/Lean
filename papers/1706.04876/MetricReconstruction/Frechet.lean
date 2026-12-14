module

public import MetricReconstruction.Basic
public import TopComb.MetricThickening.FiniteMeasure
public import TopComb.MetricThickening.Continuity
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Karcher means on compact metric spaces: Remark 4.3 of arXiv:1706.04876

The Karcher mean of a probability measure `μ` on a metric space `X` is a minimizer of
`y ↦ ∫ d(y, x)² dμ(x)`, that is, a Fréchet barycenter of exponent `2`
(`TauCeti.IsFrechetBarycenter 2`). For a finitely supported law `μ = Σ λᵢ δ_{xᵢ}` the function is
`F_μ(y) = Σ λᵢ d(y, xᵢ)²` (`karcherFun`), and its minimizers are the Karcher means
(`isFrechetBarycenter_two_iff`).

Remark 4.3: let `X` be compact and suppose that every law of a metric thickening `K^m` has a unique
Karcher mean. Then the mean map `g : K^m → X` is continuous (`remark_4_3_continuous`). The proof
follows the printed compactness argument in the form of a closed graph: `(μ, y) ↦ F_μ(y)` is
jointly continuous, so the set of pairs `(μ, y)` with `y` a mean of `μ` is closed; since `X` is
compact, the projection to `K^m` is a closed map, and the preimage under `g` of a closed set is
the projection of the part of the graph above it.

For `VR^m(X; r)`, if moreover the mean of each law lies within distance `r` (`< r` for the
convention `<`) of every support point, then `{x₀, …, x_k, g(μ)}` is a simplex, the linear
homotopy `(1 − t)μ + t δ_{g(μ)}` stays in the thickening, and `g` is a homotopy equivalence with
homotopy inverse the Dirac embedding (`remark_4_3_le`, `remark_4_3_lt`), as in the proof of
Theorem 4.2.
-/

noncomputable section

open TopComb MeasureTheory
open scoped ENNReal
open scoped ContinuousMap

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

/-- The Karcher function `F_μ(y) = Σ λᵢ d(y, xᵢ)²` of a finite law `μ = Σ λᵢ δ_{xᵢ}`. -/
def karcherFun (μ : FiniteProbability X) (y : X) : ℝ :=
  μ.linearExt fun x => dist y x ^ 2

theorem karcherFun_nonneg (μ : FiniteProbability X) (y : X) : 0 ≤ karcherFun μ y := by
  rw [karcherFun, ← FiniteProbability.linearExt_const 0 μ]
  exact FiniteProbability.linearExt_mono _ fun x _ => sq_nonneg _

section Measure

variable [MeasurableSpace X] [BorelSpace X]

theorem frechetPower_two_toMeasure (μ : FiniteProbability X) (y : X) :
    TauCeti.frechetPower 2 μ.toMeasure y = ENNReal.ofReal (karcherFun μ y) := by
  rw [TauCeti.frechetPower_def, FiniteProbability.lintegral_toMeasure, karcherFun,
    FiniteProbability.linearExt, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (μ.nonneg x), edist_dist, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  norm_cast

/-- For a finite law, the Karcher means (Fréchet barycenters of exponent `2`) are the minimizers
of `karcherFun`. -/
theorem isFrechetBarycenter_two_iff (μ : FiniteProbability X) (y : X) :
    TauCeti.IsFrechetBarycenter 2 μ.toMeasure y ↔ ∀ z, karcherFun μ y ≤ karcherFun μ z := by
  have hm : ∀ z : X, AEMeasurable (fun x => edist z x) μ.toMeasure := fun z =>
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) (by norm_num) hm]
  have hfin : TauCeti.frechetRadius 2 μ.toMeasure y ≠ ⊤ := by
    intro h
    have h2 := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) (by norm_num)
      (hm y)
    rw [h, frechetPower_two_toMeasure, ENNReal.toReal_ofNat] at h2
    simp at h2
  simp only [frechetPower_two_toMeasure, ne_eq, hfin, not_false_eq_true, true_and]
  exact forall_congr' fun z => ENNReal.ofReal_le_ofReal_iff (karcherFun_nonneg μ z)

/-- The Karcher mean of a Dirac mass is its point. -/
theorem isFrechetBarycenter_two_dirac (x : X) :
    TauCeti.IsFrechetBarycenter 2 (FiniteProbability.dirac x).toMeasure x := by
  rw [isFrechetBarycenter_two_iff]
  intro z
  simp [karcherFun]

end Measure

section Continuity

variable [CompactSpace X]

theorem exists_dist_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, dist x y ≤ D := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  exact ⟨max C 0, le_max_right _ _, fun x y => (hC trivial trivial).trans (le_max_left _ _)⟩

/-- On a compact space, `(μ, y) ↦ F_μ(y)` is jointly continuous. -/
theorem continuous_karcherFun :
    Continuous fun p : FiniteProbability X × X => karcherFun p.1 p.2 := by
  obtain ⟨D, hD0, hD⟩ := exists_dist_le (X := X)
  have hsq (y y' x : X) : dist y x ^ 2 - dist y' x ^ 2 ≤ 2 * D * dist y y' := by
    have h1 := abs_dist_sub_le y y' x
    have h2 := hD y x
    have h3 := hD y' x
    have h4 : dist y x - dist y' x ≤ dist y y' := (abs_le.mp h1).2
    have h5 : 0 ≤ dist y y' := dist_nonneg
    nlinarith [dist_nonneg (x := y) (y := x), dist_nonneg (x := y') (y := x)]
  have hle (μ : FiniteProbability X) (y y' : X) :
      karcherFun μ y - karcherFun μ y' ≤ 2 * D * dist y y' := by
    rw [karcherFun, karcherFun, ← FiniteProbability.linearExt_sub,
      ← FiniteProbability.linearExt_const (2 * D * dist y y') μ]
    exact FiniteProbability.linearExt_mono _ fun x _ => hsq y y' x
  refine continuous_prod_of_continuous_lipschitzWith'
    (fun p : FiniteProbability X × X => karcherFun p.1 p.2) ⟨2 * D, by positivity⟩
    (fun μ => LipschitzWith.of_dist_le_mul fun y y' => ?_) (fun y => ?_)
  · change dist (karcherFun μ y) (karcherFun μ y') ≤ 2 * D * dist y y'
    rw [Real.dist_eq, abs_le]
    have h1 := hle μ y' y
    have h2 := hle μ y y'
    rw [dist_comm] at h1
    constructor <;> linarith
  · refine FiniteProbability.continuous_linearExt
      ((continuous_const.dist continuous_id).pow 2) ⟨D ^ 2, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg (hD y x) 2

end Continuity

section Mean

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable {S : Type*} [SetLike S (Finset X)] (K : S)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The pairs `(μ, y)` with `y` a Karcher mean of `μ` form a closed subset of `K^m × X`. -/
theorem isClosed_karcherGraph :
    IsClosed {p : ComplexThickening K × X | ∀ z, karcherFun p.1.1 p.2 ≤ karcherFun p.1.1 z} := by
  have h1 : Continuous fun p : ComplexThickening K × X => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_le (continuous_karcherFun.comp (h1.prodMk continuous_snd))
    (continuous_karcherFun.comp (h1.prodMk continuous_const))

/-- A map sending every law of `K^m` to its unique Karcher mean is continuous, when `X` is
compact. -/
theorem continuous_of_isFrechetBarycenter_iff {g : ComplexThickening K → X}
    (hg : ∀ μ y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y ↔ y = g μ) : Continuous g := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : g ⁻¹' C = Prod.fst ''
      ({p : ComplexThickening K × X | ∀ z, karcherFun p.1.1 p.2 ≤ karcherFun p.1.1 z} ∩
        Set.univ ×ˢ C) := by
    ext μ
    constructor
    · intro hμ
      exact ⟨(μ, g μ), ⟨(isFrechetBarycenter_two_iff _ _).mp ((hg μ _).mpr rfl),
        Set.mem_univ _, hμ⟩, rfl⟩
    · rintro ⟨⟨ν, y⟩, ⟨hy, -, hyC⟩, rfl⟩
      have hyg := (hg ν y).mp ((isFrechetBarycenter_two_iff _ _).mpr hy)
      change g ν ∈ C
      rw [← hyg]
      exact hyC
  rw [hpre]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_karcherGraph K).inter (isClosed_univ.prod hC))

/-- **Remark 4.3** of arXiv:1706.04876, continuity: on a compact metric space `X`, if every law
of a metric thickening `K^m` has a unique Karcher mean, then the map `g : K^m → X` sending a law to
its Karcher mean is continuous. -/
theorem remark_4_3_continuous
    (hK : ∀ μ : ComplexThickening K, ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y) :
    ∃ g : C(ComplexThickening K, X), ∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (g μ) := by
  choose g hg hu using hK
  exact ⟨⟨g, continuous_of_isFrechetBarycenter_iff K fun μ y =>
    ⟨fun h => hu μ y h, fun h => h ▸ hg μ⟩⟩, hg⟩

end Mean

section VietorisRips

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- **Remark 4.3** of arXiv:1706.04876 for `VR^m_≤(X; r)`: on a compact metric space `X`, if every
law of `VR^m_≤(X; r)` has a unique Karcher mean, and the mean lies within distance `r` of every
support point, then the Karcher mean map `g : VR^m_≤(X; r) → X` is a homotopy equivalence, with
homotopy inverse the Dirac embedding. -/
theorem remark_4_3_le {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ μ : ComplexThickening (vietorisRipsLe X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (vietorisRipsLe X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y → ∀ x ∈ μ.1.weights.support, dist x y ≤ r) :
    ∃ e : ComplexThickening (vietorisRipsLe X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  classical
  obtain ⟨g, hg⟩ := remark_4_3_continuous _ hK
  have hgi (x : X) : g (ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x) = x :=
    ((hK _).unique (hg _) (isFrechetBarycenter_two_dirac x))
  refine ⟨retractionHomotopyEquiv _ (singleton_mem_vietorisRipsLe hr) g hgi fun μ => ?_, hg,
    fun _ => rfl⟩
  exact ⟨μ.1.support_nonempty.mono Finset.subset_union_left,
    forall_mem_union_singleton (R := fun a b => dist a b ≤ r) (fun a b h => by rwa [dist_comm])
      (by rw [dist_self]; exact hr) μ.2.2 (hmean μ _ (hg μ))⟩

/-- **Remark 4.3** of arXiv:1706.04876 for `VR^m_<(X; r)`: on a compact metric space `X`, if every
law of `VR^m_<(X; r)` has a unique Karcher mean, and the mean lies at distance less than `r` from
every support point, then the Karcher mean map `g : VR^m_<(X; r) → X` is a homotopy equivalence,
with homotopy inverse the Dirac embedding. -/
theorem remark_4_3_lt {r : ℝ} (hr : 0 < r)
    (hK : ∀ μ : ComplexThickening (vietorisRipsLt X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (vietorisRipsLt X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y → ∀ x ∈ μ.1.weights.support, dist x y < r) :
    ∃ e : ComplexThickening (vietorisRipsLt X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  classical
  obtain ⟨g, hg⟩ := remark_4_3_continuous _ hK
  have hgi (x : X) : g (ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x) = x :=
    ((hK _).unique (hg _) (isFrechetBarycenter_two_dirac x))
  refine ⟨retractionHomotopyEquiv _ (singleton_mem_vietorisRipsLt hr) g hgi fun μ => ?_, hg,
    fun _ => rfl⟩
  exact ⟨μ.1.support_nonempty.mono Finset.subset_union_left,
    forall_mem_union_singleton (R := fun a b => dist a b < r) (fun a b h => by rwa [dist_comm])
      (by rw [dist_self]; exact hr) μ.2.2 (hmean μ _ (hg μ))⟩

end VietorisRips

end MetricReconstruction
