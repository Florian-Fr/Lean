module

public import TopComb.MetricConvergence.LipschitzDistance
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Embeddings of metric spaces with bounded distortion

A map `f` between metric spaces is a `D`-embedding, `D ≥ 1`, if for some `r > 0` all distances
satisfy `r ρ(x, y) ≤ σ(f x, f y) ≤ D r ρ(x, y)`. The distortion of `f` is the infimum of these
numbers `D` (J. Matoušek, *Lectures on Discrete Geometry*, Definition 15.1.1).

Families of metrics on one set `V` are written as functions `ρ : V → V → ℝ`; the definition of a
`D`-embedding is given for such functions, and the one for metric spaces is the case `ρ = dist`.

## Main definitions

* `IsPseudometric ρ`, `IsMetric ρ`: the axioms for a function `ρ : V → V → ℝ`;
  `IsPseudometric.toPseudoMetricSpace` and `IsMetric.toMetricSpace` are the corresponding spaces.
* `IsDEmbeddingOf D ρ f`: the map `f : V → Y` is a `D`-embedding of `V` with the distances `ρ`.
* `IsDEmbedding D f`: the map `f : X → Y` between two spaces is a `D`-embedding.
* `distortion f`, with values in `[0, ∞]`: the infimum of the numbers `D`.

## Main results

* `isDEmbeddingOf_iff_ratio`: a `D`-embedding changes the ratio of two distances at most by the
  factor `D`, and this characterizes `D`-embeddings.
* `distortion_le_iff`: the infimum in the distortion is attained if it is finite.
* `distortion_eq_mul`: the distortion of an injective map is the product of the least Lipschitz
  constants of `f` and `f⁻¹`.
* `IsDEmbeddingOf.exists_smul`, `IsDEmbeddingOf.exists_smul_contracting`: in a normed space the
  factor `r` can be prescribed.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.1.
-/

@[expose] public section

open TopComb.MetricConvergence
open scoped ENNReal NNReal

namespace TopComb.MetricEmbeddings

/-! ### Metrics as functions -/

/-- The axioms of a pseudometric for a function `ρ : V → V → ℝ`. -/
structure IsPseudometric {V : Type*} (ρ : V → V → ℝ) : Prop where
  self (u : V) : ρ u u = 0
  comm (u v : V) : ρ u v = ρ v u
  triangle (u v w : V) : ρ u w ≤ ρ u v + ρ v w

/-- The axioms of a metric for a function `ρ : V → V → ℝ`. -/
structure IsMetric {V : Type*} (ρ : V → V → ℝ) : Prop extends IsPseudometric ρ where
  eq_of_eq_zero {u v : V} : ρ u v = 0 → u = v

section Functions

variable {V W : Type*} {ρ : V → V → ℝ}

theorem IsPseudometric.nonneg (h : IsPseudometric ρ) (u v : V) : 0 ≤ ρ u v := by
  linarith [h.self u, h.comm u v, h.triangle u v u]

/-- The space `V` with the distances `ρ`. -/
abbrev IsPseudometric.toPseudoMetricSpace (h : IsPseudometric ρ) : PseudoMetricSpace V where
  dist := ρ
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- The metric space `V` with the distances `ρ`. -/
abbrev IsMetric.toMetricSpace (h : IsMetric ρ) : MetricSpace V where
  toPseudoMetricSpace := h.toIsPseudometric.toPseudoMetricSpace
  eq_of_dist_eq_zero := h.eq_of_eq_zero

theorem IsMetric.pos (h : IsMetric ρ) {u v : V} (huv : u ≠ v) : 0 < ρ u v :=
  (h.nonneg u v).lt_of_ne' (mt h.eq_of_eq_zero huv)

theorem IsMetric.eq_zero_iff (h : IsMetric ρ) {u v : V} : ρ u v = 0 ↔ u = v :=
  ⟨h.eq_of_eq_zero, fun e => e ▸ h.self u⟩

/-- The restriction of a pseudometric along a map. -/
theorem IsPseudometric.comap (h : IsPseudometric ρ) (g : W → V) :
    IsPseudometric fun u v => ρ (g u) (g v) :=
  ⟨fun _ => h.self _, fun _ _ => h.comm _ _, fun _ _ _ => h.triangle _ _ _⟩

/-- The restriction of a metric along an injective map. -/
theorem IsMetric.comap (h : IsMetric ρ) {g : W → V} (hg : g.Injective) :
    IsMetric fun u v => ρ (g u) (g v) :=
  ⟨h.toIsPseudometric.comap g, fun e => hg (h.eq_of_eq_zero e)⟩

theorem isPseudometric_dist (X : Type*) [PseudoMetricSpace X] :
    IsPseudometric (dist : X → X → ℝ) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

theorem isMetric_dist (X : Type*) [MetricSpace X] : IsMetric (dist : X → X → ℝ) :=
  ⟨isPseudometric_dist X, eq_of_dist_eq_zero⟩

/-- A metric from the axioms for distinct points: a symmetric function that is zero on the diagonal,
positive outside of it, and satisfies the triangle inequality for three distinct points. -/
theorem IsMetric.of_ne (h0 : ∀ u, ρ u u = 0) (hpos : ∀ u v, u ≠ v → 0 < ρ u v)
    (hcomm : ∀ u v, ρ u v = ρ v u)
    (htri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → ρ u w ≤ ρ u v + ρ v w) : IsMetric ρ := by
  have hnn : ∀ u v, 0 ≤ ρ u v := fun u v => by
    by_cases h : u = v
    · rw [h, h0]
    · exact (hpos u v h).le
  refine ⟨⟨h0, hcomm, fun u v w => ?_⟩, fun {u v} h => ?_⟩
  · by_cases huv : u = v
    · rw [huv, h0, zero_add]
    by_cases hvw : v = w
    · rw [hvw, h0, add_zero]
    by_cases huw : u = w
    · rw [huw, h0]
      exact add_nonneg (hnn _ _) (hnn _ _)
    exact htri u v w huv hvw huw
  · by_contra huv
    exact (hpos u v huv).ne' h

end Functions

/-! ### `D`-embeddings -/

section Definition

variable {V W X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The map `f : V → Y` is a **`D`-embedding** of the set `V` with the distances `ρ`: one has
`D ≥ 1`, and there is a number `r > 0` such that `r ρ(u, v) ≤ dist (f u) (f v) ≤ D r ρ(u, v)` for
all `u` and `v` (J. Matoušek, *Lectures on Discrete Geometry*, Definition 15.1.1). -/
def IsDEmbeddingOf (D : ℝ) (ρ : V → V → ℝ) (f : V → Y) : Prop :=
  1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧
    ∀ u v, r * ρ u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ D * r * ρ u v

/-- A map `f : X → Y` between metric spaces is a **`D`-embedding** if `D ≥ 1`, and if there is a
number `r > 0` such that `r dist x y ≤ dist (f x) (f y) ≤ D r dist x y` for all `x` and `y`
(J. Matoušek, *Lectures on Discrete Geometry*, Definition 15.1.1). -/
def IsDEmbedding (D : ℝ) (f : X → Y) : Prop := IsDEmbeddingOf D dist f

/-- The **distortion** of a map `f`: the infimum of the numbers `D` such that `f` is a
`D`-embedding, and `∞` if there is no such number (J. Matoušek, *Lectures on Discrete Geometry*,
Definition 15.1.1). -/
noncomputable def distortion (f : X → Y) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : IsDEmbedding D f), ENNReal.ofReal D

theorem isDEmbedding_iff {D : ℝ} {f : X → Y} : IsDEmbedding D f ↔ 1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧
    ∀ x y, r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y := Iff.rfl

/-- For a metric that is given as a function the two definitions agree. -/
theorem IsMetric.isDEmbedding_iff {ρ : V → V → ℝ} (h : IsMetric ρ) {D : ℝ} {f : V → Y} :
    @IsDEmbedding V Y h.toMetricSpace.toPseudoMetricSpace _ D f ↔ IsDEmbeddingOf D ρ f := Iff.rfl

variable {D D' : ℝ} {ρ : V → V → ℝ} {f : V → Y}

theorem IsDEmbeddingOf.one_le (h : IsDEmbeddingOf D ρ f) : 1 ≤ D := h.1

theorem IsDEmbeddingOf.pos (h : IsDEmbeddingOf D ρ f) : 0 < D := zero_lt_one.trans_le h.1

theorem IsDEmbeddingOf.mono (h : IsDEmbeddingOf D ρ f) (hD : D ≤ D') (hρ : ∀ u v, 0 ≤ ρ u v) :
    IsDEmbeddingOf D' ρ f := by
  obtain ⟨h1, r, hr, h⟩ := h
  exact ⟨h1.trans hD, r, hr, fun u v => ⟨(h u v).1, (h u v).2.trans (by gcongr; exact hρ u v)⟩⟩

/-- The restriction of a `D`-embedding to a subset, or along an arbitrary map. -/
theorem IsDEmbeddingOf.comp_right (h : IsDEmbeddingOf D ρ f) (g : W → V) :
    IsDEmbeddingOf D (fun u v => ρ (g u) (g v)) (f ∘ g) := by
  obtain ⟨h1, r, hr, h⟩ := h
  exact ⟨h1, r, hr, fun u v => h (g u) (g v)⟩

/-- The composition of a `D`-embedding with a `D'`-embedding is a `D' D`-embedding. -/
theorem IsDEmbedding.comp_of {g : Y → Z} (hg : IsDEmbedding D' g) (hf : IsDEmbeddingOf D ρ f) :
    IsDEmbeddingOf (D' * D) ρ (g ∘ f) := by
  obtain ⟨h1, r, hr, h⟩ := hf
  obtain ⟨h2, s, hs, h'⟩ := hg
  have h0 : 0 < D' := zero_lt_one.trans_le h2
  refine ⟨one_le_mul_of_one_le_of_one_le h2 h1, s * r, by positivity, fun u v => ⟨?_, ?_⟩⟩
  · calc s * r * ρ u v = s * (r * ρ u v) := by ring
      _ ≤ s * dist (f u) (f v) := by gcongr; exact (h u v).1
      _ ≤ _ := (h' _ _).1
  · calc dist (g (f u)) (g (f v)) ≤ D' * s * dist (f u) (f v) := (h' _ _).2
      _ ≤ D' * s * (D * r * ρ u v) := by gcongr; exact (h u v).2
      _ = _ := by ring

theorem IsDEmbedding.comp {f : X → Y} {g : Y → Z} (hg : IsDEmbedding D' g)
    (hf : IsDEmbedding D f) : IsDEmbedding (D' * D) (g ∘ f) := hg.comp_of hf

/-- An isometric embedding is a `1`-embedding. -/
theorem _root_.Isometry.isDEmbedding {f : X → Y} (hf : Isometry f) : IsDEmbedding 1 f :=
  ⟨le_rfl, 1, one_pos, fun x y => by simp [hf.dist_eq]⟩

theorem IsDEmbedding.mono {f : X → Y} (h : IsDEmbedding D f) (hD : D ≤ D') :
    IsDEmbedding D' f := IsDEmbeddingOf.mono h hD fun _ _ => dist_nonneg

/-- Two-sided bounds `a ρ ≤ σ ≤ b ρ` with `0 < a ≤ b` give a `b / a`-embedding. -/
theorem IsDEmbeddingOf.of_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ u v, a * ρ u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ b * ρ u v) :
    IsDEmbeddingOf (b / a) ρ f :=
  ⟨(one_le_div ha).2 hab, a, ha, fun u v => by
    rw [div_mul_cancel₀ _ ha.ne']
    exact h u v⟩

/-- A `D`-embedding of a metric is injective. -/
theorem IsDEmbeddingOf.injective (h : IsDEmbeddingOf D ρ f) (hρ : ∀ u v, u ≠ v → 0 < ρ u v) :
    f.Injective := by
  obtain ⟨-, r, hr, h⟩ := h
  intro u v huv
  by_contra hne
  have := (h u v).1
  rw [huv, dist_self] at this
  exact (mul_pos hr (hρ u v hne)).not_ge this

theorem IsDEmbedding.injective {X : Type*} [MetricSpace X] {f : X → Y} (h : IsDEmbedding D f) :
    f.Injective := IsDEmbeddingOf.injective h fun _ _ => dist_pos.2

/-- `D`-embeddings and the bi-Lipschitz condition: `f` is a `D`-embedding if and only if for some
`r > 0` it is `D r`-Lipschitz and does not contract distances by more than the factor `r`. -/
theorem isDEmbedding_iff_lipschitzWith {f : X → Y} : IsDEmbedding D f ↔ 1 ≤ D ∧
    ∃ r : ℝ≥0, 0 < r ∧ LipschitzWith (D.toNNReal * r) f ∧ AntilipschitzWith r⁻¹ f := by
  refine and_congr_right fun hD => ?_
  have hD0 : (0 : ℝ) ≤ D := by linarith
  constructor
  · rintro ⟨r, hr, h⟩
    lift r to ℝ≥0 using hr.le
    refine ⟨r, by exact_mod_cast hr, LipschitzWith.of_dist_le_mul fun x y => ?_,
      AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩
    · rw [NNReal.coe_mul, Real.coe_toNNReal _ hD0]
      exact (h x y).2
    · rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀' hr]
      exact (h x y).1
  refine fun ⟨r, hr, h1, h2⟩ => ⟨r, hr, fun x y => ⟨?_, ?_⟩⟩
  · have := h2.le_mul_dist x y
    rwa [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀' (by exact_mod_cast hr)] at this
  · simpa [hD0] using h1.dist_le_mul x y

end Definition

/-! ### Ratios of distances, and the infimum -/

section Ratio

variable {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {D : ℝ} {ρ : V → V → ℝ}

/-- A map is a `D`-embedding if and only if it preserves the pairs at distance zero and changes the
ratio of two distances at most by the factor `D`
(J. Matoušek, *Lectures on Discrete Geometry*, Exercise 15.1.2(b)). -/
theorem isDEmbeddingOf_iff_ratio (hρ : ∀ u v, 0 ≤ ρ u v) {f : V → Y} :
    IsDEmbeddingOf D ρ f ↔ 1 ≤ D ∧ (∀ u v, dist (f u) (f v) = 0 ↔ ρ u v = 0) ∧
      ∀ u v w z, dist (f u) (f v) * ρ w z ≤ D * (dist (f w) (f z) * ρ u v) := by
  refine and_congr_right fun hD => ?_
  have hD0 : 0 < D := by linarith
  refine ⟨fun ⟨r, hr, h⟩ => ⟨fun u v => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun u v w z => ?_⟩,
    fun ⟨h0, h⟩ => ?_⟩
  · have := (h u v).1
    rw [h0] at this
    exact le_antisymm (nonpos_of_mul_nonpos_right this hr) (hρ u v)
  · have := (h u v).2
    rw [h0, mul_zero] at this
    exact le_antisymm this dist_nonneg
  · calc dist (f u) (f v) * ρ w z ≤ D * r * ρ u v * ρ w z := by
          gcongr
          exacts [hρ w z, (h u v).2]
      _ = D * (r * ρ w z * ρ u v) := by ring
      _ ≤ _ := by
          gcongr
          exacts [hρ u v, (h w z).1]
  · by_cases hz : ∀ u v, ρ u v = 0
    · exact ⟨1, one_pos, fun u v => by simp [hz, (h0 u v).2 (hz u v)]⟩
    push Not at hz
    obtain ⟨a, b, hab⟩ := hz
    have hab0 : 0 < ρ a b := (hρ a b).lt_of_ne' hab
    have hfab : 0 < dist (f a) (f b) := dist_nonneg.lt_of_ne' (mt (h0 a b).1 hab)
    -- the ratios divided by `D` are bounded by the ratio of every pair
    have hle : ∀ w z, 0 < ρ w z → ∀ q : V × V,
        dist (f q.1) (f q.2) / (D * ρ q.1 q.2) ≤ dist (f w) (f z) / ρ w z := by
      intro w z hwz q
      rcases (hρ q.1 q.2).eq_or_lt with hq | hq
      · rw [← hq, mul_zero, div_zero]
        positivity
      · rw [div_le_div_iff₀ (by positivity) hwz]
        linarith [h q.1 q.2 w z]
    let r := ⨆ q : V × V, dist (f q.1) (f q.2) / (D * ρ q.1 q.2)
    have hbdd : BddAbove (Set.range fun q : V × V =>
        dist (f q.1) (f q.2) / (D * ρ q.1 q.2)) :=
      ⟨_, Set.forall_mem_range.2 (hle a b hab0)⟩
    have hr : 0 < r := lt_of_lt_of_le (by positivity) (le_ciSup hbdd (a, b))
    refine ⟨r, hr, fun u v => ?_⟩
    rcases (hρ u v).eq_or_lt with huv | huv
    · rw [← huv, (h0 u v).2 huv.symm]
      simp
    have : Nonempty (V × V) := ⟨(a, b)⟩
    refine ⟨(le_div_iff₀ huv).1 (ciSup_le (hle u v huv)), ?_⟩
    have := le_ciSup hbdd (u, v)
    rw [div_le_iff₀ (by positivity)] at this
    calc _ ≤ r * (D * ρ u v) := this
      _ = _ := by ring

theorem distortion_le_ofReal {f : X → Y} (h : IsDEmbedding D f) :
    distortion f ≤ ENNReal.ofReal D := iInf₂_le D h

/-- The distortion is at least one, also for spaces with at most one point. -/
theorem one_le_distortion (f : X → Y) : 1 ≤ distortion f :=
  le_iInf₂ fun _ h => ENNReal.one_le_ofReal.2 h.1

theorem distortion_lt_top_iff {f : X → Y} : distortion f < ⊤ ↔ ∃ D, IsDEmbedding D f := by
  refine ⟨fun h => ?_, fun ⟨D, h⟩ => (distortion_le_ofReal h).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨D, h⟩ := iInf_lt_iff.1 h
  exact ⟨D, (iInf_lt_iff.1 h).1⟩

/-- **The infimum in the distortion is attained**: for `D ≥ 1` the distortion of `f` is at most `D`
if and only if `f` is a `D`-embedding. -/
theorem distortion_le_iff {f : X → Y} (hD : 1 ≤ D) :
    distortion f ≤ ENNReal.ofReal D ↔ IsDEmbedding D f := by
  refine ⟨fun h => ?_, distortion_le_ofReal⟩
  have key : ∀ ε > 0, IsDEmbedding (D + ε) f := fun ε hε => by
    have h1 : distortion f < ENNReal.ofReal (D + ε) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨D', h2⟩ := iInf_lt_iff.1 h1
    obtain ⟨h3, h4⟩ := iInf_lt_iff.1 h2
    exact h3.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h4).le
  have key' := fun ε hε => (isDEmbeddingOf_iff_ratio fun _ _ => dist_nonneg).1 (key ε hε)
  refine (isDEmbeddingOf_iff_ratio fun _ _ => dist_nonneg).2
    ⟨hD, (key' 1 one_pos).2.1, fun u v w z => ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hp : 0 ≤ dist (f w) (f z) * dist u v := by positivity
  refine ((key' (δ / (dist (f w) (f z) * dist u v + 1)) (by positivity)).2.2 u v w z).trans ?_
  rw [add_mul]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- A map of finite distortion is a `D`-embedding for `D` equal to its distortion. -/
theorem isDEmbedding_toReal_distortion {f : X → Y} (h : distortion f ≠ ⊤) :
    IsDEmbedding (distortion f).toReal f := by
  rw [← distortion_le_iff, ENNReal.ofReal_toReal h]
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono h (one_le_distortion f)

/-- Lower bounds for the distortion. -/
theorem le_distortion_iff {f : X → Y} {c : ℝ} :
    ENNReal.ofReal c ≤ distortion f ↔ ∀ D, IsDEmbedding D f → c ≤ D := by
  refine ⟨fun h D hD => ?_, fun h => le_iInf₂ fun D hD => ENNReal.ofReal_le_ofReal (h D hD)⟩
  exact (ENNReal.ofReal_le_ofReal_iff hD.pos.le).1 (h.trans (distortion_le_ofReal hD))

end Ratio

/-! ### Lipschitz constants -/

section Lipschitz

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **The distortion as a product of Lipschitz constants.** For an injective map on a space with
at least two points the distortion is the product of the least Lipschitz constants of `f` and of
the inverse map on the image (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.1). -/
theorem distortion_eq_mul [Nontrivial X] {f : X → Y} (hf : f.Injective) :
    distortion f = dilatation f * dilatation (Equiv.ofInjective f hf).symm := by
  set g := (Equiv.ofInjective f hf).symm with hg
  have hgf : ∀ x, g ⟨f x, x, rfl⟩ = x := fun x => Equiv.ofInjective_symm_apply hf x
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hK0 : dilatation f ≠ 0 := by
    refine (pos_iff_ne_zero.1 (lt_of_lt_of_le ?_ (le_iSup₂ (f := fun x x' =>
      edist (f x) (f x') / edist x x') a b)))
    exact ENNReal.div_pos (edist_pos.2 (hf.ne hab)).ne' (edist_ne_top _ _)
  have hL0 : dilatation g ≠ 0 := by
    refine (pos_iff_ne_zero.1 (lt_of_lt_of_le ?_ (le_iSup₂ (f := fun x x' =>
      edist (g x) (g x') / edist x x') ⟨f a, a, rfl⟩ ⟨f b, b, rfl⟩)))
    exact ENNReal.div_pos (by simpa [hgf] using hab) (edist_ne_top _ _)
  refine le_antisymm ?_ (le_iInf₂ fun D hD => ?_)
  · by_cases hK : dilatation f = ⊤
    · rw [hK, ENNReal.top_mul hL0]
      exact le_top
    by_cases hL : dilatation g = ⊤
    · rw [hL, ENNReal.mul_top hK0]
      exact le_top
    obtain ⟨K, hK'⟩ : ∃ K : ℝ≥0, (K : ℝ≥0∞) = dilatation f := ⟨_, ENNReal.coe_toNNReal hK⟩
    obtain ⟨L, hL'⟩ : ∃ L : ℝ≥0, (L : ℝ≥0∞) = dilatation g := ⟨_, ENNReal.coe_toNNReal hL⟩
    have h1 := (dilatation_le_iff.1 hK'.ge).dist_le_mul
    have h2 : ∀ x y, dist x y ≤ L * dist (f x) (f y) := fun x y => by
      have := (dilatation_le_iff.1 hL'.ge).dist_le_mul ⟨f x, x, rfl⟩ ⟨f y, y, rfl⟩
      rwa [hgf, hgf] at this
    have hLpos : (0 : ℝ) < L := by
      refine lt_of_le_of_ne L.2 fun h => hL0 ?_
      rw [← hL', ENNReal.coe_eq_zero]
      exact NNReal.eq h.symm
    have hKL : (1 : ℝ) ≤ K * L := by
      have h3 := (h2 a b).trans (mul_le_mul_of_nonneg_left (h1 a b) hLpos.le)
      have : 0 < dist a b := dist_pos.2 hab
      nlinarith
    rw [← hK', ← hL', ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul]
    refine distortion_le_ofReal ⟨hKL, (L : ℝ)⁻¹, by positivity, fun x y => ⟨?_, ?_⟩⟩
    · rw [inv_mul_eq_div, div_le_iff₀' hLpos]
      exact h2 x y
    · rw [mul_assoc (K : ℝ), mul_inv_cancel₀ hLpos.ne', mul_one]
      exact h1 x y
  · obtain ⟨hD1, r, hr, h1, h2⟩ := isDEmbedding_iff_lipschitzWith.1 hD
    have h3 : dilatation g ≤ (r⁻¹ : ℝ≥0) := by
      refine dilatation_le_iff.2 fun x y => ?_
      obtain ⟨_, x, rfl⟩ := x
      obtain ⟨_, y, rfl⟩ := y
      rw [hgf, hgf]
      exact h2 x y
    calc dilatation f * dilatation g ≤ (D.toNNReal * r : ℝ≥0) * (r⁻¹ : ℝ≥0) :=
          mul_le_mul' (dilatation_le_iff.2 h1) h3
      _ = ENNReal.ofReal D := by
          rw [← ENNReal.coe_mul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
          rfl

end Lipschitz

/-! ### Rescaling in normed spaces -/

section Normed

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ} {ρ : V → V → ℝ}
  {f : V → E}

/-- For a `D`-embedding into a normed space the factor `r` can be prescribed, after multiplication
of the map with a positive number. -/
theorem IsDEmbeddingOf.exists_smul (h : IsDEmbeddingOf D ρ f) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v, r * ρ u v ≤ dist (c • f u) (c • f v) ∧
      dist (c • f u) (c • f v) ≤ D * r * ρ u v := by
  obtain ⟨-, s, hs, h⟩ := h
  refine ⟨r / s, by positivity, fun u v => ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
  constructor
  · calc r * ρ u v = r / s * (s * ρ u v) := by field_simp
      _ ≤ _ := by gcongr; exact (h u v).1
  · calc r / s * dist (f u) (f v) ≤ r / s * (D * s * ρ u v) := by gcongr; exact (h u v).2
      _ = _ := by field_simp

/-- A `D`-embedding into a normed space can be rescaled such that it does not expand distances and
contracts them at most by the factor `D`. -/
theorem IsDEmbeddingOf.exists_smul_contracting (h : IsDEmbeddingOf D ρ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v, ρ u v / D ≤ dist (c • f u) (c • f v) ∧
      dist (c • f u) (c • f v) ≤ ρ u v := by
  have hD := h.pos
  obtain ⟨c, hc, h⟩ := h.exists_smul (inv_pos.2 hD)
  refine ⟨c, hc, fun u v => ?_⟩
  have := h u v
  rwa [mul_inv_cancel₀ hD.ne', one_mul, inv_mul_eq_div] at this

/-- The converse: a map that does not expand distances and contracts them at most by the factor
`D ≥ 1` is a `D`-embedding. -/
theorem IsDEmbeddingOf.of_contracting {Y : Type*} [PseudoMetricSpace Y] {f : V → Y} (hD : 1 ≤ D)
    (h : ∀ u v, ρ u v / D ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ ρ u v) :
    IsDEmbeddingOf D ρ f := by
  have hD0 : 0 < D := by linarith
  refine ⟨hD, D⁻¹, by positivity, fun u v => ?_⟩
  rw [mul_inv_cancel₀ hD0.ne', one_mul, inv_mul_eq_div]
  exact h u v

end Normed

end TopComb.MetricEmbeddings
