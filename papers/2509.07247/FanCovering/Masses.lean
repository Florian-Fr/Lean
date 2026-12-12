module

public import FanCovering.Product
public import FanCovering.Examples
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Mass partitions: Corollary 5.1, Example 5.2 and Theorem 6.3

Masses on `ℝᵈ` (compactly supported Borel probability measures vanishing on affine
hyperplanes), half-spaces `H⁺ = {⟨x, z⟩ ≥ b}`, `H⁻ = {⟨x, z⟩ ≤ b}` (`z = 0` allowed), and the
chessboard defect `ρ_μ(H₁, H₂)`. Their continuity in the parameters follows from dominated
convergence (`continuous_measureReal_setOf_forall_nonneg`). Corollary 5.1 of arXiv:2509.07247
follows from Theorem 1.2, the ham sandwich theorem (Example 5.2) from Corollary 5.1 applied to `d`
points of `ℝ^{d−1}` without a Radon partition, the statement of Example 5.2 on `d + 1` masses from
Remark 3.10, and Theorem 6.3 from Theorem 6.2. Since masses have compact support, a degenerate
partition `(ℝᵈ, ∅)` or `(∅, ℝᵈ)` agrees up to null sets with the partition of a hyperplane far
away (`exists_far_hyperplane`), so the statements use genuine hyperplanes.
-/

noncomputable section

open Set Filter Topology MeasureTheory TopComb TopComb.Examples

namespace FanCovering

/-! ### Continuity of measures of sets defined by sign conditions -/

/-- If finitely many jointly continuous functions `g k p x` have null zero sets for every
parameter `p`, then `p ↦ μ {x | ∀ k, g k p x ≥ 0}` is continuous, for a finite measure `μ`. -/
theorem continuous_measureReal_setOf_forall_nonneg {P α ι : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [Fintype ι] (μ : Measure α) [IsFiniteMeasure μ] (g : ι → P → α → ℝ)
    (hg : ∀ k, Continuous (Function.uncurry (g k))) (hnull : ∀ p k, μ {x | g k p x = 0} = 0) :
    Continuous fun p => μ.real {x | ∀ k, 0 ≤ g k p x} := by
  have hcont : ∀ k p, Continuous (g k p) := fun k p => (hg k).comp (Continuous.prodMk_right p)
  have hmeas : ∀ p, MeasurableSet {x | ∀ k, 0 ≤ g k p x} := fun p => by
    rw [ofPred_forall]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (hcont k p)).measurableSet
  have heq : (fun p => μ.real {x | ∀ k, 0 ≤ g k p x}) =
      fun p => ∫ x, {x | ∀ k, 0 ≤ g k p x}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
    funext fun p => (integral_indicator_one (hmeas p)).symm
  rw [heq, continuous_iff_continuousAt]
  intro p₀
  refine continuousAt_of_dominated (bound := fun _ => 1)
    (Eventually.of_forall fun p => (aestronglyMeasurable_const.indicator (hmeas p)))
    (Eventually.of_forall fun p => ae_of_all _ fun x => ?_) (integrable_const 1) ?_
  · by_cases hx : x ∈ {x | ∀ k, 0 ≤ g k p x} <;> simp [hx]
  · have hae : ∀ᵐ x ∂μ, ∀ k, g k p₀ x ≠ 0 := by
      rw [ae_all_iff]
      intro k
      rw [ae_iff]
      simpa using hnull p₀ k
    filter_upwards [hae] with x hx
    have hev : ∀ᶠ p in 𝓝 p₀, ∀ k, (0 ≤ g k p x ↔ 0 ≤ g k p₀ x) := by
      rw [eventually_all]
      intro k
      have hc : ContinuousAt (fun p => g k p x) p₀ :=
        ((hg k).comp (Continuous.prodMk_left x)).continuousAt
      rcases (hx k).lt_or_gt with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with p hp
        exact ⟨fun h' => absurd h' (not_le.2 hp), fun h' => absurd h' (not_le.2 h)⟩
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with p hp
        exact ⟨fun _ => h.le, fun _ => hp.le⟩
    refine (tendsto_const_nhds (x := {x | ∀ k, 0 ≤ g k p₀ x}.indicator (fun _ => (1 : ℝ)) x)).congr'
      ?_
    filter_upwards [hev] with p hp
    have hiff : x ∈ {x | ∀ k, 0 ≤ g k p₀ x} ↔ x ∈ {x | ∀ k, 0 ≤ g k p x} := by
      simp only [mem_ofPred_eq]
      exact forall_congr' fun k => (hp k).symm
    by_cases h : x ∈ {x | ∀ k, 0 ≤ g k p₀ x}
    · rw [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]

/-! ### Masses and half-spaces -/

/-- A *mass* on `ℝᵈ`: a compactly supported Borel probability measure that vanishes on every
affine hyperplane `{x | ⟨x, z⟩ = b}`, `z ≠ 0`. -/
structure IsMass {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  prob : IsProbabilityMeasure μ
  compact : ∃ K, IsCompact K ∧ μ Kᶜ = 0
  null : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ∀ b : ℝ, μ {x | inner ℝ x z = b} = 0

/-- The half-space `H⁺ = {x | ⟨x, z⟩ ≥ b}`. -/
def upperHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | b ≤ inner ℝ x z}

/-- The half-space `H⁻ = {x | ⟨x, z⟩ ≤ b}`. -/
def lowerHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | inner ℝ x z ≤ b}

theorem upperHalf_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    upperHalf (-z) (-b) = lowerHalf z b := by
  ext x; simp [upperHalf, lowerHalf, inner_neg_right]

theorem lowerHalf_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    lowerHalf (-z) (-b) = upperHalf z b := by
  ext x; simp [upperHalf, lowerHalf, inner_neg_right]

/-- The normal `z ∈ ℝᵈ` of the parameter `(z, b) ∈ Sᵈ ⊆ ℝᵈ × ℝ`. -/
def zvec {d : ℕ} (zb : Sphere d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j => coord (Fin.castSucc j) zb

/-- The offset `b` of the parameter `(z, b) ∈ Sᵈ`. -/
def bval {d : ℕ} (zb : Sphere d) : ℝ := coord (Fin.last d) zb

theorem continuous_zvec {d : ℕ} : Continuous (zvec (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun j => (coord (Fin.castSucc j)).continuous)

theorem continuous_bval {d : ℕ} : Continuous (bval (d := d)) := (coord (Fin.last d)).continuous

theorem zvec_neg {d : ℕ} (zb : Sphere d) : zvec (-zb) = -zvec zb := by
  simp only [zvec, coord_neg, ← map_neg]
  rfl

theorem bval_neg {d : ℕ} (zb : Sphere d) : bval (-zb) = -bval zb := coord_neg _ _

theorem bval_ne_zero_of_zvec_eq_zero {d : ℕ} {zb : Sphere d} (h : zvec zb = 0) : bval zb ≠ 0 := by
  have hs := sum_coord_sq zb
  rw [Fin.sum_univ_castSucc] at hs
  have h0 : ∀ j, coord (Fin.castSucc j) zb = 0 := fun j => by
    have := congrArg (fun v => (EuclideanSpace.equiv (Fin d) ℝ) v j) h
    simpa [zvec] using this
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add] at hs
  intro hb
  rw [bval] at hb
  rw [hb] at hs
  norm_num at hs

/-- The inclusion `S^{d−1} → ℝᵈ` (for `d ≥ 1`). -/
def wvec {d : ℕ} (w : Sphere (d - 1)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j =>
    if h : j.val < d - 1 + 1 then coord ⟨j.val, h⟩ w else 0

theorem continuous_wvec {d : ℕ} : Continuous (wvec (d := d)) := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  split_ifs
  · exact (coord _).continuous
  · exact continuous_const

theorem wvec_neg {d : ℕ} (w : Sphere (d - 1)) : wvec (-w) = -wvec w := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp only [wvec, map_neg, ContinuousLinearEquiv.apply_symm_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem wvec_ne_zero {d : ℕ} (hd : 1 ≤ d) (w : Sphere (d - 1)) : wvec w ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := exists_coord_ne_zero w
  have := congrArg (fun v => (EuclideanSpace.equiv (Fin d) ℝ) v ⟨i.val, by omega⟩) h
  simp only [wvec, ContinuousLinearEquiv.apply_symm_apply] at this
  rw [dite_eq_left (by omega)] at this
  exact hi (by simpa using this)

theorem null_inner_sub {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ)
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) (hzb : z ≠ 0 ∨ b ≠ 0) :
    μ {x | inner ℝ x z - b = 0} = 0 := by
  by_cases hz : z = 0
  · have hb := hzb.resolve_left (not_not.2 hz)
    have : {x : EuclideanSpace ℝ (Fin d) | inner ℝ x z - b = 0} = ∅ := by
      ext x; simp [hz, hb]
    rw [this, measure_empty]
  · simpa [sub_eq_zero] using hμ.null z hz b

/-- `(z, b) ↦ μ(H⁺(z, b))` is continuous on `Sᵈ`. -/
theorem continuous_measure_upperHalf {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMass μ) : Continuous fun zb : Sphere d => μ.real (upperHalf (zvec zb) (bval zb)) := by
  have := hμ.prob
  have := continuous_measureReal_setOf_forall_nonneg μ
    (fun (_ : Unit) (zb : Sphere d) x => inner ℝ x (zvec zb) - bval zb)
    (fun _ => (continuous_snd.inner (continuous_zvec.comp continuous_fst)).sub
      (continuous_bval.comp continuous_fst))
    (fun zb _ => null_inner_sub hμ _ _ (by
      by_cases h : zvec zb = 0
      · exact Or.inr (bval_ne_zero_of_zvec_eq_zero h)
      · exact Or.inl h))
  simpa [upperHalf, sub_nonneg] using this

/-! ### Corollary 5.1 -/

/-- The difference `μ(H⁺) − μ(H⁻)`. -/
def halfDiff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ℝ :=
  μ.real (upperHalf z b) - μ.real (lowerHalf z b)

theorem halfDiff_neg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z b) :
    halfDiff μ (-z) (-b) = -halfDiff μ z b := by
  simp [halfDiff, upperHalf_neg, lowerHalf_neg]

theorem continuous_halfDiff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ) :
    Continuous fun zb : Sphere d => halfDiff μ (zvec zb) (bval zb) := by
  refine (continuous_measure_upperHalf hμ).sub ?_
  have h := (continuous_measure_upperHalf hμ).comp (continuous_neg (G := Sphere d))
  refine h.congr fun zb => ?_
  simp [zvec_neg, bval_neg, upperHalf_neg]

theorem abs_halfDiff_le_one {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ)
    (z b) : |halfDiff μ z b| ≤ 1 := by
  have := hμ.prob
  have h₁ : μ.real (upperHalf z b) ≤ 1 := measureReal_le_one
  have h₂ : μ.real (lowerHalf z b) ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ μ.real (upperHalf z b) := measureReal_nonneg
  have h₄ : 0 ≤ μ.real (lowerHalf z b) := measureReal_nonneg
  rw [halfDiff, abs_le]
  constructor <;> linarith

/-- For the degenerate half-spaces `z = 0`, `b > 0` (`H⁺ = ∅`, `H⁻ = ℝᵈ`). -/
theorem halfDiff_zero_of_pos {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ)
    {b : ℝ} (hb : 0 < b) : halfDiff μ 0 b = -1 := by
  have := hμ.prob
  have h₁ : upperHalf (0 : EuclideanSpace ℝ (Fin d)) b = ∅ := by
    ext x; simp [upperHalf, not_le.2 hb]
  have h₂ : lowerHalf (0 : EuclideanSpace ℝ (Fin d)) b = univ := by
    ext x; simp [lowerHalf, hb.le]
  simp [halfDiff, h₁, h₂]

/-- For the degenerate half-spaces `z = 0`, `b < 0` (`H⁺ = ℝᵈ`, `H⁻ = ∅`). -/
theorem halfDiff_zero_of_neg {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ)
    {b : ℝ} (hb : b < 0) : halfDiff μ 0 b = 1 := by
  have := halfDiff_zero_of_pos hμ (neg_pos.2 hb)
  rw [← neg_zero, halfDiff_neg] at this
  linarith

/-! ### Degenerate partitions and hyperplanes far from the supports -/

/-- If the half-spaces of `(z, b)` and `(z', b')` agree up to `μ`-null sets, the masses of the
half-spaces agree. -/
theorem halfDiff_congr {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {z z' b b'}
    (hU : upperHalf z b =ᵐ[μ] upperHalf z' b') (hL : lowerHalf z b =ᵐ[μ] lowerHalf z' b') :
    halfDiff μ z b = halfDiff μ z' b' := by
  rw [halfDiff, halfDiff, measureReal_congr hU, measureReal_congr hL]

/-- Masses have compact support, so the degenerate partition `(ℝᵈ, ∅)` or `(∅, ℝᵈ)` of `(0, b)`,
`b ≠ 0`, agrees up to null sets of every `μᵢ` with the partition of a hyperplane far away. -/
theorem exists_far_hyperplane {d : ℕ} (hd : 0 < d) {ι : Type*} [Finite ι]
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ i, IsMass (μ i)) {b : ℝ} (hb : b ≠ 0) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b' : ℝ, ∀ i,
      upperHalf z b' =ᵐ[μ i] upperHalf 0 b ∧ lowerHalf z b' =ᵐ[μ i] lowerHalf 0 b := by
  choose K hK hKμ using fun i => (hμ i).compact
  obtain ⟨r, hr⟩ := (isCompact_iUnion hK).isBounded.subset_closedBall 0
  set u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : u ≠ 0 := by simp [u]
  have hin : ∀ i, ∀ x ∈ K i, inner ℝ x u < r + 1 := fun i x hx => by
    have h₁ := real_inner_le_norm x u
    have h₂ : ‖x‖ ≤ r := by simpa using hr (Set.mem_iUnion.2 ⟨i, hx⟩)
    have h₃ : ‖u‖ = 1 := by simp [u]
    rw [h₃, mul_one] at h₁
    linarith
  -- the half-spaces of `(u, r + 1)` are `∅` and `ℝᵈ` up to null sets
  have hU : ∀ i, upperHalf u (r + 1) =ᵐ[μ i] (∅ : Set _) := fun i =>
    ae_eq_empty.2 (measure_mono_null (show upperHalf u (r + 1) ⊆ (K i)ᶜ from
      fun x hx hxK => (not_le.2 (hin i x hxK)) hx) (hKμ i))
  have hL : ∀ i, lowerHalf u (r + 1) =ᵐ[μ i] Set.univ := fun i =>
    ae_eq_univ.2 (measure_mono_null (show (lowerHalf u (r + 1))ᶜ ⊆ (K i)ᶜ from
      fun x hx hxK => hx (hin i x hxK).le) (hKμ i))
  rcases hb.lt_or_gt with hb | hb
  · have h₁ : upperHalf (0 : EuclideanSpace ℝ (Fin d)) b = Set.univ := by
      ext x; simp [upperHalf, hb.le]
    have h₂ : lowerHalf (0 : EuclideanSpace ℝ (Fin d)) b = ∅ := by
      ext x; simp [lowerHalf, hb]
    refine ⟨-u, neg_ne_zero.2 hu, -(r + 1), fun i => ?_⟩
    rw [upperHalf_neg, lowerHalf_neg, h₁, h₂]
    exact ⟨hL i, hU i⟩
  · have h₁ : upperHalf (0 : EuclideanSpace ℝ (Fin d)) b = ∅ := by
      ext x; simp [upperHalf, hb]
    have h₂ : lowerHalf (0 : EuclideanSpace ℝ (Fin d)) b = Set.univ := by
      ext x; simp [lowerHalf, hb.le]
    refine ⟨u, hu, r + 1, fun i => ?_⟩
    rw [h₁, h₂]
    exact ⟨hU i, hL i⟩

/-- Every parameter `(z, b) ∈ Sᵈ` has the same half-spaces, up to null sets of the masses `μᵢ`,
as a genuine hyperplane `H(z', b')`, `z' ≠ 0`. -/
theorem exists_hyperplane_ae_eq {d : ℕ} (hd : 0 < d) {ι : Type*} [Finite ι]
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ i, IsMass (μ i)) (zb : Sphere d) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ, ∀ i,
      upperHalf z b =ᵐ[μ i] upperHalf (zvec zb) (bval zb) ∧
        lowerHalf z b =ᵐ[μ i] lowerHalf (zvec zb) (bval zb) := by
  by_cases hz : zvec zb = 0
  · rw [hz]
    exact exists_far_hyperplane hd hμ (bval_ne_zero_of_zvec_eq_zero hz)
  · exact ⟨zvec zb, hz, bval zb, fun _ =>
      ⟨Eventually.of_forall fun _ => Iff.rfl, Eventually.of_forall fun _ => Iff.rfl⟩⟩

/-- A mass lying in `H⁺(z, b)`, `z ≠ 0`, has `μ(H⁺) − μ(H⁻) = 1`. -/
theorem halfDiff_eq_one {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMass μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) {b : ℝ} (h : μ.real (upperHalf z b) = 1) :
    halfDiff μ z b = 1 := by
  have := hμ.prob
  have hsub : lowerHalf z b ⊆ (upperHalf z b)ᶜ ∪ {x | inner ℝ x z = b} := fun x hx => by
    by_cases h' : x ∈ upperHalf z b
    · exact Or.inr (le_antisymm hx h')
    · exact Or.inl h'
  have hmeas : MeasurableSet (upperHalf z b) :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hnull : μ.real {x | inner ℝ x z = b} = 0 := by simp [Measure.real, hμ.null z hz b]
  have h₁ := measureReal_mono (μ := μ) hsub
  have h₂ := measureReal_union_le (μ := μ) (upperHalf z b)ᶜ {x | inner ℝ x z = b}
  rw [measureReal_compl hmeas, probReal_univ, h, hnull] at h₂
  have h₃ : 0 ≤ μ.real (lowerHalf z b) := measureReal_nonneg
  rw [halfDiff, h]
  linarith

/-- **Corollary 5.1.** Let `x₀, …, x_M ∈ ℝᵉ` and let `μ₀, …, μ_M` be masses on `ℝ^{e+1}` such that
for some `c > 0` every affine hyperplane `H` has an `ℓ` with `|μ_ℓ(H⁺) − μ_ℓ(H⁻)| ≥ c`. Then
there are an affine hyperplane `H` and disjoint `S`, `T` with
`conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, `μᵢ(H⁺) − μᵢ(H⁻) ≥ c` for `i ∈ S` and
`μᵢ(H⁻) − μᵢ(H⁺) ≥ c` for `i ∈ T`. Corollary 5.1 of arXiv:2509.07247. -/
theorem corollary_5_1 {e M : ℕ} (x : Fin (M + 1) → Fin e → ℝ)
    (μ : Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (e + 1)))) (hμ : ∀ i, IsMass (μ i))
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 → ∀ b : ℝ, ∃ ℓ,
      c ≤ |(μ ℓ).real (upperHalf z b) - (μ ℓ).real (lowerHalf z b)|) :
    ∃ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 ∧ ∃ b : ℝ, ∃ S T : Finset (Fin (M + 1)),
      Disjoint S T ∧ (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      (∀ i ∈ S, c ≤ (μ i).real (upperHalf z b) - (μ i).real (lowerHalf z b)) ∧
      ∀ i ∈ T, c ≤ (μ i).real (lowerHalf z b) - (μ i).real (upperHalf z b) := by
  -- `c ≤ 1`, from any genuine hyperplane
  have hc1 : c ≤ 1 := by
    obtain ⟨ℓ, hℓ⟩ := hcov (EuclideanSpace.single 0 1) (by simp) 0
    exact hℓ.trans (abs_halfDiff_le_one (hμ ℓ) _ _)
  let C : AntipodalCover (e + 1) M :=
    { A := fun i => {zb | c ≤ halfDiff (μ i) (zvec zb) (bval zb)}
      closed := fun i => isClosed_le continuous_const (continuous_halfDiff (hμ i))
      disj := fun i zb h h' => by
        simp only [mem_ofPred_eq, zvec_neg, bval_neg, halfDiff_neg] at h h'
        linarith
      cover := fun zb => by
        by_cases hz : zvec zb = 0
        · refine ⟨0, ?_⟩
          have hb := bval_ne_zero_of_zvec_eq_zero hz
          rcases hb.lt_or_gt with hb | hb
          · left
            simp only [mem_ofPred_eq, hz, halfDiff_zero_of_neg (hμ 0) hb]
            exact hc1
          · right
            simp only [mem_ofPred_eq, zvec_neg, bval_neg, hz, neg_zero,
              halfDiff_zero_of_neg (hμ 0) (neg_lt_zero.2 hb)]
            exact hc1
        · obtain ⟨ℓ, hℓ⟩ := hcov _ hz (bval zb)
          refine ⟨ℓ, ?_⟩
          rcases le_abs'.1 hℓ with h | h
          · right
            simp only [mem_ofPred_eq, zvec_neg, bval_neg, halfDiff_neg]
            simp only [halfDiff]
            linarith
          · left; exact h }
  obtain ⟨S, T, hS, hT, hST, hmeet, zb, hzS, hzT⟩ := theorem_1_2_nonempty C x
  have hS' : ∀ i ∈ S, c ≤ halfDiff (μ i) (zvec zb) (bval zb) := hzS
  have hT' : ∀ i ∈ T, c ≤ -halfDiff (μ i) (zvec zb) (bval zb) := fun i hi => by
    have := hzT i hi
    simp only [C, mem_ofPred_eq, zvec_neg, bval_neg, halfDiff_neg] at this
    exact this
  have hz : zvec zb ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := hS
    obtain ⟨j, hj⟩ := hT
    have hb := bval_ne_zero_of_zvec_eq_zero hz
    have h₁ := hS' i hi
    have h₂ := hT' j hj
    rw [hz] at h₁ h₂
    rcases hb.lt_or_gt with hb | hb
    · rw [halfDiff_zero_of_neg (hμ j) hb] at h₂
      linarith
    · rw [halfDiff_zero_of_pos (hμ i) hb] at h₁
      linarith
  refine ⟨zvec zb, hz, bval zb, S, T, hST, hmeet, fun i hi => hS' i hi, fun i hi => ?_⟩
  have := hT' i hi
  simp only [halfDiff] at this
  linarith

/-! ### Example 5.2: the ham sandwich theorem -/

theorem upperHalf_smul {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    upperHalf (r • z) (r * b) = upperHalf z b := by
  ext x
  simp only [upperHalf, mem_ofPred_eq, inner_smul_right]
  exact mul_le_mul_iff_of_pos_left hr

theorem lowerHalf_smul {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    lowerHalf (r • z) (r * b) = lowerHalf z b := by
  ext x
  simp only [lowerHalf, mem_ofPred_eq, inner_smul_right]
  exact mul_le_mul_iff_of_pos_left hr

theorem halfDiff_smul {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z b) {r : ℝ}
    (hr : 0 < r) : halfDiff μ (r • z) (r * b) = halfDiff μ z b := by
  simp [halfDiff, upperHalf_smul z b hr, lowerHalf_smul z b hr]

/-- Every `(z, b) ≠ 0` is a positive multiple of a point of `Sᵈ`. -/
theorem exists_sphere_param {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) (h : z ≠ 0 ∨ b ≠ 0) :
    ∃ zb : Sphere d, ∃ r > 0, zvec zb = r • z ∧ bval zb = r * b := by
  set v : EuclideanSpace ℝ (Fin (d + 1)) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (α := fun _ => ℝ) (fun j => z j) b)
  have hv : v ≠ 0 := by
    intro hv
    have h' := fun k => congrArg (fun u => (EuclideanSpace.equiv (Fin (d + 1)) ℝ) u k) hv
    rcases h with h | h
    · apply h
      ext j
      simpa [v] using h' (Fin.castSucc j)
    · exact h (by simpa [v] using h' (Fin.last d))
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hn.ne']⟩, ‖v‖⁻¹, inv_pos.2 hn, ?_, ?_⟩
  · ext j
    simp [zvec, v]
  · simp [bval, v]

/-- `d` affinely independent points `0, e₁, …, e_{d−1}` of `ℝ^{d−1}`. -/
def simplexPoints (e : ℕ) (i : Fin (e + 1)) : Fin e → ℝ :=
  fun j => if i.val = j.val + 1 then 1 else 0

theorem affMap_simplexPoints_apply {e : ℕ} (a : Fin (e + 1) → ℝ) (j : Fin e) :
    affMap (simplexPoints e) a j = a j.succ := by
  simp only [affMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simplexPoints,
    Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  simp [Fin.val_inj]

/-- The points `simplexPoints e` admit no Radon pair. -/
theorem not_radon_simplexPoints {e : ℕ} (S T : Finset (Fin (e + 1))) (hST : Disjoint S T) :
    ¬ (convexHull ℝ (simplexPoints e '' S) ∩ convexHull ℝ (simplexPoints e '' T)).Nonempty := by
  rw [← affMap_image_face, ← affMap_image_face]
  rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩
  have ha' := mem_face_iff.1 ha
  have hb' := mem_face_iff.1 hb
  have hsucc : ∀ j : Fin e, a j.succ = 0 ∧ b j.succ = 0 := fun j => by
    have hj : a j.succ = b j.succ := by
      have := congrFun hab j
      rw [affMap_simplexPoints_apply, affMap_simplexPoints_apply] at this
      exact this.symm
    by_cases hS : j.succ ∈ S
    · have := hb'.2.2 _ (Finset.disjoint_left.1 hST hS)
      exact ⟨hj.trans this, this⟩
    · have := ha'.2.2 _ hS
      exact ⟨this, hj.symm.trans this⟩
  have h0 : ∀ c : Fin (e + 1) → ℝ, ∑ i, c i = 1 → (∀ j : Fin e, c j.succ = 0) → c 0 = 1 :=
    fun c hc h => by simpa [Fin.sum_univ_succ, h] using hc
  have ha0 := h0 a ha'.2.1 fun j => (hsucc j).1
  have hb0 := h0 b hb'.2.1 fun j => (hsucc j).2
  have h0S : (0 : Fin (e + 1)) ∈ S := by
    by_contra h; rw [ha'.2.2 0 h] at ha0; exact zero_ne_one ha0
  have h0T : (0 : Fin (e + 1)) ∈ T := by
    by_contra h; rw [hb'.2.2 0 h] at hb0; exact zero_ne_one hb0
  exact Finset.disjoint_left.1 hST h0S h0T

/-- **Example 5.2**, the ham sandwich theorem from Corollary 5.1: for `d` masses on `ℝᵈ` there is
an affine hyperplane `H` with `μᵢ(H⁺) = μᵢ(H⁻)` for all `i`. Example 5.2 of arXiv:2509.07247. -/
theorem example_5_2 {e : ℕ} (μ : Fin (e + 1) → Measure (EuclideanSpace ℝ (Fin (e + 1))))
    (hμ : ∀ i, IsMass (μ i)) :
    ∃ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = (μ i).real (lowerHalf z b) := by
  by_contra H
  push Not at H
  set G : Sphere (e + 1) → ℝ := fun zb => ∑ i, halfDiff (μ i) (zvec zb) (bval zb) ^ 2
  have hG : Continuous G := continuous_finsetSum _ fun i _ => (continuous_halfDiff (hμ i)).pow 2
  have hGpos : ∀ zb, 0 < G zb := fun zb => by
    by_cases hz : zvec zb = 0
    · have hb := bval_ne_zero_of_zvec_eq_zero hz
      have h1 : halfDiff (μ 0) (zvec zb) (bval zb) ^ 2 = 1 := by
        rw [hz]
        rcases hb.lt_or_gt with hb | hb
        · rw [halfDiff_zero_of_neg (hμ 0) hb]; norm_num
        · rw [halfDiff_zero_of_pos (hμ 0) hb]; norm_num
      have := Finset.single_le_sum (f := fun i => halfDiff (μ i) (zvec zb) (bval zb) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
      linarith
    · obtain ⟨i, hi⟩ := H _ hz (bval zb)
      have hi' : halfDiff (μ i) (zvec zb) (bval zb) ≠ 0 := fun h => hi (sub_eq_zero.1 h)
      exact lt_of_lt_of_le (by positivity)
        (Finset.single_le_sum (f := fun i => halfDiff (μ i) (zvec zb) (bval zb) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have := sphere_nonempty (e + 1)
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hG.continuousOn
  set g₀ := G y₀
  have hg₀ : 0 < g₀ := hGpos y₀
  have hn : (0 : ℝ) < e + 1 := by positivity
  set c := √(g₀ / (e + 1))
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hg₀ hn)
  obtain ⟨z, hz, b, S, T, hST, hmeet, -⟩ := corollary_5_1 (simplexPoints e) μ hμ c hc
    (fun z hz b => by
      obtain ⟨zb, r, hr, hzr, hbr⟩ := exists_sphere_param z b (Or.inl hz)
      have hmin : g₀ ≤ G zb := hy₀ (Set.mem_univ zb)
      obtain ⟨i, hi⟩ : ∃ i, g₀ / (e + 1) ≤ halfDiff (μ i) (zvec zb) (bval zb) ^ 2 := by
        by_contra hc'
        push Not at hc'
        have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hc' i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        push_cast at this
        rw [mul_div_cancel₀ _ hn.ne'] at this
        linarith
      refine ⟨i, ?_⟩
      rw [hzr, hbr, halfDiff_smul _ _ _ hr] at hi
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hi)
  exact not_radon_simplexPoints S T hST hmeet

/-- **Example 5.2**, `d + 1` masses: let `μ₀, …, μ_d` be masses on `ℝᵈ` such that for every
hyperplane `H` some `μᵢ` lies entirely on one side of it (`μᵢ(H⁺) = 1` or `μᵢ(H⁻) = 1`). Then for
every `I ⊆ {0, …, d}` some hyperplane `H` has `μᵢ(H⁺) = 1` for `i ∈ I` and `μᵢ(H⁻) = 1` for
`i ∉ I`. From Remark 3.10 (Corollary 5.1 with `d + 1` points with a unique Radon partition).
Example 5.2 of arXiv:2509.07247. -/
theorem example_5_2_separated {e : ℕ}
    (μ : Fin (e + 2) → Measure (EuclideanSpace ℝ (Fin (e + 1)))) (hμ : ∀ i, IsMass (μ i))
    (hside : ∀ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 → ∀ b : ℝ, ∃ ℓ,
      (μ ℓ).real (upperHalf z b) = 1 ∨ (μ ℓ).real (lowerHalf z b) = 1)
    (I : Finset (Fin (e + 2))) :
    ∃ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 ∧ ∃ b : ℝ,
      (∀ i ∈ I, (μ i).real (upperHalf z b) = 1) ∧ ∀ i ∉ I, (μ i).real (lowerHalf z b) = 1 := by
  let C : AntipodalCover (e + 1) (e + 1) :=
    { A := fun i => {zb | 1 ≤ halfDiff (μ i) (zvec zb) (bval zb)}
      closed := fun i => isClosed_le continuous_const (continuous_halfDiff (hμ i))
      disj := fun i zb h h' => by
        simp only [mem_ofPred_eq, zvec_neg, bval_neg, halfDiff_neg] at h h'
        linarith
      cover := fun zb => by
        by_cases hz : zvec zb = 0
        · refine ⟨0, ?_⟩
          rcases (bval_ne_zero_of_zvec_eq_zero hz).lt_or_gt with hb | hb
          · left
            simp only [mem_ofPred_eq, hz, halfDiff_zero_of_neg (hμ 0) hb, le_refl]
          · right
            simp only [mem_ofPred_eq, zvec_neg, bval_neg, hz, neg_zero,
              halfDiff_zero_of_neg (hμ 0) (neg_lt_zero.2 hb), le_refl]
        · obtain ⟨ℓ, hℓ⟩ := hside _ hz (bval zb)
          refine ⟨ℓ, ?_⟩
          rcases hℓ with h | h
          · exact Or.inl (halfDiff_eq_one (hμ ℓ) hz h).ge
          · right
            simp only [mem_ofPred_eq, zvec_neg, bval_neg]
            exact (halfDiff_eq_one (hμ ℓ) (neg_ne_zero.2 hz) (by rwa [upperHalf_neg])).ge }
  obtain ⟨y, hyI, hyI'⟩ := remark_3_10 C I
  obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq (Nat.succ_pos e) hμ y
  have hU : ∀ i, (μ i).real (upperHalf z b) = (μ i).real (upperHalf (zvec y) (bval y)) :=
    fun i => measureReal_congr (hzb i).1
  have hL : ∀ i, (μ i).real (lowerHalf z b) = (μ i).real (lowerHalf (zvec y) (bval y)) :=
    fun i => measureReal_congr (hzb i).2
  have hle : ∀ i (s : Set (EuclideanSpace ℝ (Fin (e + 1)))), (μ i).real s ≤ 1 := fun i s => by
    have := (hμ i).prob; exact measureReal_le_one
  refine ⟨z, hz, b, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hyI i hi
    simp only [C, mem_ofPred_eq, halfDiff] at h
    have := hle i (upperHalf (zvec y) (bval y))
    have : 0 ≤ (μ i).real (lowerHalf (zvec y) (bval y)) := measureReal_nonneg
    rw [hU]; linarith
  · have h := hyI' i hi
    simp only [C, mem_ofPred_eq, zvec_neg, bval_neg, halfDiff, upperHalf_neg, lowerHalf_neg] at h
    have := hle i (lowerHalf (zvec y) (bval y))
    have : 0 ≤ (μ i).real (upperHalf (zvec y) (bval y)) := measureReal_nonneg
    rw [hL]; linarith

/-! ### Theorem 6.3 -/

/-- The chessboard defect `ρ_μ(H₁, H₂) = μ(H₁⁺ ∩ H₂⁺) + μ(H₁⁻ ∩ H₂⁻) − μ(H₁⁺ ∩ H₂⁻) − μ(H₁⁻ ∩ H₂⁺)`
for `H₁ = H(z, b)` and `H₂ = H(w, 0)`. -/
def chess {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  μ.real (upperHalf z b ∩ upperHalf w 0) + μ.real (lowerHalf z b ∩ lowerHalf w 0) -
    (μ.real (upperHalf z b ∩ lowerHalf w 0) + μ.real (lowerHalf z b ∩ upperHalf w 0))

theorem chess_neg_left {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z b w) :
    chess μ (-z) (-b) w = -chess μ z b w := by
  simp only [chess, upperHalf_neg, lowerHalf_neg]
  ring

theorem chess_neg_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (z b w) :
    chess μ z b (-w) = -chess μ z b w := by
  have h₁ := upperHalf_neg w 0
  have h₂ := lowerHalf_neg w 0
  rw [neg_zero] at h₁ h₂
  simp only [chess, h₁, h₂]
  ring

/-- The mass of the intersection of two half-spaces depends continuously on the parameters
`((z, b), w) ∈ Sᵈ × S^{d−1}`. -/
theorem continuous_measure_quadrant {d : ℕ} (hd : 1 ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMass μ) (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    Continuous fun p : Sphere d × Sphere (d - 1) =>
      μ.real ({x | 0 ≤ σ₁ * (inner ℝ x (zvec p.1) - bval p.1)} ∩
        {x | 0 ≤ σ₂ * inner ℝ x (wvec p.2)}) := by
  have := hμ.prob
  let g : Fin 2 → Sphere d × Sphere (d - 1) → EuclideanSpace ℝ (Fin d) → ℝ := fun k p x =>
    if k = 0 then σ₁ * (inner ℝ x (zvec p.1) - bval p.1) else σ₂ * inner ℝ x (wvec p.2)
  have h := continuous_measureReal_setOf_forall_nonneg μ g (Fin.forall_fin_two.2
      ⟨by
        simp only [g, ↓reduceIte]
        exact continuous_const.mul ((continuous_snd.inner
          (continuous_zvec.comp (continuous_fst.comp continuous_fst))).sub
          (continuous_bval.comp (continuous_fst.comp continuous_fst))), by
        simp only [g, one_ne_zero, ↓reduceIte]
        exact continuous_const.mul (continuous_snd.inner
          (continuous_wvec.comp (continuous_snd.comp continuous_fst)))⟩)
    (fun p => Fin.forall_fin_two.2
      ⟨by
        simp only [g, ↓reduceIte, mul_eq_zero, hσ₁, false_or]
        refine null_inner_sub hμ _ _ ?_
        by_cases h : zvec p.1 = 0
        · exact Or.inr (bval_ne_zero_of_zvec_eq_zero h)
        · exact Or.inl h, by
        simp only [g, one_ne_zero, ↓reduceIte, mul_eq_zero, hσ₂, false_or]
        simpa using null_inner_sub hμ (wvec p.2) 0 (Or.inl (wvec_ne_zero hd p.2))⟩)
  refine h.congr fun p => ?_
  congr 1
  ext x
  simp [g, Fin.forall_fin_two]

theorem continuous_chess {d : ℕ} (hd : 1 ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMass μ) :
    Continuous fun p : Sphere d × Sphere (d - 1) => chess μ (zvec p.1) (bval p.1) (wvec p.2) := by
  have hU : ∀ (z : EuclideanSpace ℝ (Fin d)) b, upperHalf z b = {x | 0 ≤ 1 * (inner ℝ x z - b)} :=
    fun z b => by ext x; simp [upperHalf]
  have hL : ∀ (z : EuclideanSpace ℝ (Fin d)) b,
      lowerHalf z b = {x | 0 ≤ -1 * (inner ℝ x z - b)} := fun z b => by ext x; simp [lowerHalf]
  have hU₂ : ∀ w : EuclideanSpace ℝ (Fin d), upperHalf w 0 = {x | 0 ≤ 1 * inner ℝ x w} :=
    fun w => by ext x; simp [upperHalf]
  have hL₂ : ∀ w : EuclideanSpace ℝ (Fin d), lowerHalf w 0 = {x | 0 ≤ -1 * inner ℝ x w} :=
    fun w => by ext x; simp [lowerHalf]
  simp only [chess, hU₂, hL₂]
  simp only [hU, hL]
  have c := continuous_measure_quadrant hd hμ
  exact ((c 1 1 one_ne_zero one_ne_zero).add (c (-1) (-1) (by norm_num) (by norm_num))).sub
    ((c 1 (-1) one_ne_zero (by norm_num)).add (c (-1) 1 (by norm_num) one_ne_zero))

/-- If the half-spaces of `H₁` agree up to `μ`-null sets for two parameters, so do the chessboard
defects. -/
theorem chess_congr {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {z z' b b'}
    (hU : upperHalf z b =ᵐ[μ] upperHalf z' b') (hL : lowerHalf z b =ᵐ[μ] lowerHalf z' b')
    (w : EuclideanSpace ℝ (Fin d)) : chess μ z b w = chess μ z' b' w := by
  have hU₂ : upperHalf w 0 =ᵐ[μ] upperHalf w 0 := Eventually.of_forall fun _ => Iff.rfl
  have hL₂ : lowerHalf w 0 =ᵐ[μ] lowerHalf w 0 := Eventually.of_forall fun _ => Iff.rfl
  rw [chess, chess, measureReal_congr (hU.inter hU₂), measureReal_congr (hL.inter hL₂),
    measureReal_congr (hU.inter hL₂), measureReal_congr (hL.inter hU₂)]

/-- Theorem 6.3 for the family parametrized by `Sᵈ × S^{d−1}`: `H₁ = H(z, b)` with
`(z, b) ∈ Sᵈ` (`z = 0` gives the degenerate partitions) and `H₂ = H(w, 0)`, `w ∈ S^{d−1}`. This is
the form proved from Theorem 6.2. -/
theorem theorem_6_3_sphere (t M : ℕ) (x : Fin (M + 1) → Fin (2 * 2 ^ t - 2) → ℝ)
    (μ : Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t)))) (hμ : ∀ i, IsMass (μ i))
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ v : Sphere (2 ^ t) × Sphere (2 ^ t - 1),
      ∃ ℓ, c ≤ |chess (μ ℓ) (zvec v.1) (bval v.1) (wvec v.2)|) :
    ∃ v : Sphere (2 ^ t) × Sphere (2 ^ t - 1), ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      (∀ i ∈ S, c ≤ chess (μ i) (zvec v.1) (bval v.1) (wvec v.2)) ∧
      ∀ i ∈ T, chess (μ i) (zvec v.1) (bval v.1) (wvec v.2) ≤ -c := by
  have hd : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hg₁ : ∀ i (v : Sphere (2 ^ t) × Sphere (2 ^ t - 1)),
      chess (μ i) (zvec (g₁ v).1) (bval (g₁ v).1) (wvec (g₁ v).2) =
        -chess (μ i) (zvec v.1) (bval v.1) (wvec v.2) := fun i v => by
    simp only [g₁, zvec_neg, bval_neg, chess_neg_left]
  have hg₂ : ∀ i (v : Sphere (2 ^ t) × Sphere (2 ^ t - 1)),
      chess (μ i) (zvec (g₂ v).1) (bval (g₂ v).1) (wvec (g₂ v).2) =
        -chess (μ i) (zvec v.1) (bval v.1) (wvec v.2) := fun i v => by
    simp only [g₂, wvec_neg, chess_neg_right]
  let C : ProductCover (2 ^ t) M :=
    { A := fun i => {v | c ≤ chess (μ i) (zvec v.1) (bval v.1) (wvec v.2)}
      closed := fun i => isClosed_le continuous_const (continuous_chess hd (hμ i))
      disj₁ := fun i v h h' => by
        simp only [mem_ofPred_eq, hg₁] at h h'
        linarith
      disj₂ := fun i v h h' => by
        simp only [mem_ofPred_eq, hg₂] at h h'
        linarith
      cover := fun v => by
        obtain ⟨ℓ, hℓ⟩ := hcov v
        refine ⟨ℓ, ?_⟩
        rcases le_abs'.1 hℓ with h | h
        · right; left
          simp only [mem_ofPred_eq, hg₁]
          linarith
        · left; exact h }
  obtain ⟨S, T, hST, hmeet, α, β, v, hS, hT⟩ := theorem_6_2 t M C x
  refine ⟨v, T, S, hST.symm,
    by rwa [Set.inter_comm], fun i hi => ?_, fun i hi => ?_⟩
  · have := hT i hi
    simp only [act₀₃, C] at this
    split_ifs at this
    · simpa only [mem_ofPred_eq, hg₁, hg₂, neg_neg] using this
    · exact this
  · have := hS i hi
    simp only [act₁₂, C] at this
    split_ifs at this
    · simp only [mem_ofPred_eq, hg₁] at this; linarith
    · simp only [mem_ofPred_eq, hg₂] at this; linarith


/-- **Theorem 6.3.** Let `d = 2ᵗ`, `x₀, …, x_M ∈ ℝ^{2d−2}`, and let `μ₀, …, μ_M` be masses on `ℝᵈ`
such that for some `c > 0`, every hyperplane `H₁ = H(z, b)` and every hyperplane `H₂ = H(w, 0)`
through the origin, some `ℓ` has `|ρ_{μ_ℓ}(H₁, H₂)| ≥ c`. Then there are hyperplanes `H₁` and
`H₂ = H(w, 0)` and disjoint `S`, `T` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`,
`ρ_{μᵢ}(H₁, H₂) ≥ c` for `i ∈ S` and `ρ_{μᵢ}(H₁, H₂) ≤ −c` for `i ∈ T`. Theorem 6.3 of
arXiv:2509.07247. -/
theorem theorem_6_3 (t M : ℕ) (x : Fin (M + 1) → Fin (2 * 2 ^ t - 2) → ℝ)
    (μ : Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t)))) (hμ : ∀ i, IsMass (μ i))
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 → ∀ (b : ℝ)
      (w : EuclideanSpace ℝ (Fin (2 ^ t))), w ≠ 0 → ∃ ℓ, c ≤ |chess (μ ℓ) z b w|) :
    ∃ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 ∧ ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (2 ^ t))),
      w ≠ 0 ∧ ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
        (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
        (∀ i ∈ S, c ≤ chess (μ i) z b w) ∧ ∀ i ∈ T, chess (μ i) z b w ≤ -c := by
  have hd : 0 < 2 ^ t := Nat.two_pow_pos t
  obtain ⟨v, S, T, hST, hmeet, hS, hT⟩ := theorem_6_3_sphere t M x μ hμ c hc fun v => by
    obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq hd hμ v.1
    obtain ⟨ℓ, hℓ⟩ := hcov z hz b (wvec v.2) (wvec_ne_zero hd v.2)
    exact ⟨ℓ, by rwa [chess_congr (hzb ℓ).1 (hzb ℓ).2] at hℓ⟩
  obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq hd hμ v.1
  refine ⟨z, hz, b, wvec v.2, wvec_ne_zero hd v.2, S, T, hST, hmeet, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [chess_congr (hzb i).1 (hzb i).2]; exact hS i hi
  · rw [chess_congr (hzb i).1 (hzb i).2]; exact hT i hi

/-- **Theorem 6.3, `m = 2d − 1`.** For masses `μ₁, …, μ_{2d−1}` on `ℝᵈ`, `d = 2ᵗ`, there are
hyperplanes `H₁` and `H₂ = H(w, 0)` through the origin that form chessboard partitions of all
`μᵢ`: `ρ_{μᵢ}(H₁, H₂) = 0`. From Theorem 6.3 with `2d − 1` points of `ℝ^{2d−2}` without a Radon
pair. Stated after Theorem 6.3 of arXiv:2509.07247. -/
theorem theorem_6_3_chessboard (t : ℕ)
    (μ : Fin (2 * 2 ^ t - 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t)))) (hμ : ∀ i, IsMass (μ i)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 ∧ ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (2 ^ t))),
      w ≠ 0 ∧ ∀ i, chess (μ i) z b w = 0 := by
  by_contra H
  push Not at H
  have hd : 0 < 2 ^ t := Nat.two_pow_pos t
  set e := 2 * 2 ^ t - 2
  have hm : 2 * 2 ^ t - 1 = e + 1 := by omega
  set μ' : Fin (e + 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t))) := fun i => μ (Fin.cast hm.symm i)
  have hμ' : ∀ i, IsMass (μ' i) := fun i => hμ _
  set G : Sphere (2 ^ t) × Sphere (2 ^ t - 1) → ℝ := fun v =>
    ∑ i, chess (μ' i) (zvec v.1) (bval v.1) (wvec v.2) ^ 2
  have hG : Continuous G :=
    continuous_finsetSum _ fun i _ => (continuous_chess hd (hμ' i)).pow 2
  have hGpos : ∀ v, 0 < G v := fun v => by
    obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq hd hμ' v.1
    obtain ⟨i, hi⟩ := H z hz b (wvec v.2) (wvec_ne_zero hd v.2)
    have hi' : chess (μ' (Fin.cast hm i)) (zvec v.1) (bval v.1) (wvec v.2) ≠ 0 := by
      rw [← chess_congr (hzb _).1 (hzb _).2]
      simpa [μ'] using hi
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun i => chess (μ' i) (zvec v.1) (bval v.1) (wvec v.2) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ _))
  have := sphere_nonempty (2 ^ t)
  have := sphere_nonempty (2 ^ t - 1)
  obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hG.continuousOn
  set g₀ := G v₀
  have hg₀ : 0 < g₀ := hGpos v₀
  have hn : (0 : ℝ) < e + 1 := by positivity
  set c := √(g₀ / (e + 1))
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hg₀ hn)
  obtain ⟨v, S, T, hST, hmeet, -⟩ := theorem_6_3_sphere t e (simplexPoints e) μ' hμ' c hc
    (fun v => by
      have hmin : g₀ ≤ G v := hv₀ (Set.mem_univ v)
      obtain ⟨i, hi⟩ : ∃ i, g₀ / (e + 1) ≤ chess (μ' i) (zvec v.1) (bval v.1) (wvec v.2) ^ 2 := by
        by_contra hc'
        push Not at hc'
        have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hc' i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        push_cast at this
        rw [mul_div_cancel₀ _ hn.ne'] at this
        linarith
      refine ⟨i, ?_⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hi)
  exact not_radon_simplexPoints S T hST hmeet

end FanCovering
