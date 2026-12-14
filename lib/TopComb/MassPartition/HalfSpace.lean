module

public import TopComb.BorsukUlam
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-!
# Half-space masses

For finite measures that vanish on affine hyperplanes, the masses of the two closed
half-spaces vary continuously with their oriented sphere parameter. The poles represent
an empty half-space and its complement. The half-space defect is continuous and odd.
The continuity argument is the dominated-convergence argument used in Section 5 of
arXiv:2509.07247 and Section 5 of arXiv:2309.14539.
-/

noncomputable section

open Set Filter Topology MeasureTheory TopComb.Examples

namespace TopComb.MassPartition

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

/-- A measure vanishes on affine hyperplanes with nonzero normal. -/
def NullHyperplanes {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ∀ b : ℝ, μ {x | inner ℝ x z = b} = 0

/-- The closed half-space above an oriented affine hyperplane. -/
def upperHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | b ≤ inner ℝ x z}

/-- The closed half-space below an oriented affine hyperplane. -/
def lowerHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | inner ℝ x z ≤ b}

@[simp] theorem upperHalf_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    upperHalf (-z) (-b) = lowerHalf z b := by
  ext x; simp [upperHalf, lowerHalf, inner_neg_right]

@[simp] theorem lowerHalf_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    lowerHalf (-z) (-b) = upperHalf z b := by
  ext x; simp [upperHalf, lowerHalf, inner_neg_right]

theorem isClosed_upperHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsClosed (upperHalf z b) := isClosed_le continuous_const (continuous_id.inner continuous_const)

theorem isClosed_lowerHalf {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsClosed (lowerHalf z b) := isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- The normal coordinate of an oriented sphere parameter. -/
def sphereNormal {d : ℕ} (u : Sphere d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => u.1 i.castSucc

/-- The offset coordinate of an oriented sphere parameter. -/
def sphereOffset {d : ℕ} (u : Sphere d) : ℝ := u.1 (Fin.last d)

theorem continuous_sphereNormal {d : ℕ} : Continuous (sphereNormal (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous.comp continuous_subtype_val)

theorem continuous_sphereOffset {d : ℕ} : Continuous (sphereOffset (d := d)) :=
  (EuclideanSpace.proj (Fin.last d)).continuous.comp continuous_subtype_val

@[simp] theorem sphereNormal_neg {d : ℕ} (u : Sphere d) :
    sphereNormal (-u) = -sphereNormal u := by
  ext i
  simp [sphereNormal]

@[simp] theorem sphereOffset_neg {d : ℕ} (u : Sphere d) :
    sphereOffset (-u) = -sphereOffset u := rfl

theorem sphereOffset_ne_zero_of_sphereNormal_eq_zero {d : ℕ} {u : Sphere d}
    (h : sphereNormal u = 0) : sphereOffset u ≠ 0 := by
  intro hb
  have hu : u.1 = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hb
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h
      simpa [sphereNormal] using this
  have hu1 : ‖u.1‖ = 1 := by simp
  rw [hu, norm_zero] at hu1
  exact zero_ne_one hu1

theorem NullHyperplanes.null_inner_sub {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : NullHyperplanes μ) (z : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hzb : z ≠ 0 ∨ b ≠ 0) : μ {x | inner ℝ x z - b = 0} = 0 := by
  by_cases hz : z = 0
  · have hb := hzb.resolve_left (not_not.2 hz)
    have : {x : EuclideanSpace ℝ (Fin d) | inner ℝ x z - b = 0} = ∅ := by
      ext x; simp [hz, hb]
    rw [this, measure_empty]
  · simpa [sub_eq_zero] using hμ z hz b

/-- The mass of a closed half-space is continuous in its sphere parameter. -/
theorem continuous_measure_upperHalf {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : NullHyperplanes μ) :
    Continuous fun u : Sphere d => μ.real (upperHalf (sphereNormal u) (sphereOffset u)) := by
  have := continuous_measureReal_setOf_forall_nonneg μ
    (fun (_ : Unit) (u : Sphere d) x => inner ℝ x (sphereNormal u) - sphereOffset u)
    (fun _ => (continuous_snd.inner (continuous_sphereNormal.comp continuous_fst)).sub
      (continuous_sphereOffset.comp continuous_fst))
    (fun u _ => hμ.null_inner_sub _ _ (by
      by_cases h : sphereNormal u = 0
      · exact Or.inr (sphereOffset_ne_zero_of_sphereNormal_eq_zero h)
      · exact Or.inl h))
  simpa [upperHalf, sub_nonneg] using this

/-- The difference between the masses of the two closed half-spaces. -/
def halfDiff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  μ.real (upperHalf z b) - μ.real (lowerHalf z b)

@[simp] theorem halfDiff_neg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) : halfDiff μ (-z) (-b) = -halfDiff μ z b := by
  simp [halfDiff]

/-- The half-space defect of a finite measure is continuous on the sphere. -/
theorem continuous_halfDiff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : NullHyperplanes μ) :
    Continuous fun u : Sphere d => halfDiff μ (sphereNormal u) (sphereOffset u) := by
  refine (continuous_measure_upperHalf hμ).sub ?_
  have h := (continuous_measure_upperHalf hμ).comp (continuous_neg (G := Sphere d))
  refine h.congr fun u => ?_
  simp

theorem halfDiff_zero_of_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {b : ℝ} (hb : 0 < b) : halfDiff μ 0 b = -μ.real univ := by
  have h₁ : upperHalf (0 : EuclideanSpace ℝ (Fin d)) b = ∅ := by
    ext x; simp [upperHalf, not_le.2 hb]
  have h₂ : lowerHalf (0 : EuclideanSpace ℝ (Fin d)) b = univ := by
    ext x; simp [lowerHalf, hb.le]
  simp [halfDiff, h₁, h₂]

theorem halfDiff_zero_of_neg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {b : ℝ} (hb : b < 0) : halfDiff μ 0 b = μ.real univ := by
  have := halfDiff_zero_of_pos μ (neg_pos.2 hb)
  rw [← neg_zero, halfDiff_neg] at this
  linarith

theorem abs_halfDiff_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    |halfDiff μ z b| ≤ μ.real univ := by
  have h₁ := measureReal_mono (μ := μ) (subset_univ (upperHalf z b))
  have h₂ := measureReal_mono (μ := μ) (subset_univ (lowerHalf z b))
  have h₃ : 0 ≤ μ.real (upperHalf z b) := measureReal_nonneg
  have h₄ : 0 ≤ μ.real (lowerHalf z b) := measureReal_nonneg
  rw [halfDiff, abs_le]
  constructor <;> linarith

/-- A null boundary makes the two half-space masses sum to the total mass. -/
theorem measure_upperHalf_add_lowerHalf {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : NullHyperplanes μ) {z : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hzb : z ≠ 0 ∨ b ≠ 0) :
    μ.real (upperHalf z b) + μ.real (lowerHalf z b) = μ.real univ := by
  have hinter : μ (upperHalf z b ∩ lowerHalf z b) = 0 := by
    convert hμ.null_inner_sub z b hzb using 2
    ext x
    simp only [upperHalf, lowerHalf, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hunion : upperHalf z b ∪ lowerHalf z b = univ := by
    ext x
    simp only [upperHalf, lowerHalf, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := measureReal_union_add_inter (μ := μ) (s := upperHalf z b)
    (isClosed_lowerHalf z b).measurableSet
  simpa [hunion, Measure.real, hinter] using h.symm

/-- The centered half-space mass is half the difference of the two masses. -/
theorem halfDiff_eq_twice_centered {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : NullHyperplanes μ) {z : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hzb : z ≠ 0 ∨ b ≠ 0) :
    halfDiff μ z b = 2 * (μ.real (upperHalf z b) - μ.real univ / 2) := by
  have := measure_upperHalf_add_lowerHalf hμ hzb
  dsimp [halfDiff]
  linarith

/-- Finitely many bounded supports have the same half-space masses at a pole as at a
sufficiently distant affine hyperplane. -/
theorem exists_far_hyperplane {d : ℕ} (hd : 0 < d) {ι : Type*} [Finite ι]
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))}
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support) {b : ℝ} (hb : b ≠ 0) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b' : ℝ, ∀ i,
      upperHalf z b' =ᵐ[μ i] upperHalf 0 b ∧ lowerHalf z b' =ᵐ[μ i] lowerHalf 0 b := by
  let K := fun i => (μ i).support
  have hK : ∀ i, IsCompact (K i) := fun i =>
    Metric.isCompact_iff_isClosed_bounded.2 ⟨(μ i).isClosed_support, hbounded i⟩
  have hKμ : ∀ i, μ i (K i)ᶜ = 0 := fun i => (μ i).measure_compl_support
  obtain ⟨r, hr⟩ := (isCompact_iUnion hK).isBounded.subset_closedBall 0
  set u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : u ≠ 0 := by simp [u]
  have hin : ∀ i, ∀ x ∈ K i, inner ℝ x u < r + 1 := fun i x hx => by
    have h₁ := real_inner_le_norm x u
    have h₂ : ‖x‖ ≤ r := by simpa using hr (Set.mem_iUnion.2 ⟨i, hx⟩)
    have h₃ : ‖u‖ = 1 := by simp [u]
    rw [h₃, mul_one] at h₁
    linarith
  -- A hyperplane beyond a common bound separates the supports from infinity.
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

/-- A sphere parameter for boundedly supported measures can be replaced by an affine
hyperplane without changing either half-space mass. -/
theorem exists_hyperplane_ae_eq {d : ℕ} (hd : 0 < d) {ι : Type*} [Finite ι]
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))}
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support) (u : Sphere d) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ, ∀ i,
      upperHalf z b =ᵐ[μ i] upperHalf (sphereNormal u) (sphereOffset u) ∧
        lowerHalf z b =ᵐ[μ i] lowerHalf (sphereNormal u) (sphereOffset u) := by
  by_cases hz : sphereNormal u = 0
  · rw [hz]
    exact exists_far_hyperplane hd hbounded (sphereOffset_ne_zero_of_sphereNormal_eq_zero hz)
  · exact ⟨sphereNormal u, hz, sphereOffset u, fun _ =>
      ⟨Eventually.of_forall fun _ => Iff.rfl, Eventually.of_forall fun _ => Iff.rfl⟩⟩

end TopComb.MassPartition
