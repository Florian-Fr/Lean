module

public import ColorfulBU.Masses
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Prescribed fractions for separated convex supports

Corollary 5.4 of arXiv:2309.14539 is stated with convex hulls of bounded supports and
positive total masses. The prescribed fractions lie on the same side of one half.
A continuous truncated signed offset supplies an auxiliary odd test coordinate. A
common-value point must cut every convex support, and separation from the specified
point makes the auxiliary coordinate equal to `1` or `-1`.
-/

noncomputable section

open Set Filter Topology MeasureTheory TopComb TopComb.Examples TopComb.MassPartition

namespace ColorfulBU

/-- A hyperplane has points of `K` on both of its closed sides. -/
def Straddles {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : Sphere d) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K,
    inner ℝ a (sphereNormal u) ≤ sphereOffset u ∧
      sphereOffset u ≤ inner ℝ b (sphereNormal u)

/-- Straddling a support produces an intersection with its convex hull. -/
theorem Straddles.exists_mem_convexHull {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {u : Sphere d} (h : Straddles K u) :
    ∃ y ∈ convexHull ℝ K, inner ℝ y (sphereNormal u) = sphereOffset u := by
  obtain ⟨a, ha, b, hb, hlow, hhigh⟩ := h
  let g : ℝ → ℝ := fun t => inner ℝ ((1 - t) • a + t • b) (sphereNormal u)
  have hg : Continuous g :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).inner continuous_const
  have hmem : sphereOffset u ∈ Icc (g 0) (g 1) := by
    simpa [g] using And.intro hlow hhigh
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hg.continuousOn hmem
  refine ⟨(1 - t) • a + t • b, ?_, heq⟩
  exact (convex_convexHull ℝ K) (subset_convexHull ℝ K ha) (subset_convexHull ℝ K hb)
    (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- For compact `K`, its straddling sphere parameters form a compact set. -/
theorem isCompact_straddles {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) : IsCompact {u : Sphere d | Straddles K u} := by
  let Q : Set (Sphere d × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    (univ ×ˢ (K ×ˢ K)) ∩
      {p | inner ℝ p.2.1 (sphereNormal p.1) ≤ sphereOffset p.1 ∧
        sphereOffset p.1 ≤ inner ℝ p.2.2 (sphereNormal p.1)}
  have hQ : IsCompact Q := (isCompact_univ.prod (hK.prod hK)).inter_right
    ((isClosed_le ((continuous_fst.comp continuous_snd).inner
      (continuous_sphereNormal.comp continuous_fst))
      (continuous_sphereOffset.comp continuous_fst)).inter
      (isClosed_le (continuous_sphereOffset.comp continuous_fst)
        ((continuous_snd.comp continuous_snd).inner
          (continuous_sphereNormal.comp continuous_fst))))
  have heq : Prod.fst '' Q = {u : Sphere d | Straddles K u} := by
    ext u
    constructor
    · rintro ⟨⟨v, a, b⟩, hp, rfl⟩
      exact ⟨a, hp.1.2.1, b, hp.1.2.2, hp.2⟩
    · rintro ⟨a, ha, b, hb, hlow, hhigh⟩
      exact ⟨(u, a, b), ⟨⟨mem_univ _, ha, hb⟩, hlow, hhigh⟩, rfl⟩
  rw [← heq]
  exact hQ.image continuous_fst

/-- A half-space difference strictly between the extreme values forces straddling of
the measure's support. -/
theorem straddles_support_of_abs_halfDiff_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : NullHyperplanes μ) (u : Sphere d)
    (h : |halfDiff μ (sphereNormal u) (sphereOffset u)| < μ.real univ) :
    Straddles μ.support u := by
  have hparam : sphereNormal u ≠ 0 ∨ sphereOffset u ≠ 0 := by
    by_cases hz : sphereNormal u = 0
    · exact Or.inr (sphereOffset_ne_zero_of_sphereNormal_eq_zero hz)
    · exact Or.inl hz
  have hsum := measure_upperHalf_add_lowerHalf hμ hparam
  have hlow := neg_abs_le (halfDiff μ (sphereNormal u) (sphereOffset u))
  have hhigh := le_abs_self (halfDiff μ (sphereNormal u) (sphereOffset u))
  have hup : 0 < μ.real (upperHalf (sphereNormal u) (sphereOffset u)) := by
    dsimp [halfDiff] at hlow hhigh h
    linarith
  have hlo : 0 < μ.real (lowerHalf (sphereNormal u) (sphereOffset u)) := by
    dsimp [halfDiff] at hlow hhigh h
    linarith
  have hup' : 0 < μ (upperHalf (sphereNormal u) (sphereOffset u)) := by
    by_contra hzero
    have hz := le_antisymm (le_of_not_gt hzero) zero_le
    simp [Measure.real, hz] at hup
  have hlo' : 0 < μ (lowerHalf (sphereNormal u) (sphereOffset u)) := by
    by_contra hzero
    have hz := le_antisymm (le_of_not_gt hzero) zero_le
    simp [Measure.real, hz] at hlo
  obtain ⟨a, ha, haS⟩ := μ.nonempty_inter_support_of_pos hlo'
  obtain ⟨b, hb, hbS⟩ := μ.nonempty_inter_support_of_pos hup'
  exact ⟨a, haS, b, hbS, ha, hb⟩

/-- The separation hypothesis for convex hulls of supports in Corollary 5.4. -/
def SeparatedConvexSupports {d : ℕ}
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ∃ i,
    Disjoint {y | inner ℝ y z = inner ℝ x z} (convexHull ℝ (μ i).support)

/-- The sphere parameters cutting every support stay uniformly away from hyperplanes
through the separating point. -/
theorem exists_separation_margin {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x) :
    ∃ δ > 0, ∀ u : Sphere d, (∀ i, Straddles (μ i).support u) →
      δ ≤ |inner ℝ x (sphereNormal u) - sphereOffset u| := by
  let C : Set (Sphere d) := {u | ∀ i, Straddles (μ i).support u}
  have hK : ∀ i, IsCompact (μ i).support := fun i =>
    Metric.isCompact_iff_isClosed_bounded.2 ⟨(μ i).isClosed_support, hbounded i⟩
  have hC : IsCompact C := by
    have heq : C = ⋂ i, {u | Straddles (μ i).support u} := by ext u; simp [C]
    rw [heq]
    exact (isClosed_iInter fun i => (isCompact_straddles (hK i)).isClosed).isCompact
  let D : Sphere d → ℝ := fun u => inner ℝ x (sphereNormal u) - sphereOffset u
  have hD : Continuous D := (continuous_const.inner continuous_sphereNormal).sub
    continuous_sphereOffset
  have hne : ∀ u ∈ C, D u ≠ 0 := by
    intro u hu heq
    have hz : sphereNormal u ≠ 0 := by
      intro hz
      obtain ⟨a, -, b, -, hlow, hhigh⟩ := hu ⟨0, hd⟩
      have hb := sphereOffset_ne_zero_of_sphereNormal_eq_zero hz
      rw [hz, inner_zero_right] at hlow hhigh
      exact hb (le_antisymm hhigh hlow)
    obtain ⟨i, hi⟩ := hsep (sphereNormal u) hz
    obtain ⟨y, hy, hplane⟩ := (hu i).exists_mem_convexHull
    have hoff : inner ℝ x (sphereNormal u) = sphereOffset u := sub_eq_zero.1 heq
    exact Set.disjoint_left.1 hi (hplane.trans hoff.symm) hy
  by_cases hc : C.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hC.exists_isMinOn hc hD.abs.continuousOn
    exact ⟨|D u₀|, abs_pos.2 (hne u₀ hu₀), fun u hu => hmin hu⟩
  · exact ⟨1, zero_lt_one, fun u hu => False.elim (hc ⟨u, hu⟩)⟩

/-- Truncation of a real number to the interval `[-1, 1]`. -/
def signedClamp (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem continuous_signedClamp : Continuous signedClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_signedClamp_le (t : ℝ) : |signedClamp t| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem signedClamp_neg (t : ℝ) : signedClamp (-t) = -signedClamp t := by
  by_cases h₁ : 1 ≤ t
  · have h₂ : -t ≤ -1 := by linarith
    unfold signedClamp
    rw [min_eq_left h₁, min_eq_right (show -t ≤ 1 by linarith), max_eq_left h₂]
    norm_num
  · by_cases h₂ : t ≤ -1
    · have h₃ : 1 ≤ -t := by linarith
      unfold signedClamp
      rw [min_eq_left h₃, min_eq_right (show t ≤ 1 by linarith), max_eq_left h₂]
      norm_num
    · have ht : -1 ≤ t := (lt_of_not_ge h₂).le
      have ht' : t ≤ 1 := (lt_of_not_ge h₁).le
      have hn : -1 ≤ -t := by linarith
      have hn' : -t ≤ 1 := by linarith
      simp [signedClamp, min_eq_right ht', min_eq_right hn', max_eq_right ht,
        max_eq_right hn]

theorem abs_signedClamp_eq_one {t : ℝ} (h : 1 ≤ |t|) : |signedClamp t| = 1 := by
  rcases le_abs'.1 h with h | h
  · unfold signedClamp
    rw [min_eq_right (show t ≤ 1 by linarith), max_eq_left h]
    norm_num
  · unfold signedClamp
    rw [min_eq_left h]
    norm_num

/-- Prescribed positive half-space differences below the respective total masses,
under separation of the convex supports. This is the normalized conclusion used in
Corollary 5.4 of arXiv:2309.14539. -/
theorem exists_positive_halfDiff {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hctotal : ∀ i, c i < (μ i).real univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, halfDiff (μ i) z b = c i := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_separation_margin hd μ hbounded x hsep
  let D : Sphere d → ℝ := fun u => inner ℝ x (sphereNormal u) - sphereOffset u
  let aux : Sphere d → ℝ := fun u => signedClamp (D u / δ)
  have hD : Continuous D := (continuous_const.inner continuous_sphereNormal).sub
    continuous_sphereOffset
  have haux : Continuous aux := continuous_signedClamp.comp (hD.div_const δ)
  have hDodd : ∀ u : Sphere d, D (-u) = -D u := by
    intro u
    dsimp [D]
    simp only [sphereNormal_neg, inner_neg_right]
    ring
  have hauxodd : ∀ u : Sphere d, aux (-u) = -aux u := by
    intro u
    dsimp [aux]
    rw [hDodd, neg_div, signedClamp_neg]
  let f : C(Sphere d, Fin d → ℝ) :=
    ⟨fun u i => halfDiff (μ i) (sphereNormal u) (sphereOffset u) / c i - aux u,
      continuous_pi fun i => ((continuous_halfDiff (hμ i)).div_const (c i)).sub haux⟩
  obtain ⟨u, hu⟩ := theorem_2_1_a f (fun u => by
    ext i
    simp only [f, ContinuousMap.coe_mk, sphereNormal_neg, sphereOffset_neg,
      halfDiff_neg, hauxodd, neg_div, Pi.neg_apply]
    ring)
  have hdiff : ∀ i, halfDiff (μ i) (sphereNormal u) (sphereOffset u) = c i * aux u := by
    intro i
    have hi : halfDiff (μ i) (sphereNormal u) (sphereOffset u) / c i - aux u = 0 :=
      congrFun hu i
    have h := (div_eq_iff (hc i).ne').1 (sub_eq_zero.1 hi)
    simpa [mul_comm] using h
  have hstraddle : ∀ i, Straddles (μ i).support u := by
    intro i
    apply straddles_support_of_abs_halfDiff_lt (hμ i) u
    rw [hdiff i, abs_mul, abs_of_pos (hc i)]
    have ha := abs_signedClamp_le (D u / δ)
    change |aux u| ≤ 1 at ha
    calc
      c i * |aux u| ≤ c i * 1 := mul_le_mul_of_nonneg_left ha (hc i).le
      _ < (μ i).real univ := by simpa using hctotal i
  have hz : sphereNormal u ≠ 0 := by
    intro hz
    obtain ⟨a, -, b, -, hlow, hhigh⟩ := hstraddle ⟨0, hd⟩
    have hb := sphereOffset_ne_zero_of_sphereNormal_eq_zero hz
    rw [hz, inner_zero_right] at hlow hhigh
    exact hb (le_antisymm hhigh hlow)
  have hlarge : 1 ≤ |D u / δ| := by
    rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
    exact hmargin u hstraddle
  have hunit : |aux u| = 1 := abs_signedClamp_eq_one hlarge
  rcases le_total 0 (aux u) with hsign | hsign
  · rw [abs_of_nonneg hsign] at hunit
    refine ⟨sphereNormal u, hz, sphereOffset u, fun i => ?_⟩
    simpa [hunit] using hdiff i
  · rw [abs_of_nonpos hsign] at hunit
    have hneg : aux u = -1 := by linarith
    refine ⟨-sphereNormal u, neg_ne_zero.2 hz, -sphereOffset u, fun i => ?_⟩
    rw [halfDiff_neg, hdiff i, hneg]
    ring

/-- Corollary 5.4 of arXiv:2309.14539 for prescribed fractions strictly above one half,
positive total masses, and separation of the convex hulls of the supports. -/
theorem corollary_5_4_above {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hpositive : ∀ i, 0 < (μ i).real univ)
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x)
    (α : Fin d → ℝ) (hα : ∀ i, 1 / 2 < α i ∧ α i < 1) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = α i * (μ i).real univ := by
  let c : Fin d → ℝ := fun i => (2 * α i - 1) * (μ i).real univ
  have hc : ∀ i, 0 < c i := fun i =>
    mul_pos (by linarith [(hα i).1]) (hpositive i)
  have hctotal : ∀ i, c i < (μ i).real univ := by
    intro i
    have hi : 2 * α i - 1 < 1 := by linarith [(hα i).2]
    simpa [c] using mul_lt_mul_of_pos_right hi (hpositive i)
  obtain ⟨z, hz, b, hb⟩ := exists_positive_halfDiff hd μ hμ hbounded x hsep c hc hctotal
  refine ⟨z, hz, b, fun i => ?_⟩
  have hsum := measure_upperHalf_add_lowerHalf (hμ i) (b := b) (Or.inl hz)
  have hi := hb i
  dsimp [halfDiff, c] at hi
  nlinarith

/-- The finite-measure form of the ham sandwich theorem used for the half-mass case of
Corollary 5.4 of arXiv:2309.14539. -/
theorem bisect_finite_measures {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hpositive : ∀ i, 0 < (μ i).real univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = (μ i).real univ / 2 := by
  let f : C(Sphere d, Fin d → ℝ) :=
    ⟨fun u i => halfDiff (μ i) (sphereNormal u) (sphereOffset u),
      continuous_pi fun i => continuous_halfDiff (hμ i)⟩
  obtain ⟨u, hu⟩ := theorem_2_1_a f (fun u => by ext i; simp [f])
  have hzero : ∀ i, halfDiff (μ i) (sphereNormal u) (sphereOffset u) = 0 :=
    fun i => congrFun hu i
  have hz : sphereNormal u ≠ 0 := by
    intro hz
    have hb := sphereOffset_ne_zero_of_sphereNormal_eq_zero hz
    have hi := hzero ⟨0, hd⟩
    rw [hz] at hi
    rcases hb.lt_or_gt with hb | hb
    · rw [halfDiff_zero_of_neg _ hb] at hi
      exact (hpositive ⟨0, hd⟩).ne' hi
    · rw [halfDiff_zero_of_pos _ hb] at hi
      have := hpositive ⟨0, hd⟩
      linarith
  refine ⟨sphereNormal u, hz, sphereOffset u, fun i => ?_⟩
  have hsum := measure_upperHalf_add_lowerHalf (hμ i) (b := sphereOffset u) (Or.inl hz)
  have hi := hzero i
  dsimp [halfDiff] at hi
  linarith

/-- Corollary 5.4 of arXiv:2309.14539 for positive total masses and separation of the
convex hulls of the supports. The fractions are all strictly above one half, all
strictly below one half, or all equal to one half. -/
theorem corollary_5_4 {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hpositive : ∀ i, 0 < (μ i).real univ)
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x)
    (α : Fin d → ℝ)
    (hα : (∀ i, 1 / 2 < α i ∧ α i < 1) ∨
      (∀ i, 0 < α i ∧ α i < 1 / 2) ∨ (∀ i, α i = 1 / 2)) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = α i * (μ i).real univ := by
  rcases hα with hα | hα | hα
  · exact corollary_5_4_above hd μ hμ hpositive hbounded x hsep α hα
  · obtain ⟨z, hz, b, hb⟩ := corollary_5_4_above hd μ hμ hpositive hbounded x hsep
      (fun i => 1 - α i) (fun i => by constructor <;> linarith [(hα i).1, (hα i).2])
    refine ⟨-z, neg_ne_zero.2 hz, -b, fun i => ?_⟩
    rw [upperHalf_neg]
    have hsum := measure_upperHalf_add_lowerHalf (hμ i) (b := b) (Or.inl hz)
    have hi := hb i
    nlinarith
  · obtain ⟨z, hz, b, hb⟩ := bisect_finite_measures hd μ hμ hpositive
    refine ⟨z, hz, b, fun i => ?_⟩
    rw [hα i, hb i]
    ring

end ColorfulBU
