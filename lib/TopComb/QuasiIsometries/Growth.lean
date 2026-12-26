module

public import TopComb.QuasiIsometries.SvarcMilnor
public import TopComb.QuasiIsometries.SeparatedNets
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Growth and quasi-isometries

The growth of balls on a large scale does not change under quasi-isometries. For metric spaces this
is stated with the packing numbers of balls (Mathlib's `Metric.packingNumber`), for finitely
generated groups with the number of elements of bounded word length.

* In a normed space of dimension `d` the packing number at scale `ε` of a ball of radius `r` lies
  between `(r / ε) ^ d` and `(1 + 2 * r / ε) ^ d`, and the number of points of a separated net in
  the ball of radius `R` lies between two positive multiples of `R ^ d` for large `R`.
* If a finitely generated group `G` has a quasi-isometric embedding into a finitely generated group
  `H`, then the growth function of `G` is at most a multiple of the growth function of `H` at
  `K * n + K`. In particular polynomial growth of degree at most `d` does not depend on the
  generators and is invariant under quasi-isometries.
* A finitely generated group that has a quasi-isometric embedding into a normed space of dimension
  `d` has polynomial growth of degree at most `d`.

The argument by counting is Example 8.3.6 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).

## Main results

* `Metric.IsQuasiIsometricEmbedding.packingNumber_closedBall_le`
* `div_pow_le_packingNumber_closedBall`, `IsSeparatedNet.exists_ncard_inter_closedBall_bounds`
* `wordGrowth`, `HasPolynomialGrowthLE`
* `Metric.IsQuasiIsometricEmbedding.exists_wordGrowth_le`, `HasPolynomialGrowthLE.of_embedding`
* `hasPolynomialGrowthLE_of_embedding_normedSpace`
-/

@[expose] public section

open Set Metric Group MeasureTheory Module
open scoped ENNReal NNReal Pointwise

namespace TopComb.QuasiIsometries

/-! ### Packing numbers of balls -/

section Packing

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y}

/-- **Quasi-isometric embeddings do not decrease the growth of balls**, up to a change of the scale
and an affine change of the radius: if `L * (ε + C) ≤ ε'`, then the packing number at scale `ε'` of
the ball of radius `r` about `x` is at most the packing number at scale `ε` of the ball of radius `L
* r + C` about `f x`. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.packingNumber_closedBall_le
    (hf : IsQuasiIsometricEmbedding L C f) {ε ε' : ℝ≥0} (h : L * (ε + C) ≤ ε') (x : X) (r : ℝ) :
    packingNumber ε' (closedBall x r) ≤ packingNumber ε (closedBall (f x) (L * r + C)) := by
  refine iSup₂_le fun T hT ↦ iSup_le fun hsep ↦ ?_
  have hL := hf.pos
  have hlt {a b : X} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : (ε : ℝ) < dist (f a) (f b) := by
    have h1 : (ε' : ℝ≥0∞) < edist a b := hsep ha hb hab
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    have h3 : (ε : ℝ) + C < L⁻¹ * dist a b := by
      rw [lt_inv_mul_iff₀ hL]
      exact h.trans_lt h2
    linarith [hf.le_dist a b]
  have hinj : InjOn f T := by
    intro a ha b hb hab
    by_contra hne
    have := hlt ha hb hne
    rw [hab, dist_self] at this
    exact this.not_ge ε.coe_nonneg
  rw [← hinj.encard_image]
  refine IsSeparated.encard_le_packingNumber ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    have h4 := mem_closedBall.1 (hT ha)
    rw [mem_closedBall]
    refine (hf.dist_le a x).trans ?_
    gcongr
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h5 := hlt ha hb fun h ↦ hab (h ▸ rfl)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (ε.coe_nonneg.trans_lt h5)).2 h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a ball of radius `r` in a normed space of dimension `d` is covered by balls of radius `ε`
about the points of a finite set, then the set has at least `(r / ε) ^ d` points. -/
theorem div_pow_le_card_of_closedBall_subset {x : E} {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    {t : Finset E}
    (h : closedBall x r ⊆ ⋃ y ∈ t, closedBall y ε) : (r / ε) ^ finrank ℝ E ≤ t.card := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have h1 : μ (closedBall x r) ≤ ∑ y ∈ t, μ (closedBall y ε) :=
    (measure_mono h).trans (measure_biUnion_finset_le _ _)
  simp only [μ, Measure.addHaar_closedBall _ _ hr, Measure.addHaar_closedBall _ _ hε.le,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
  have h0 : (Measure.addHaar (ball (0 : E) 1)) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have htop : (Measure.addHaar (ball (0 : E) 1)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.mul_le_mul_iff_left h0 htop, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h1

/-- In a normed space of dimension `d` the packing number at scale `ε > 0` of a ball of radius `r`
is at least `(r / ε) ^ d`. The upper bound `(1 + 2 * r / ε) ^ d` is
`TauCeti.packingNumber_le_of_subset_closedBall`. -/
theorem div_pow_le_packingNumber_closedBall (x : E) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0} (hε : 0 < ε) :
    ENNReal.ofReal ((r / ε) ^ finrank ℝ E) ≤ (packingNumber ε (closedBall x r) : ℝ≥0∞) := by
  by_cases htop : packingNumber ε (closedBall x r) = ⊤
  · simp [htop]
  have hcov := isCover_iff_subset_iUnion_closedBall.1 (isCover_maximalSeparatedSet htop)
  have hcard := encard_maximalSeparatedSet htop
  have hfin : (maximalSeparatedSet ε (closedBall x r)).Finite := by
    rw [← encard_ne_top_iff, hcard]
    exact htop
  rw [← hcard, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal
    (div_pow_le_card_of_closedBall_subset hr (NNReal.coe_pos.2 hε) (by simpa using hcov))

/-- **The number of points of a separated net in large balls** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Example 8.3.6): if `S` is a separated net in a normed space of
dimension `d`, then there are positive constants with `c * R ^ d ≤ N(R) ≤ C * R ^ d` for all large
`R`, where `N(R)` is the number of points of `S` in the ball of radius `R` about `0`. -/
theorem IsSeparatedNet.exists_ncard_inter_closedBall_bounds {S : Set E} (hS : IsSeparatedNet S) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ R ≥ R₀, (S ∩ closedBall 0 R).Finite ∧
      c * R ^ finrank ℝ E ≤ ((S ∩ closedBall 0 R).ncard : ℝ) ∧
        ((S ∩ closedBall 0 R).ncard : ℝ) ≤ C * R ^ finrank ℝ E := by
  obtain ⟨ε, ρ, hε, hsep, hcov⟩ := isSeparatedNet_iff_exists_isSeparated.1 hS
  have hε' : (0 : ℝ) < ε := hε
  have hfin (R : ℝ) (hR : 0 ≤ R) : (S ∩ closedBall 0 R).Finite := by
    rw [← encard_ne_top_iff]
    refine ne_top_of_le_ne_top ?_
      ((hsep.subset inter_subset_left).encard_le_packingNumber inter_subset_right)
    refine ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top (ENNReal.pow_ne_top ?_)
      (TauCeti.packingNumber_le_of_subset_closedBall (r := R.toNNReal) hε.ne'
        (by rw [Real.coe_toNNReal _ hR])))
    simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, hε.ne']
  refine ⟨(1 / (2 * (ρ + 1))) ^ finrank ℝ E, (1 + 2 / ε) ^ finrank ℝ E, 2 * ρ + 1, by positivity,
    by positivity, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by have := ρ.coe_nonneg; linarith
  have hf := hfin R (by linarith)
  refine ⟨hf, ?_, ?_⟩
  · rw [← mul_pow]
    have h1 : closedBall (0 : E) (R - ρ) ⊆ ⋃ y ∈ hf.toFinset, closedBall y ((ρ : ℝ) + 1) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ :=
        mem_iUnion₂.1 (isCover_iff_subset_iUnion_closedBall.1 hcov (mem_univ x))
      rw [mem_closedBall] at hx hxy
      refine mem_iUnion₂.2 ⟨y, by
        rw [Finite.mem_toFinset]
        exact ⟨hy, by rw [mem_closedBall]; linarith [dist_triangle_left y 0 x]⟩, ?_⟩
      rw [mem_closedBall]
      linarith
    have h2 := div_pow_le_card_of_closedBall_subset (by linarith [ρ.coe_nonneg]) (by positivity) h1
    rw [ncard_eq_toFinset_card _ hf]
    refine le_trans ?_ h2
    gcongr
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ρ.coe_nonneg]
  · rw [← mul_pow, ncard_eq_toFinset_card _ hf]
    refine (TauCeti.card_le_of_isSeparated_of_subset_closedBall (r := R.toNNReal) hε.ne' (x := 0)
      (by simpa using hsep.subset inter_subset_left) (by simp [Real.coe_toNNReal _
        (zero_le_one.trans hR1)])).trans ?_
    rw [Real.coe_toNNReal _ (zero_le_one.trans hR1)]
    gcongr
    have : 1 + 2 * R / ε ≤ R + 2 * R / ε := by linarith
    refine this.trans (le_of_eq (by ring))

end Packing

/-- An exponential function grows faster than a polynomial. -/
theorem exists_mul_pow_lt_pow (K : ℝ) (d : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ n : ℕ, K * (n + 1 : ℝ) ^ d < a ^ n := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt d ha).comp
    (Filter.tendsto_add_atTop_nat 1)).const_mul (|K| * a)
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have ha0 : 0 < a := one_pos.trans ha
  simp only [Function.comp, Nat.cast_add, Nat.cast_one] at hn
  rw [← mul_div_assoc, div_lt_one (by positivity), pow_succ, mul_right_comm] at hn
  have h1 := lt_of_mul_lt_mul_right hn ha0.le
  refine lt_of_le_of_lt ?_ h1
  gcongr
  exact le_abs_self K

/-! ### Growth functions of groups -/

section Groups

variable {G H : Type*} [Group G] [Group H]

/-- The **growth function** of a group with a generating set `S`: the number of elements of word
length at most `n`. -/
noncomputable def wordGrowth (S : Set G) (n : ℕ) : ℕ := {g : G | wordLength S g ≤ n}.ncard

/-- The growth function is at most a multiple of `(n + 1) ^ d`. -/
def HasPolynomialGrowthLE (S : Set G) (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, wordGrowth S n ≤ K * (n + 1) ^ d

variable {S : Set G} {T : Set H}

theorem wordGrowth_mono (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) : Monotone (wordGrowth S) :=
  fun _ _ h ↦ ncard_le_ncard (fun _ hg ↦ le_trans hg h) (finite_setOf_wordLength_le hS' hS _)

theorem one_le_wordGrowth (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) (n : ℕ) :
    1 ≤ wordGrowth S n :=
  (ncard_pos (finite_setOf_wordLength_le hS' hS _)).2 ⟨1, by simp⟩

variable [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)]

theorem finite_closedBall_withWordDist (hS : S.Finite) (x : WithWordDist S) (r : ℝ) :
    (closedBall x r).Finite := by
  have h : closedBall x r ⊆ (fun g ↦ .ofGroup (x.toGroup * g)) ''
    {g : G | wordLength S g ≤ ⌊r⌋₊} := by
    intro y hy
    rw [mem_closedBall', dist_withWordDist, wordDist_def] at hy
    exact ⟨x.toGroup⁻¹ * y.toGroup, Nat.le_floor hy, by simp⟩
  exact ((finite_setOf_wordLength_le Fact.out hS _).image _).subset h

/-- The balls in a word metric have as many elements as the growth function says. -/
theorem ncard_closedBall_withWordDist (x : WithWordDist S) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x r).ncard = wordGrowth S ⌊r⌋₊ := by
  have h : closedBall x r = (fun g ↦ .ofGroup (x.toGroup * g)) ''
    {g : G | wordLength S g ≤ ⌊r⌋₊} := by
    ext y
    rw [mem_closedBall', dist_withWordDist, wordDist_def, ← Nat.le_floor_iff hr]
    constructor
    · exact fun hy ↦ ⟨x.toGroup⁻¹ * y.toGroup, hy, by simp⟩
    · rintro ⟨g, hg, rfl⟩
      simpa using hg
  rw [h, ncard_image_of_injective, wordGrowth]
  intro a b hab
  simpa using hab

/-- **Growth of a group and coverings of the target**: let `f` be an `(L, C)`-quasi-isometric
embedding of a finitely generated group with a word metric into a space `Y`. If the ball of radius
`L * n + C` about `f 1` is covered by `N` balls of radius `ρ`, then the group has at most `β * N`
elements of word length at most `n`, where `β` is the number of elements of word length at most
`L * (2 * ρ + C)`. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.wordGrowth_le_mul_card {Y : Type*}
    [PseudoMetricSpace Y]
    (hS : S.Finite) {L C : ℝ} {f : WithWordDist S → Y} (hf : IsQuasiIsometricEmbedding L C f)
    {n : ℕ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : Finset Y}
    (ht : closedBall (f (.ofGroup 1)) (L * n + C) ⊆ ⋃ y ∈ t, closedBall y ρ) :
    wordGrowth S n ≤ wordGrowth S ⌊L * (2 * ρ + C)⌋₊ * t.card := by
  classical
  have hL := hf.pos
  have hC := hf.nonneg
  have hfin := finite_closedBall_withWordDist hS (.ofGroup 1) (n : ℝ)
  have h0 : wordGrowth S n = hfin.toFinset.card := by
    rw [← ncard_eq_toFinset_card _ hfin, ncard_closedBall_withWordDist _ n.cast_nonneg,
      Nat.floor_natCast]
  have h1 (x : WithWordDist S) : ∃ y : Y, x ∈ hfin.toFinset → y ∈ t ∧ dist (f x) y ≤ ρ := by
    by_cases hx : x ∈ hfin.toFinset
    · rw [Finite.mem_toFinset, mem_closedBall] at hx
      have h2 : f x ∈ closedBall (f (.ofGroup 1)) (L * n + C) := by
        rw [mem_closedBall]
        refine (hf.dist_le _ _).trans ?_
        gcongr
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht h2)
      exact ⟨y, fun _ ↦ ⟨hy, hxy⟩⟩
    · exact ⟨f x, fun h ↦ (hx h).elim⟩
  choose c hc using h1
  rw [h0]
  refine Finset.card_le_mul_card_image_of_maps_to (f := c) (fun x hx ↦ (hc x hx).1) _ fun y _ ↦ ?_
  rcases (hfin.toFinset.filter fun x ↦ c x = y).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]; simp
  rw [← ncard_closedBall_withWordDist a (by positivity), ← ncard_coe_finset]
  refine ncard_le_ncard (fun b hb ↦ ?_) (finite_closedBall_withWordDist hS _ _)
  rw [Finset.mem_filter] at ha
  rw [Finset.mem_coe, Finset.mem_filter] at hb
  have h3 := (hc a ha.1).2
  have h4 := (hc b hb.1).2
  rw [ha.2] at h3
  rw [hb.2] at h4
  have h5 := hf.le_dist b a
  have h6 : L⁻¹ * dist b a ≤ 2 * ρ + C := by linarith [dist_triangle_right (f b) (f a) y]
  rwa [inv_mul_le_iff₀ hL] at h6

/-- **Quasi-isometry invariance of growth**: if a finitely generated group `G` has a quasi-isometric
embedding into a finitely generated group `H`, then the growth function of `G` at `n` is at most `K`
times the growth function of `H` at `K * n + K`, with a constant `K`. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.exists_wordGrowth_le (hS : S.Finite) (hT : T.Finite)
    {L C : ℝ} {f : WithWordDist S → WithWordDist T} (hf : IsQuasiIsometricEmbedding L C f) :
    ∃ K : ℕ, ∀ n : ℕ, wordGrowth S n ≤ K * wordGrowth T (K * n + K) := by
  have hL := hf.pos
  have hC := hf.nonneg
  refine ⟨max (wordGrowth S ⌊L * (2 * 0 + C)⌋₊) (max ⌈L⌉₊ ⌈C⌉₊), fun n ↦ ?_⟩
  have hfin := finite_closedBall_withWordDist hT (f (.ofGroup 1)) (L * n + C)
  have h1 := hf.wordGrowth_le_mul_card hS (n := n) le_rfl (t := hfin.toFinset) (by
    intro y hy
    exact mem_iUnion₂.2 ⟨y, by simpa using hy, by simp⟩)
  rw [← ncard_eq_toFinset_card _ hfin, ncard_closedBall_withWordDist _ (by positivity)] at h1
  refine h1.trans (Nat.mul_le_mul (le_max_left _ _) (wordGrowth_mono hT Fact.out ?_))
  set K := max (wordGrowth S ⌊L * (2 * 0 + C)⌋₊) (max ⌈L⌉₊ ⌈C⌉₊)
  have h2 : L ≤ K := (Nat.le_ceil L).trans
    (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have h3 : C ≤ K := (Nat.le_ceil C).trans
    (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine Nat.floor_le_of_le ?_
  push_cast
  gcongr

/-- A finitely generated group that has a quasi-isometric embedding into a finitely generated group
of polynomial growth of degree at most `d` has polynomial growth of degree at most `d`. -/
theorem HasPolynomialGrowthLE.of_embedding (hS : S.Finite) (hT : T.Finite) {d : ℕ}
    (h : HasPolynomialGrowthLE T d) {L C : ℝ} {f : WithWordDist S → WithWordDist T}
    (hf : IsQuasiIsometricEmbedding L C f) : HasPolynomialGrowthLE S d := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨M, hM⟩ := hf.exists_wordGrowth_le hS hT
  refine ⟨M * (K * (M + 1) ^ d), fun n ↦ (hM n).trans ?_⟩
  calc M * wordGrowth T (M * n + M) ≤ M * (K * (M * n + M + 1) ^ d) := by gcongr; exact hK _
    _ ≤ M * (K * ((M + 1) * (n + 1)) ^ d) := by gcongr; nlinarith
    _ = M * (K * (M + 1) ^ d) * (n + 1) ^ d := by rw [mul_pow]; ring

/-- Polynomial growth of degree at most `d` is invariant under quasi-isometries. -/
theorem hasPolynomialGrowthLE_iff_of_isQuasiIsometric (hS : S.Finite) (hT : T.Finite) {d : ℕ}
    (h : IsQuasiIsometric (WithWordDist S) (WithWordDist T)) :
    HasPolynomialGrowthLE S d ↔ HasPolynomialGrowthLE T d := by
  obtain ⟨_, _, f, hf⟩ := h
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact ⟨fun h ↦ h.of_embedding hT hS hg.1, fun h ↦ h.of_embedding hS hT hf.1⟩

omit [Fact (Subgroup.closure S = ⊤)] in
/-- Polynomial growth of degree at most `d` does not depend on the finite generating set. -/
theorem hasPolynomialGrowthLE_iff_of_closure_eq_top {S' : Set G} (hS : S.Finite) (hS' : S'.Finite)
    (h : Subgroup.closure S = ⊤) (h' : Subgroup.closure S' = ⊤) {d : ℕ} :
    HasPolynomialGrowthLE S d ↔ HasPolynomialGrowthLE S' d :=
  have := Fact.mk h
  have := Fact.mk h'
  hasPolynomialGrowthLE_iff_of_isQuasiIsometric hS hS' (isQuasiIsometric_withWordDist hS hS')

/-- **A finitely generated group with a quasi-isometric embedding into a normed space of dimension
`d` has polynomial growth of degree at most `d`.** -/
theorem hasPolynomialGrowthLE_of_embedding_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hS : S.Finite) {L C : ℝ} {f : WithWordDist S → E}
    (hf : IsQuasiIsometricEmbedding L C f) : HasPolynomialGrowthLE S (finrank ℝ E) := by
  have hL := hf.pos
  have hC := hf.nonneg
  set d := finrank ℝ E
  set β := wordGrowth S ⌊L * (2 * 1 + C)⌋₊
  refine ⟨β * ⌈(1 + 2 * (L + C)) ^ d⌉₊, fun n ↦ ?_⟩
  obtain ⟨t, -, hcov, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (E := E)
    (ε := 1) (r := (L * n + C).toNNReal) (A := closedBall (f (.ofGroup 1)) (L * n + C)) one_ne_zero
    (x := f (.ofGroup 1)) (by rw [Real.coe_toNNReal _ (by positivity)])
  have h1 := hf.wordGrowth_le_mul_card hS (n := n) zero_le_one
    (by simpa using isCover_iff_subset_iUnion_closedBall.1 hcov)
  rw [Real.coe_toNNReal _ (by positivity)] at hcard
  have h2 : (t.card : ℝ) ≤ ⌈(1 + 2 * (L + C)) ^ d⌉₊ * (n + 1 : ℝ) ^ d := by
    refine hcard.trans ?_
    calc (1 + 2 * (L * n + C) / ((1 : ℝ≥0) : ℝ)) ^ d ≤ ((1 + 2 * (L + C)) * (n + 1)) ^ d := by
          gcongr
          rw [NNReal.coe_one, div_one]
          have : 0 ≤ C * n := by positivity
          have : (0 : ℝ) ≤ n := n.cast_nonneg
          nlinarith
      _ = (1 + 2 * (L + C)) ^ d * (n + 1 : ℝ) ^ d := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have h3 : t.card ≤ ⌈(1 + 2 * (L + C)) ^ d⌉₊ * (n + 1) ^ d := by exact_mod_cast h2
  calc wordGrowth S n ≤ β * t.card := h1
    _ ≤ β * (⌈(1 + 2 * (L + C)) ^ d⌉₊ * (n + 1) ^ d) := by gcongr
    _ = _ := by ring

omit [Fact (Subgroup.closure S = ⊤)] in
/-- A group with at least `2 ^ n` elements of word length at most `n`, for all `n`, does not have
polynomial growth. -/
theorem not_hasPolynomialGrowthLE_of_two_pow_le (h : ∀ n, 2 ^ n ≤ wordGrowth S n) (d : ℕ) :
    ¬ HasPolynomialGrowthLE S d := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_pow K d one_lt_two
  have h1 := (h n).trans (hK n)
  exact absurd (by exact_mod_cast h1 : (2 : ℝ) ^ n ≤ K * (n + 1) ^ d) hn.not_ge

end Groups

end TopComb.QuasiIsometries
