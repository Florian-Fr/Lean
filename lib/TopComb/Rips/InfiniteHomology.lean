module

public import TopComb.Homology.IsolatedEdges
public import TopComb.MetricThickening.Complex
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Cardinality

/-!
# Vietoris–Rips complexes with infinite-dimensional homology

The persistent homology of the Vietoris–Rips filtration of a compact metric space is tame, but the
homology groups at individual scales can be large.

* `TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe`: for `0 < α ≤ β` there is a
  compact metric space `X` such that for every scale `a ∈ [α, β]` the first homology group of the
  complex of finite sets of diameter at most `a` has at least the dimension of the continuum.
* `TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt`: for `a > 0` there is a
  totally bounded metric space such that the first homology group of the complex of finite sets of
  diameter less than `a` is infinite-dimensional.

These are results of Section 5.2 of F. Chazal, V. de Silva, S. Oudot, *Persistence stability for
geometric complexes*, Geom. Dedicata 173 (2014), 193–214, arXiv:1207.3885. The spaces are subsets of
`ℝ³` and `ℝ²` with the norm `ℓ¹`. The first example follows the paper; the second one is similar to
the example of the paper, which uses the Euclidean norm. -/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex

namespace TopComb

/-- The space `ℝ³` with the norm `ℓ¹`. -/
abbrev L1Space3 := PiLp 1 fun _ : Fin 3 ↦ ℝ

/-- The plane with the norm `ℓ¹`. -/
abbrev L1Space2 := PiLp 1 fun _ : Fin 2 ↦ ℝ

private theorem dist_three (x y z x' y' z' : ℝ) :
    dist (WithLp.toLp 1 ![x, y, z] : L1Space3) (WithLp.toLp 1 ![x', y', z']) =
      |x - x'| + |y - y'| + |z - z'| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  simp [Real.dist_eq]

private theorem dist_two (x y x' y' : ℝ) :
    dist (WithLp.toLp 1 ![x, y] : L1Space2) (WithLp.toLp 1 ![x', y']) = |x - x'| + |y - y'| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
  simp [Real.dist_eq]

section Closed

/-- Two rectangles in `ℝ³`, one in the plane `y = 0` and one in the plane `x = 2 y`. -/
private def rectangles (α β : ℝ) : Set L1Space3 :=
  (fun p : ℝ × ℝ ↦ WithLp.toLp 1 ![2 * p.1, 0, p.2]) '' (Icc α β ×ˢ Icc 0 α) ∪
    (fun p : ℝ × ℝ ↦ WithLp.toLp 1 ![2 * p.1, p.1, p.2]) '' (Icc α β ×ˢ Icc 0 α)

private theorem isCompact_rectangles (α β : ℝ) : IsCompact (rectangles α β) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image ?_).union
    ((isCompact_Icc.prod isCompact_Icc).image ?_) <;>
  · refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> fun_prop

/-- For `0 < α ≤ β` there is a compact subset `X` of `ℝ³` with the metric `ℓ¹` such that for every
`a ∈ [α, β]` the first homology group of the Vietoris–Rips complex of `X` at the scale `a` has at
least the dimension of the continuum (Proposition 5.9 of arXiv:1207.3885 for the first homology
group). -/
theorem exists_isCompact_continuum_le_rank_homology_vietorisRipsLe {α β : ℝ} (hα : 0 < α) :
    ∃ X : Set L1Space3, IsCompact X ∧ ∀ a ∈ Icc α β, ∀ ha : 0 ≤ a, ∀ (k : Type) [Field k],
      Cardinal.continuum ≤ Module.rank k
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 1).obj
          (ModuleCat.of k k)).obj
          (TopCat.of (Realization (vietorisRipsLeComplex X ha)))) := by
  refine ⟨rectangles α β, isCompact_rectangles α β, fun a ha ha0 k _ ↦ ?_⟩
  have hJ : Cardinal.mk (Icc 0 α) = Cardinal.continuum := Cardinal.mk_Icc_real hα
  have : Infinite (Icc 0 α) := by
    rw [Cardinal.infinite_iff, hJ]
    exact Cardinal.aleph0_le_continuum
  rw [← hJ]
  let p (z : Icc 0 α) : rectangles α β :=
    ⟨WithLp.toLp 1 ![2 * a, 0, z], .inl ⟨(a, z), ⟨ha, z.2⟩, rfl⟩⟩
  let q (z : Icc 0 α) : rectangles α β :=
    ⟨WithLp.toLp 1 ![2 * a, a, z], .inr ⟨(a, z), ⟨ha, z.2⟩, rfl⟩⟩
  have hpz (z z' : Icc 0 α) : |(z : ℝ) - z'| ≤ a := by
    have h1 := z.2.1; have h2 := z.2.2; have h3 := z'.2.1; have h4 := z'.2.2; have h5 := ha.1
    rw [abs_le]; constructor <;> linarith
  have hpair {x y : rectangles α β} (h : dist x y ≤ a) :
      ∃ σ ∈ vietorisRipsLeComplex (rectangles α β) ha0, x ∈ σ ∧ y ∈ σ := by
    classical
    refine ⟨{x, y}, mem_vietorisRipsLeComplex.2 ⟨Finset.insert_nonempty _ _, fun u hu v hv ↦ ?_⟩,
      by simp, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · rwa [dist_self]
    · exact h
    · rwa [dist_comm]
    · rwa [dist_self]
  refine card_le_rank_homology_one_of_isolatedEdges k (p := p) (q := q) ?_ ?_ (fun z z' ↦ hpair ?_)
    (fun z z' ↦ hpair ?_) (fun z ↦ hpair ?_) ?_
  · intro z z' h
    have h' := congrArg (fun x : rectangles α β ↦ (x : L1Space3) 2) h
    exact Subtype.ext (by simpa [p] using h')
  · intro z z' h
    have h' := congrArg (fun x : rectangles α β ↦ (x : L1Space3) 1) h
    have : a = 0 := by simpa [p, q, eq_comm] using h'
    linarith [ha.1]
  · rw [Subtype.dist_eq, dist_three]
    simpa using hpz z z'
  · rw [Subtype.dist_eq, dist_three]
    simpa using hpz z z'
  · rw [Subtype.dist_eq, dist_three]
    simp [abs_of_nonneg ha0]
  · rintro z σ hσ hpσ hqσ ⟨x, hx⟩ hxσ
    have h1 := (mem_vietorisRipsLeComplex.1 hσ).2 _ hpσ _ hxσ
    have h2 := (mem_vietorisRipsLeComplex.1 hσ).2 _ hqσ _ hxσ
    rw [Subtype.dist_eq] at h1 h2
    rcases hx with ⟨⟨t, z'⟩, ⟨ht, hz'⟩, rfl⟩ | ⟨⟨t, z'⟩, ⟨ht, hz'⟩, rfl⟩
    · left
      dsimp only at h2 ⊢
      rw [dist_three, sub_zero, abs_of_nonneg ha0] at h2
      have h3 := abs_nonneg (2 * a - 2 * t)
      have h4 := abs_nonneg ((z : ℝ) - z')
      have h5 : 2 * a - 2 * t = 0 := abs_eq_zero.1 (by linarith)
      have h6 : (z : ℝ) - z' = 0 := abs_eq_zero.1 (by linarith)
      obtain rfl : t = a := by linarith
      obtain rfl : z' = z := by linarith
      rfl
    · right
      dsimp only at h1 ⊢
      rw [dist_three, zero_sub, abs_neg, abs_of_nonneg (hα.le.trans ht.1)] at h1
      have h3 := le_abs_self (2 * a - 2 * t)
      have h3' := neg_abs_le (2 * a - 2 * t)
      have h4 := abs_nonneg ((z : ℝ) - z')
      have h5 : |2 * a - 2 * t| = 0 := by
        rcases abs_cases (2 * a - 2 * t) with h | h <;> linarith [abs_nonneg (2 * a - 2 * t)]
      have h7 := abs_eq_zero.1 h5
      have h6 : (z : ℝ) - z' = 0 := abs_eq_zero.1 (by linarith)
      obtain rfl : t = a := by linarith
      obtain rfl : z' = z := by linarith
      rfl

end Closed

section Open

/-- The points `(a 2⁻ⁿ⁻¹, 0)`. -/
private def lowerPoint (a : ℝ) (n : ℕ) : L1Space2 := WithLp.toLp 1 ![a * (1 / 2) ^ (n + 1), 0]

/-- The points `(a 2⁻ⁿ⁻¹, a (1 - 2⁻ⁿ⁻²))`. -/
private def upperPoint (a : ℝ) (n : ℕ) : L1Space2 :=
  WithLp.toLp 1 ![a * (1 / 2) ^ (n + 1), a * (1 - (1 / 2) ^ (n + 1) / 2)]

private theorem half_pow_le {n m : ℕ} (h : n < m) :
    ((1 : ℝ) / 2) ^ (m + 1) ≤ (1 / 2) ^ (n + 1) / 2 := by
  calc ((1 : ℝ) / 2) ^ (m + 1) ≤ (1 / 2) ^ (n + 1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by ring

private theorem half_pow_mem (n : ℕ) :
    0 < ((1 : ℝ) / 2) ^ (n + 1) ∧ ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 / 2 :=
  ⟨by positivity, by
    calc ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _⟩

private theorem dist_lower_upper {a : ℝ} (ha : 0 < a) {n m : ℕ} (h : n ≠ m) :
    a ≤ dist (lowerPoint a n) (upperPoint a m) := by
  have h1 := half_pow_mem m
  have h2 : (1 / 2 : ℝ) ^ (m + 1) / 2 ≤ |(1 / 2 : ℝ) ^ (n + 1) - (1 / 2) ^ (m + 1)| := by
    rcases lt_or_gt_of_ne h with h | h
    · have := half_pow_le h
      exact le_trans (by linarith) (le_abs_self _)
    · have := half_pow_le h
      exact le_trans (by linarith) (neg_le_abs _)
  rw [lowerPoint, upperPoint, dist_two, ← mul_sub, zero_sub, abs_neg, abs_mul, abs_of_pos ha,
    abs_of_nonneg (mul_nonneg ha.le (by linarith))]
  nlinarith

/-- For every `a > 0` there is a totally bounded subset `X` of the plane with the metric `ℓ¹` such
that the first homology group of the Vietoris–Rips complex of the finite subsets of `X` of diameter
less than `a` is infinite-dimensional (Proposition 5.11 of arXiv:1207.3885). -/
theorem exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt {a : ℝ} (ha : 0 < a) :
    ∃ X : Set L1Space2, TotallyBounded X ∧ ∀ (k : Type) [Field k],
      Cardinal.aleph0 ≤ Module.rank k
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 1).obj
          (ModuleCat.of k k)).obj
          (TopCat.of (Realization (vietorisRipsLtComplex X ha)))) := by
  let X : Set L1Space2 := range (lowerPoint a) ∪ range (upperPoint a)
  refine ⟨X, ?_, fun k _ ↦ ?_⟩
  · have hb : X ⊆ Metric.closedBall 0 (2 * a) := ?_
    · exact (isCompact_closedBall _ _).totallyBounded.subset hb
    have h0 : (0 : L1Space2) = WithLp.toLp 1 ![0, 0] := by ext i; fin_cases i <;> rfl
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> rw [Metric.mem_closedBall, h0]
    · have h1 := half_pow_mem n
      rw [lowerPoint, dist_two, sub_zero, sub_zero, abs_zero, abs_of_nonneg (by positivity)]
      nlinarith
    · have h1 := half_pow_mem n
      rw [upperPoint, dist_two, sub_zero, sub_zero, abs_of_nonneg (by positivity),
        abs_of_nonneg (mul_nonneg ha.le (by linarith))]
      nlinarith
  rw [← Cardinal.mk_nat]
  let p (n : ℕ) : X := ⟨lowerPoint a n, .inl ⟨n, rfl⟩⟩
  let q (n : ℕ) : X := ⟨upperPoint a n, .inr ⟨n, rfl⟩⟩
  have habs (n m : ℕ) : |((1 : ℝ) / 2) ^ (n + 1) - (1 / 2) ^ (m + 1)| < 1 / 2 := by
    have h1 := half_pow_mem n
    have h2 := half_pow_mem m
    rw [abs_lt]; constructor <;> linarith
  have hpair {x y : X} (h : dist x y < a) :
      ∃ σ ∈ vietorisRipsLtComplex X ha, x ∈ σ ∧ y ∈ σ := by
    classical
    refine ⟨{x, y}, mem_vietorisRipsLtComplex.2 ⟨Finset.insert_nonempty _ _, fun u hu v hv ↦ ?_⟩,
      by simp, by simp⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · rwa [dist_self]
    · exact h
    · rwa [dist_comm]
    · rwa [dist_self]
  have hinj {n m : ℕ} (h : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ (m + 1)) : n = m := by
    have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h
    omega
  refine card_le_rank_homology_one_of_isolatedEdges k (p := p) (q := q) ?_ ?_ (fun n m ↦ hpair ?_)
    (fun n m ↦ hpair ?_) (fun n ↦ hpair ?_) ?_
  · intro n m h
    have h' := congrArg (fun x : X ↦ (x : L1Space2) 0) h
    exact hinj (by simpa [p, lowerPoint, ha.ne'] using h')
  · intro n m h
    have h' := congrArg (fun x : X ↦ (x : L1Space2) 1) h
    have h1 := half_pow_mem m
    have h2 : 0 < a * (1 - (1 / 2) ^ (m + 1) / 2) := mul_pos ha (by linarith)
    exact h2.ne (by simpa [p, q, lowerPoint, upperPoint] using h')
  · rw [Subtype.dist_eq]
    change dist (lowerPoint a n) (lowerPoint a m) < a
    rw [lowerPoint, lowerPoint, dist_two, ← mul_sub, abs_mul, abs_of_pos ha, sub_zero, abs_zero]
    nlinarith [habs n m]
  · rw [Subtype.dist_eq]
    change dist (upperPoint a n) (upperPoint a m) < a
    rw [upperPoint, upperPoint, dist_two, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos ha,
      show (1 - (1 / 2 : ℝ) ^ (n + 1) / 2) - (1 - (1 / 2) ^ (m + 1) / 2) =
        -(((1 / 2) ^ (n + 1) - (1 / 2) ^ (m + 1)) / 2) by ring, abs_neg, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith [habs n m]
  · rw [Subtype.dist_eq]
    change dist (lowerPoint a n) (upperPoint a n) < a
    have h1 := half_pow_mem n
    rw [lowerPoint, upperPoint, dist_two, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg ha.le (by linarith))]
    nlinarith
  · rintro n σ hσ hpσ hqσ ⟨x, hx⟩ hxσ
    have h1 := (mem_vietorisRipsLtComplex.1 hσ).2 _ hpσ _ hxσ
    have h2 := (mem_vietorisRipsLtComplex.1 hσ).2 _ hqσ _ hxσ
    rw [Subtype.dist_eq] at h1 h2
    rcases hx with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      by_cases h : m = n
      · subst h; rfl
      · rw [dist_comm] at h2
        exact absurd h2 (not_lt.2 (dist_lower_upper ha h))
    · right
      by_cases h : n = m
      · subst h; rfl
      · exact absurd h1 (not_lt.2 (dist_lower_upper ha h))

end Open

end TopComb
