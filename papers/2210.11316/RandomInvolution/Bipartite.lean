module

public import TopComb.Probability.RandomGraph.Spectral

/-!
# Discrepancy of random bipartite graphs: Question 29 and Claim 30

§8 of arXiv:2210.11316 asks (Question 29) whether a random bipartite graph with sides `A`, `B`,
`|A| = n`, `|B| = m ≈ n^{1−ε}` and edge probability `p = 1 − n^{-ε}` satisfies, with overwhelming
probability, `|e(U, V) − p |U| |V|| ≤ K |B|^{1−δ} √(|U| |V|)` for all `U ⊆ A`, `V ⊆ B`, for some
`δ > 0` and some constant `K`; and shows (Claim 30) that for `ε ≥ 1/2` a union bound over all
pairs `U`, `V` cannot prove this.

The random bipartite graph is the bipartite part of `G(A ⊔ B, p)`: the graph `G(Fin (n + m), p)`,
with `A` the first `n` and `B` the last `m` vertices; only the edges between `A` and `B` are used,
and they are independent with probability `p`. Here `m = ⌊n^{1−ε}⌋` (`bSize`).

* `Question29 ε`: the question as a statement;
* `question_29`: a positive answer for every `0 ≤ ε < 1`, with `δ = 1/4` and `K = 1`, from the
  operator-norm concentration of the centered adjacency matrix (the vendored Füredi–Komlós and
  Talagrand bound): `|e(U, V) − p |U| |V|| ≤ ‖A − E A‖ √(|U| |V|)`;
* `real_cross_eq_zero`: `P(e(U, V) = 0) = (1 − p)^{|U| |V|}`;
* `claim_30`: for `1/2 ≤ ε < 1` there are `U`, `V` such that for every `δ > 0` and `K` the
  probability of `e(U, V) ≤ p |U| |V| − K |B|^{1−δ} √(|U| |V|)` is at least `e^{−o(n)}`.
-/

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.L2Operator

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter TopComb
  TopComb.RandomGraph

/-! ### The model -/

/-- The size `m = ⌊n^{1−ε}⌋` of the side `B`. -/
def bSize (ε : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 - ε)⌋₊

/-- The edge probability `p = 1 − n^{-ε}`. -/
def qProb (ε : ℝ) (n : ℕ) : I := σ (pw ε n)

theorem qProb_coe (ε : ℝ) (n : ℕ) : (qProb ε n : ℝ) = 1 - pw ε n := coe_symm_eq _

/-- The number `e(U, W)` of edges between `U ⊆ A = Fin n` and `W ⊆ B = Fin m` of a graph on
`A ⊔ B = Fin (n + m)`. -/
def cross {n m : ℕ} (G : SimpleGraph (Fin (n + m))) (U : Finset (Fin n)) (W : Finset (Fin m)) :
    ℕ :=
  #((U ×ˢ W).filter fun x => G.Adj (Fin.castAdd m x.1) (Fin.natAdd n x.2))

/-- **Question 29** (§8): for `|A| = n`, `|B| = ⌊n^{1−ε}⌋` and `p = 1 − n^{-ε}`, there are `δ > 0`
and `K` such that with overwhelming probability every `U ⊆ A`, `W ⊆ B` satisfy
`|e(U, W) − p |U| |W|| ≤ K |B|^{1−δ} √(|U| |W|)`. -/
def Question29 (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, SuperPolySmall fun n =>
    (G(Fin (n + bSize ε n), qProb ε n)).real
      {G | ∃ (U : Finset (Fin n)) (W : Finset (Fin (bSize ε n))),
        K * (bSize ε n : ℝ) ^ (1 - δ) * Real.sqrt (#U * #W) <
          |(cross G U W : ℝ) - qProb ε n * #U * #W|}

theorem castAdd_ne_natAdd {n m : ℕ} (a : Fin n) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-! ### The deterministic estimate -/

/-- The bilinear form of a real matrix is bounded by its `ℓ²` operator norm. -/
theorem abs_bilinForm_le_opNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    |∑ u, ∑ v, X u v * x u * y v| ≤
      ‖X‖ * Real.sqrt (∑ u, x u ^ 2) * Real.sqrt (∑ v, y v ^ 2) := by
  let x' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  let y' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 y
  have hx : ‖x'‖ = Real.sqrt (∑ u, x u ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [x']
  have hy : ‖y'‖ = Real.sqrt (∑ v, y v ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [y']
  have hform : ∑ u, ∑ v, X u v * x u * y v =
      inner ℝ x' ((EuclideanSpace.equiv (Fin N) ℝ).symm (X *ᵥ y')) := by
    simp only [x', y', PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [hform, ← hx, ← hy]
  calc _ ≤ ‖x'‖ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (X *ᵥ y')‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖x'‖ * (‖X‖ * ‖y'‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec X y') (norm_nonneg _)
    _ = _ := by ring

theorem sum_ind_sq {N : ℕ} (s : Finset (Fin N)) :
    ∑ u, (if u ∈ s then (1 : ℝ) else 0) ^ 2 = #s := by
  simp [ite_pow]

/-- The centered adjacency matrix `A − E A` of a graph on `Fin N`, for edge probability `p`. -/
def centered {N : ℕ} (G : SimpleGraph (Fin N)) (p : I) : Matrix (Fin N) (Fin N) ℝ :=
  realAdjMatrix G - expectedAdjMatrix fun _ => p

theorem centered_castAdd_natAdd {n m : ℕ} (G : SimpleGraph (Fin (n + m))) (p : I) (a : Fin n)
    (b : Fin m) :
    centered G p (Fin.castAdd m a) (Fin.natAdd n b) =
      (if G.Adj (Fin.castAdd m a) (Fin.natAdd n b) then 1 else 0) - p := by
  simp [centered, realAdjMatrix_apply, expectedAdjMatrix, castAdd_ne_natAdd]

/-- `e(U, W) − p |U| |W|` is the bilinear form of `A − E A` on the indicator vectors of `U`
and `W`. -/
theorem bilinForm_ind_eq {n m : ℕ} (G : SimpleGraph (Fin (n + m))) (p : I)
    (U : Finset (Fin n)) (W : Finset (Fin m)) :
    ∑ u, ∑ v, centered G p u v *
        (if u ∈ U.map (Fin.castAddEmb m) then (1 : ℝ) else 0) *
        (if v ∈ W.map (Fin.natAddEmb n) then (1 : ℝ) else 0) =
      (cross G U W : ℝ) - p * #U * #W := by
  have h1 : ∀ u, ∑ v, centered G p u v *
        (if u ∈ U.map (Fin.castAddEmb m) then (1 : ℝ) else 0) *
        (if v ∈ W.map (Fin.natAddEmb n) then (1 : ℝ) else 0) =
      if u ∈ U.map (Fin.castAddEmb m) then
        ∑ v ∈ W.map (Fin.natAddEmb n), centered G p u v
      else 0 := by
    intro u
    split_ifs with hu
    · simp only [mul_one, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, univ_inter]
    · simp
  simp only [h1]
  rw [Finset.sum_ite_mem, univ_inter, Finset.sum_map]
  simp only [Finset.sum_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, centered_castAdd_natAdd]
  rw [← Finset.sum_product' (f := fun a b => (if G.Adj (Fin.castAdd m a) (Fin.natAdd n b) then
    (1 : ℝ) else 0) - p), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    card_product, nsmul_eq_mul, cross]
  push_cast
  ring

/-! ### The positive answer to Question 29 -/

/-- If `16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t ≤ B`, `N = n + m`, then with probability at least
`1 − 2 e^{-t²/128}` every `U ⊆ A`, `W ⊆ B` satisfy `|e(U, W) − p |U| |W|| ≤ B √(|U| |W|)`. -/
theorem real_exists_cross_dev_le {n m : ℕ} (p : I) {s t B : ℝ} (hs : 0 ≤ s)
    (hvar : (p : ℝ) * (1 - p) ≤ s ^ 2) (ht : 0 ≤ t)
    (hB : 16 * s * Real.sqrt ((n + m : ℕ) : ℝ) + 96 * ((Nat.log 2 (n + m) + 1 : ℕ) : ℝ) ^ 2 + t ≤
      B) :
    (G(Fin (n + m), p)).real {G | ∃ (U : Finset (Fin n)) (W : Finset (Fin m)),
        B * Real.sqrt (#U * #W) < |(cross G U W : ℝ) - p * #U * #W|} ≤
      2 * Real.exp (-(t ^ 2) / 128) := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  refine (measureReal_mono ?_).trans
    (inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le (fun _ => p) hs
      (fun _ _ _ => hvar) ht)
  rintro G ⟨U, W, h⟩
  simp only [Set.mem_ofPred_eq]
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hb := abs_bilinForm_le_opNorm (centered G p)
    (fun u => if u ∈ U.map (Fin.castAddEmb m) then (1 : ℝ) else 0)
    (fun v => if v ∈ W.map (Fin.natAddEmb n) then (1 : ℝ) else 0)
  rw [bilinForm_ind_eq, sum_ind_sq, sum_ind_sq, card_map, card_map] at hb
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h
  have hsq : 0 ≤ Real.sqrt (#U : ℝ) * Real.sqrt (#W : ℝ) := by positivity
  have : ‖centered G p‖ * (Real.sqrt (#U : ℝ) * Real.sqrt (#W : ℝ)) ≤
      B * (Real.sqrt (#U : ℝ) * Real.sqrt (#W : ℝ)) :=
    mul_le_mul_of_nonneg_right (hlt.le.trans hB) hsq
  linarith

/-- **Question 29 has a positive answer** for every `0 ≤ ε < 1`, with `δ = 1/4` and `K = 1`. -/
theorem question_29 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : Question29 ε := by
  set β := 1 - ε with hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  refine ⟨1 / 4, by norm_num, 1, ?_⟩
  set C0 : ℝ := 16 * 2 + 96 * (2 * (8 / β + 1) ^ 2) + 1 with hC0
  refine SuperPolySmall.mono
    (g := fun n => 2 * Real.exp (-(1 / 128 * (n : ℝ) ^ (β / 2))))
    ((SuperPolySmall.exp_neg_rpow (by norm_num) (by positivity)).const_mul (by norm_num)) ?_
  have hx := ((tendsto_rpow_atTop (by positivity : 0 < β / 4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * C0)
  have hy := ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hx, hy, eventually_ge_atTop 1] with n hxn hyn hn1
  simp only [Function.comp_apply] at hxn hyn
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set m := bSize ε n with hm
  set w : ℝ := (pw ε n : ℝ) with hw
  have hw' : w = (n : ℝ) ^ (-ε) := pw_coe hε0 hn1
  have hw0 : 0 ≤ w := pw_nonneg _ _
  -- the size of `B`
  have hmle : (m : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
  have hmge : (n : ℝ) ^ β / 2 ≤ m := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ β)
    have hm' : (m : ℝ) = (⌊(n : ℝ) ^ β⌋₊ : ℕ) := rfl
    linarith
  have hnβ : (n : ℝ) ^ β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn hβ1
  have hN : (((n + m : ℕ) : ℝ)) ≤ 2 * n := by push_cast; linarith
  have hN1 : 1 ≤ n + m := by omega
  -- powers of `n`
  have hh : (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 2) = (n : ℝ) ^ β := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hq : (n : ℝ) ^ (β / 4) ≤ (n : ℝ) ^ (β / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hp2 : 0 ≤ (n : ℝ) ^ (β / 2) := by positivity
  -- the first term
  have hT1 : Real.sqrt w * Real.sqrt ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (β / 2) := by
    rw [← Real.sqrt_mul hw0]
    have hwN : w * ((n + m : ℕ) : ℝ) ≤ (2 * (n : ℝ) ^ (β / 2)) ^ 2 := by
      have h1 : w * (n : ℝ) = (n : ℝ) ^ β := by
        rw [hw', hβ, sub_eq_add_neg, add_comm, Real.rpow_add hn0, Real.rpow_one]
      calc w * ((n + m : ℕ) : ℝ) ≤ w * (2 * n) := mul_le_mul_of_nonneg_left hN hw0
        _ = 2 * (n : ℝ) ^ β := by rw [← h1]; ring
        _ ≤ 4 * (n : ℝ) ^ β := by linarith [Real.rpow_nonneg hn0.le β]
        _ = (2 * (n : ℝ) ^ (β / 2)) ^ 2 := by rw [← hh]; ring
    calc Real.sqrt (w * ((n + m : ℕ) : ℝ)) ≤ Real.sqrt ((2 * (n : ℝ) ^ (β / 2)) ^ 2) :=
          Real.sqrt_le_sqrt hwN
      _ = 2 * (n : ℝ) ^ (β / 2) := Real.sqrt_sq (by positivity)
  -- the second term
  have hT2 : ((Nat.log 2 (n + m) + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (8 / β + 1) ^ 2 * (n : ℝ) ^ (β / 2) := by
    have hL := natLog_add_one_le hβ0 hN1
    have h0 : (0 : ℝ) ≤ ((Nat.log 2 (n + m) + 1 : ℕ) : ℝ) := by positivity
    have hN0 : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by positivity
    calc ((Nat.log 2 (n + m) + 1 : ℕ) : ℝ) ^ 2
        ≤ ((8 / β + 1) * (((n + m : ℕ) : ℝ)) ^ (β / 4)) ^ 2 := by gcongr
      _ = (8 / β + 1) ^ 2 * (((n + m : ℕ) : ℝ)) ^ (β / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((((n + m : ℕ) : ℝ)) ^ (β / 4)) 2,
          ← Real.rpow_mul hN0]
        ring_nf
      _ ≤ (8 / β + 1) ^ 2 * (2 * (n : ℝ)) ^ (β / 2) := by gcongr
      _ = (8 / β + 1) ^ 2 * ((2 : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 2)) := by
        rw [Real.mul_rpow (by norm_num) hn0.le]
      _ ≤ (8 / β + 1) ^ 2 * (2 * (n : ℝ) ^ (β / 2)) := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : β / 2 ≤ 1)
      _ = 2 * (8 / β + 1) ^ 2 * (n : ℝ) ^ (β / 2) := by ring
  -- the right-hand side
  have hR : C0 * (n : ℝ) ^ (β / 2) ≤ 1 * (m : ℝ) ^ (1 - 1 / 4 : ℝ) := by
    rw [one_mul, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    have h1 : ((n : ℝ) ^ β / 2) ^ (3 / 4 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hmge (by norm_num)
    have h2 : ((n : ℝ) ^ β / 2) ^ (3 / 4 : ℝ) =
        (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 4) / (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn0.le,
        ← Real.rpow_add hn0]
      ring_nf
    have h3 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have h4 : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have h5 : C0 * (n : ℝ) ^ (β / 2) ≤ (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 4) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h6 : (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 4) / 2 ≤
        (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 4) / (2 : ℝ) ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) h4 h3
    linarith
  have hvar : (qProb ε n : ℝ) * (1 - qProb ε n) ≤ Real.sqrt w ^ 2 := by
    rw [Real.sq_sqrt hw0, qProb_coe]
    nlinarith [pw_le_one ε n]
  refine (real_exists_cross_dev_le (qProb ε n) (Real.sqrt_nonneg w) hvar
    (t := (n : ℝ) ^ (β / 4)) (by positivity) ?_).trans (le_of_eq ?_)
  · refine le_trans ?_ hR
    have := hT1
    rw [hC0]
    nlinarith
  · have : ((n : ℝ) ^ (β / 4)) ^ 2 = (n : ℝ) ^ (β / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      ring_nf
    rw [this]
    ring_nf

/-! ### Claim 30 -/

/-- The pairs between `U ⊆ A` and `W ⊆ B`. -/
def crossPairsAB {n m : ℕ} (U : Finset (Fin n)) (W : Finset (Fin m)) :
    Finset (Sym2 (Fin (n + m))) :=
  (U ×ˢ W).image fun x => s(Fin.castAdd m x.1, Fin.natAdd n x.2)

theorem card_crossPairsAB {n m : ℕ} (U : Finset (Fin n)) (W : Finset (Fin m)) :
    #(crossPairsAB U W) = #U * #W := by
  rw [crossPairsAB, card_image_of_injective _ ?_, card_product]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
      (Fin.ext (by simpa using congrArg Fin.val h2))
  · exact absurd h1 (castAdd_ne_natAdd a b')

/-- **The probability of no edge between `U` and `W`**: `P(e(U, W) = 0) = (1 − p)^{|U| |W|}`;
for `p = 1 − n^{-ε}` this is `(n^{-ε})^{|U| |W|}`. -/
theorem real_cross_eq_zero {n m : ℕ} (p : I) (U : Finset (Fin n)) (W : Finset (Fin m)) :
    (G(Fin (n + m), p)).real {G | cross G U W = 0} = (1 - p) ^ (#U * #W) := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph (Fin (n + m)) | cross G U W = 0} =
      {G | (∀ e ∈ (∅ : Finset (Sym2 (Fin (n + m)))), e ∈ G.edgeSet) ∧
        (∀ e ∈ crossPairsAB U W, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_ofPred_eq, cross, card_eq_zero, filter_eq_empty_iff, crossPairsAB,
      mem_image, notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    constructor
    · rintro h e ⟨x, hx, rfl⟩
      exact h hx
    · intro h x hx
      exact h _ ⟨x, hx, rfl⟩
  have hdiag : ∀ e ∈ crossPairsAB U W, ¬ e.IsDiag := by
    simp only [crossPairsAB, mem_image]
    rintro e ⟨x, -, rfl⟩
    simpa using castAdd_ne_natAdd x.1 x.2
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _ (by simp) hdiag
    (Finset.disjoint_empty_left _), prod_empty, one_mul, prod_const, card_crossPairsAB,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 p.2.2) _)]

/-- The sets of Claim 30: `U` the first `⌊n / (⌊log₂ n⌋)²⌋` vertices of `A`, `W` one vertex of
`B`. -/
def claimU (n : ℕ) : Finset (Fin n) :=
  (range (n / Nat.log 2 n ^ 2)).attachFin fun _ hk =>
    lt_of_lt_of_le (mem_range.1 hk) (Nat.div_le_self _ _)

theorem card_claimU (n : ℕ) : #(claimU n) = n / Nat.log 2 n ^ 2 := by
  simp [claimU]

/-- One vertex of `B`, if `B` is nonempty. -/
def claimW (m : ℕ) : Finset (Fin m) := if h : 0 < m then {⟨0, h⟩} else ∅

theorem two_mul_sq_le_two_pow {L : ℕ} (hL : 7 ≤ L) : 2 * L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [show 2 ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j]; nlinarith

/-- The final estimate of Claim 30: `ε u log n ≤ u (L + 1) ≤ 2 u L ≤ c u L² ≤ c n`. -/
theorem claim30_arith {ε c n L u l : ℝ} (hε1 : ε ≤ 1) (hc : 0 < c) (hlogn : l ≤ L + 1)
    (hlog0 : 0 ≤ l) (hL1 : 1 ≤ L) (hcL : 2 ≤ c * L) (hu0 : 0 ≤ u) (hu' : u * L ^ 2 ≤ n) :
    -(c * n) ≤ u * (-ε * l) := by
  have hl : l ≤ 2 * L := by linarith
  have h1 : ε * (u * l) ≤ u * (2 * L) :=
    calc ε * (u * l) ≤ 1 * (u * l) := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hu0 hlog0)
      _ = u * l := one_mul _
      _ ≤ u * (2 * L) := mul_le_mul_of_nonneg_left hl hu0
  have h2 : u * (2 * L) ≤ c * n :=
    calc u * (2 * L) = 2 * (u * L) := by ring
      _ ≤ (c * L) * (u * L) := mul_le_mul_of_nonneg_right hcL (mul_nonneg hu0 (by linarith))
      _ = c * (u * L ^ 2) := by ring
      _ ≤ c * n := mul_le_mul_of_nonneg_left hu' hc.le
  have e : u * (-ε * l) = -(ε * (u * l)) := by ring
  rw [e]
  linarith

/-- **Claim 30.** For `1/2 ≤ ε < 1` there are `U ⊆ A` and `W ⊆ B` such that for every `δ > 0`
and every `K`, the probability that `e(U, W) ≤ p |U| |W| − K |B|^{1−δ} √(|U| |W|)` is at least
`e^{−o(n)}`: for every `c > 0` it is at least `e^{−c n}` for all large `n`. -/
theorem claim_30 {ε : ℝ} (hε : 1 / 2 ≤ ε) (hε1 : ε < 1) :
    ∃ (U : ∀ n, Finset (Fin n)) (W : ∀ n, Finset (Fin (bSize ε n))),
      ∀ δ : ℝ, 0 < δ → ∀ K : ℝ, ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        Real.exp (-(c * n)) ≤ (G(Fin (n + bSize ε n), qProb ε n)).real
          {G | (cross G (U n) (W n) : ℝ) ≤ qProb ε n * #(U n) * #(W n) -
            K * (bSize ε n : ℝ) ^ (1 - δ) * Real.sqrt (#(U n) * #(W n))} := by
  refine ⟨claimU, fun n => claimW (bSize ε n), fun δ hδ K c hc => ?_⟩
  set β := 1 - ε with hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 / 2 := by linarith
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  set K' := max K 1 with hK'
  have hK0 : 0 ≤ K' := le_trans zero_le_one (le_max_right _ _)
  set C : ℝ := 8 / δ' + 1 with hC
  set k : ℕ := ⌈2 / c⌉₊ + 7 with hk
  have hx := ((tendsto_rpow_atTop (by positivity : 0 < δ' / 2)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 * K' ^ 2 * C ^ 2)
  filter_upwards [hx, eventually_ge_atTop (2 ^ k), eventually_pw_le (by linarith : 0 < ε)
    (by norm_num : (0 : ℝ) < 1 / 2)] with n hxn hnk hwn
  simp only [Function.comp_apply] at hxn
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hnk
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set m := bSize ε n with hm
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, n / L ^ 2 = u := ⟨_, rfl⟩
  have hLk : k ≤ L := hL ▸ Nat.le_log_of_pow_le (by norm_num) hnk
  have hL7 : 7 ≤ L := le_trans (by omega) hLk
  have hLc : 2 / c ≤ L := by
    have := Nat.le_ceil (2 / c)
    have : ((⌈2 / c⌉₊ : ℕ) : ℝ) + 7 ≤ L := by exact_mod_cast hLk
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  -- `B` is nonempty
  have hm1 : 1 ≤ m := by
    rw [hm, bSize, Nat.one_le_floor_iff]
    exact Real.one_le_rpow hn hβ0.le
  have hW : #(claimW m) = 1 := by simp [claimW, show 0 < m by omega]
  rw [card_claimU, hW, hL, hu]
  simp only [Nat.cast_one, mul_one]
  set w : ℝ := (pw ε n : ℝ) with hw
  have hw' : w = (n : ℝ) ^ (-ε) := pw_coe (by linarith) hn1
  have hw0 : 0 < w := by rw [hw']; exact Real.rpow_pos_of_pos hn0 _
  have hq : (qProb ε n : ℝ) = 1 - w := qProb_coe ε n
  have hu' : (u : ℝ) * (L : ℝ) ^ 2 ≤ n := by
    have := Nat.div_mul_le_self n (L ^ 2)
    rw [hu] at this
    exact_mod_cast this
  -- the event contains `e(U, W) = 0`
  have hsub : {G : SimpleGraph (Fin (n + m)) | cross G (claimU n) (claimW m) = 0} ⊆
      {G | (cross G (claimU n) (claimW m) : ℝ) ≤ qProb ε n * (u : ℝ) -
        K * (m : ℝ) ^ (1 - δ) * Real.sqrt u} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hG, Nat.cast_zero, sub_nonneg]
    -- `K |B|^{1−δ} √u ≤ p u`
    have hmδ : (m : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ ((1 - δ') / 2) := by
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      calc (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) ^ (1 - δ') :=
            Real.rpow_le_rpow_of_exponent_le hm1' (by linarith [min_le_left δ (1 / 2)])
        _ ≤ ((n : ℝ) ^ β) ^ (1 - δ') :=
            Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) (by linarith)
        _ = (n : ℝ) ^ (β * (1 - δ')) := by rw [← Real.rpow_mul hn0.le]
        _ ≤ (n : ℝ) ^ ((1 - δ') / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn (by nlinarith)
    have hu2 : (n : ℝ) / (2 * L ^ 2) ≤ u := by
      have h1 : (n : ℝ) < u * L ^ 2 + L ^ 2 := by
        have := Nat.lt_div_mul_add (a := n) (b := L ^ 2) (by positivity)
        rw [hu] at this
        exact_mod_cast this
      have hLn : (2 : ℝ) * L ^ 2 ≤ n := by
        have := (two_mul_sq_le_two_pow hL7).trans (hL ▸ Nat.pow_log_le_self 2 (by omega))
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hlog : ((L + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (δ' / 4) := hL ▸ natLog_add_one_le hδ'0 hn1
    have hsq : (K' * (n : ℝ) ^ ((1 - δ') / 2)) ^ 2 ≤ ((1 - w) * Real.sqrt u) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      set P := (n : ℝ) ^ (δ' / 2) with hP
      have hPpos : 0 < P := by positivity
      have e1 : ((n : ℝ) ^ ((1 - δ') / 2)) ^ 2 = (n : ℝ) / (P * P) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, hP, ← Real.rpow_add hn0,
          show (1 - δ') / 2 * ((2 : ℕ) : ℝ) = 1 - δ' by push_cast; ring,
          show δ' / 2 + δ' / 2 = δ' by ring, Real.rpow_sub hn0, Real.rpow_one]
      have e3 : ((n : ℝ) ^ (δ' / 4)) ^ 2 = P := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, hP]; push_cast; ring_nf
      have hLL : (L : ℝ) ^ 2 ≤ C ^ 2 * P := by
        have h0 : (L : ℝ) ≤ C * (n : ℝ) ^ (δ' / 4) := by push_cast at hlog; linarith
        calc (L : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ (δ' / 4)) ^ 2 := by gcongr
          _ = C ^ 2 * P := by rw [mul_pow, e3]
      have hw2 : (1 / 4 : ℝ) ≤ (1 - w) ^ 2 := by nlinarith
      have h8 : 8 * K' ^ 2 * (L : ℝ) ^ 2 ≤ P * P := by
        calc 8 * K' ^ 2 * (L : ℝ) ^ 2 ≤ 8 * K' ^ 2 * (C ^ 2 * P) := by gcongr
          _ = (8 * K' ^ 2 * C ^ 2) * P := by ring
          _ ≤ P * P := by gcongr
      rw [e1]
      have hA : K' ^ 2 * ((n : ℝ) / (P * P)) ≤ (n : ℝ) / (8 * L ^ 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hB : (n : ℝ) / (8 * L ^ 2) ≤ (1 - w) ^ 2 * u := by
        have : (n : ℝ) / (8 * L ^ 2) = 1 / 4 * ((n : ℝ) / (2 * L ^ 2)) := by
          field_simp; ring
        rw [this]
        exact mul_le_mul hw2 hu2 (by positivity) (by positivity)
      linarith
    have hle : K' * (n : ℝ) ^ ((1 - δ') / 2) ≤ (1 - w) * Real.sqrt u :=
      (pow_le_pow_iff_left₀ (by positivity)
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) two_ne_zero).1 hsq
    have hsu : Real.sqrt (u : ℝ) * Real.sqrt u = u := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hq]
    calc K * (m : ℝ) ^ (1 - δ) * Real.sqrt u ≤ K' * (n : ℝ) ^ ((1 - δ') / 2) * Real.sqrt u := by
          gcongr
          · exact le_max_left _ _
      _ ≤ (1 - w) * Real.sqrt u * Real.sqrt u := by gcongr
      _ = (1 - w) * u := by rw [mul_assoc, hsu]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [real_cross_eq_zero, card_claimU, hW, mul_one, hL, hu, hq, sub_sub_cancel]
  -- `e^{-c n} ≤ w^u`
  have hwu : (0 : ℝ) < w ^ u := pow_pos hw0 u
  rw [← Real.exp_log hwu, Real.exp_le_exp, Real.log_pow, hw', Real.log_rpow hn0]
  have hlogn : Real.log n ≤ L + 1 := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [hL] at h
    have h' : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast h
    have := Real.log_lt_log hn0 h'
    rw [Real.log_pow] at this
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at this
    have h3 := mul_le_mul_of_nonneg_left hl2.le (by positivity : (0 : ℝ) ≤ L + 1)
    linarith
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hcL : 2 ≤ c * L := by rw [div_le_iff₀ hc] at hLc; linarith
  exact claim30_arith hε1.le hc hlogn (Real.log_nonneg hn) hL1' hcL (Nat.cast_nonneg _) hu'

end RandomInvolution
