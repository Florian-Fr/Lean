module

public import SignRank.Rips
public import SignRank.MainLemma
public import SignRank.GHDUpper
public import SignRank.VC

@[expose] public section

/-!
# The lower bound for Gap Hamming Distance

Section 4 of arXiv:2604.01510 and the main results of the introduction:

* `ghdMap`: the map `h : |VR(Q_n, k)| → |S(GHD_k^n)|`, affine on simplices with
  `h(y) = ½ y⁻ + ½ ȳ⁺`; it is equivariant (`ghdMap_action`), and a simplex of `VR(Q_n, k)` within
  distance `k` of a vertex `x₀` goes to the face of the row `x̄₀`.
* `lemma_20` (Lemma 20): `coind(S(GHD_k^n)) ≥ coind(VR(Q_n, k))`.
* `theorem_17` (Theorem 17, weak bound): `coind(S(GHD_k^n)) ≥ k`.
* `tOf k`: the paper's `t`, the largest `t ≤ 2k` with `k > t/2 + 2√(t log t)`, and
  `le_tOf`: `t ≥ 2k − 1 − 4√(2k log 2k)`.
* `lemma_5` (Lemma 5, Main lemma 2): `coind(VR(Q_n, k)) ≥ t ≥ 2k − 1 − 4√(2k log 2k)`, and
  `lemma_5_sharp`, the remark after it: `coind(VR(Q_n, k)) ≤ ind(VR(Q_n, k)) ≤ 2k`.
* `theorem_4` (Theorem 4): `coind(S(GHD_k^n)) ≥ 2k − 1 − 4√(2k log 2k)`.
* `theorem_3` (Theorem 3, Main application): `rank^±(GHD_k^n) ≥ 2k − 4√(2k log 2k)`, and
  `theorem_3_ratio`: `rank^±(GHD_k^n) ≥ (1 − 4√(log k / k))·2k` for `k ≥ 2`.

Logarithms are natural. The paper proves Lemma 5 by showing that a subcomplex `VR^t(Q_n, k)` is
`(t − 1)`-connected (Lemma 22, with the nerve lemmas 13 and 14; formalized in `Subcomplex.lean`).
Here Lemma 5 is proved by an equivariant map from the `t`-skeleton of the cube `[-1, 1]ⁿ`, which is
`(t − 1)`-connected by Lemma 18, to `|VR(Q_n, k)|`, sending each face `F` of the cube into the full
subcomplex of `VR(Q_n, k)` on the vertices of `F` (`TopComb.HammingVR.coindexGE_of_connGE_carrier`);
these subcomplexes are copies of `VR(Q_{dim F}, k)` and are `(dim F − 1)`-connected by the argument
of Claim 23.
-/

noncomputable section
open Finset Real

namespace SignRank
open TopComb TopologicalFLM Signed TopComb.Polytope TopComb.Polytope.CubeFace

variable {n k : ℕ}

/-! ### Words and their complements -/

theorem lt_of_two_mul_lt (h : 2 * k < n) : k < n := by omega

/-! ### Coordinates of the realization -/

private theorem realization_sum {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}
    (y : K.Realization) : ∑ v, y.1 v = 1 := by
  classical
  obtain ⟨σ, -, hy⟩ := AbstractSimplicialComplex.mem_realization_iff.1 y.2
  rw [Finset.coe_image] at hy
  have h := (AbstractSimplicialComplex.mem_standardSimplex_iff.1 hy).2.1
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

theorem vrAction_apply (hk : k < n) (y : (vr n k).Realization) (v : Fin n → Bool) :
    (vrAction hk y).1 v = y.1 (HammingVR.compl n v) :=
  HammingVR.action_apply hk y v

/-! ### The map `h` and Lemma 20 -/

/-- The coordinates of `h(y)`: `y(x)/2` at `x⁻` and `y(x̄)/2` at `x⁺`, so that a vertex `x` goes
to `½ x⁻ + ½ x̄⁺`. -/
def ghdCoord (y : (vr n k).Realization) : Label (Fin n → Bool) → ℝ :=
  Sum.elim (fun z => y.1 (HammingVR.compl n z) / 2) (fun z => y.1 z / 2)

theorem ghdCoord_mem (h : 2 * k < n) (y : (vr n k).Realization) :
    ghdCoord y ∈ Sign.points (ghd n k) := by
  refine ⟨⟨fun l => ?_, ?_⟩, ?_⟩
  · rcases l with z | z <;> simp only [ghdCoord, Sum.elim_inl, Sum.elim_inr] <;>
      exact div_nonneg (AbstractSimplicialComplex.Realization.nonneg _ _ _) zero_le_two
  · rw [Fintype.sum_sum_type]
    simp only [ghdCoord, Sum.elim_inl, Sum.elim_inr]
    rw [Equiv.sum_comp (HammingVR.compl n) (fun z => y.1 z / 2), ← two_mul, ← sum_div,
      realization_sum]
    norm_num
  · obtain ⟨x₀, hx₀⟩ := (AbstractSimplicialComplex.support_mem _ y).1
    have hd (z : Fin n → Bool) (hz : y.1 z ≠ 0) : hammingDist x₀ z ≤ k :=
      (AbstractSimplicialComplex.support_mem _ y).2 x₀ hx₀ z (Finsupp.mem_support_iff.2 hz)
    refine ⟨.inl (HammingVR.compl n x₀), fun l hl => ?_⟩
    rcases l with z | z
    · have hz : y.1 (HammingVR.compl n z) ≠ 0 := fun h0 => hl (by simp [ghdCoord, h0])
      have := hd _ hz
      rw [← HammingVR.hammingDist_compl_left] at this
      simp [Sign.hit, Sign.val, ghd, this]
    · have hz : y.1 z ≠ 0 := fun h0 => hl (by simp [ghdCoord, h0])
      have h1 := hd z hz
      have h2 := HammingVR.hammingDist_compl_add x₀ z
      have h3 : ¬ hammingDist (HammingVR.compl n x₀) z ≤ k := by omega
      have h4 : n ≤ hammingDist (HammingVR.compl n x₀) z + k := by omega
      simp [Sign.hit, Sign.val, ghd, h3, h4]

/-- The map `h : |VR(Q_n, k)| → |S(GHD_k^n)|` of Theorem 17 and Lemma 20, affine on simplices with
`h(x) = ½ x⁻ + ½ x̄⁺` on vertices. -/
def ghdMap (h : 2 * k < n) : C((vr n k).Realization, Sign.points (ghd n k)) where
  toFun y := ⟨ghdCoord y, ghdCoord_mem h y⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
    have hc := (vr n k).continuous_realization_coe
    rcases l with z | z
    · exact ((continuous_apply _).comp hc).div_const _
    · exact ((continuous_apply _).comp hc).div_const _

/-- `h` is equivariant: `h(ȳ) = −h(y)`. -/
theorem ghdMap_action (h : 2 * k < n) (y : (vr n k).Realization) :
    ghdMap h (vrAction (lt_of_two_mul_lt h) y) = Sign.neg (ghd n k) (ghdMap h y) := by
  apply Subtype.ext
  funext l
  rcases l with z | z
  · change (vrAction _ y).1 (HammingVR.compl n z) / 2 = y.1 z / 2
    rw [vrAction_apply]
    congr 2
    funext j
    simp
  · change (vrAction _ y).1 z / 2 = y.1 (HammingVR.compl n z) / 2
    rw [vrAction_apply]

/-- **Lemma 20** of arXiv:2604.01510: for `k < n/2`,
`coind(S(GHD_k^n)) ≥ coind(VR(Q_n, k))`. -/
theorem lemma_20 (h : 2 * k < n) {d : ℕ} (hd : CoindexGE (vrAction (lt_of_two_mul_lt h)) d) :
    CoindexGE (Sign.neg (ghd n k)) d := by
  obtain ⟨f, hf⟩ := hd
  exact ⟨(ghdMap h).comp f, fun x => by simp only [ContinuousMap.comp_apply, hf, ghdMap_action]⟩

/-! ### Theorem 17 -/

/-- **Theorem 17** of arXiv:2604.01510 (weak bound): for `k < n/2`, `coind(S(GHD_k^n)) ≥ k`. The
`k`-skeleton of the cube, `(k − 1)`-connected by Lemma 18, maps equivariantly to
`|VR(Q_n, k)|` with each face of dimension at most `k` going to a simplex, and then by `h` to
`|S(GHD_k^n)|`. -/
theorem theorem_17 (h : 2 * k < n) : CoindexGE (Sign.neg (ghd n k)) k :=
  lemma_20 h (HammingVR.coindexGE_of_connGE_carrier _ (by omega)
    fun _ hF => HammingVR.connGE_carrier_of_dim_le _ hF _)

/-! ### The parameter `t` -/

open scoped Classical in
/-- The paper's `t` in the proof of Lemma 5: the largest `t ≤ 2k` with `k > t/2 + 2√(t log t)`
(`0` if there is none, that is for `k = 0`). -/
def tOf (k : ℕ) : ℕ := Nat.findGreatest (fun t : ℕ => (t : ℝ) / 2 + 2 * √(t * log t) < k) (2 * k)

theorem tOf_le (k : ℕ) : tOf k ≤ 2 * k := Nat.findGreatest_le _

theorem tOf_spec (h : tOf k ≠ 0) :
    ((tOf k : ℕ) : ℝ) / 2 + 2 * √(tOf k * log (tOf k)) < k := by
  classical
  exact Nat.findGreatest_of_ne_zero (P := fun t : ℕ => (t : ℝ) / 2 + 2 * √(t * log t) < k) rfl h

/-- The bound on `t` in the proof of Lemma 5: `t ≥ 2k − 1 − 4√(2k log 2k)`. -/
theorem le_tOf (k : ℕ) : (2 * k : ℝ) - 1 - 4 * √(2 * k * log (2 * k)) ≤ tOf k := by
  classical
  have hs : 0 ≤ √(2 * k * log (2 * k)) := sqrt_nonneg _
  rcases eq_or_lt_of_le (tOf_le k) with heq | hlt
  · rw [heq]
    push_cast
    linarith
  · set t := tOf k
    have hnot : ¬ ((t + 1 : ℕ) : ℝ) / 2 + 2 * √((t + 1 : ℕ) * log (t + 1 : ℕ)) < k :=
      Nat.findGreatest_is_greatest (P := fun t : ℕ => (t : ℝ) / 2 + 2 * √(t * log t) < k)
        (Nat.lt_succ_self _) hlt
    push_cast at hnot
    have h1 : (t : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hlt
    have hmono : ((t : ℝ) + 1) * log ((t : ℝ) + 1) ≤ 2 * k * log (2 * k) := by
      have h0 : (0 : ℝ) < t + 1 := by positivity
      have h1' : (1 : ℝ) ≤ t + 1 := by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
      exact mul_le_mul h1 (log_le_log h0 h1) (log_nonneg h1') (by positivity)
    have := sqrt_le_sqrt hmono
    linarith

/-! ### Lemma 5 -/

/-- The carriers of Lemma 5: for a face `F` of the cube of dimension at most `tOf k`, the full
subcomplex of `VR(Q_n, k)` on the vertices of `F` is `(dim F − 1)`-connected (Claim 23). -/
theorem connGE_carrier_tOf (hk : k < n) {F : CubeFace n} (hF : F.dim ≤ tOf k) :
    ConnGE (HammingVR.carrier hk F) ((F.dim : ℤ) - 1) := by
  rcases le_or_gt F.dim k with h | h
  · exact HammingVR.connGE_carrier_of_dim_le hk h _
  · have ht0 : tOf k ≠ 0 := by omega
    have hspec := tOf_spec ht0
    have hk0 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      have : (0 : ℝ) ≤ ((tOf 0 : ℕ) : ℝ) / 2 + 2 * √(tOf 0 * log (tOf 0)) := by positivity
      push_cast at hspec
      linarith
    refine (HammingVR.connGE_carrier hk h).mono ?_
    have := sub_one_le_ceil (by omega) hspec h hF
    omega

/-- **Lemma 5** of arXiv:2604.01510 (Main lemma 2): for `k < n/2`,
`coind(VR(Q_n, k)) ≥ t ≥ 2k − 1 − 4√(2k log 2k) = (1 − o_k(1))·2k`, with `t = tOf k`. -/
theorem lemma_5 (h : 2 * k < n) :
    CoindexGE (vrAction (lt_of_two_mul_lt h)) (tOf k) ∧
      (2 * k : ℝ) - 1 - 4 * √(2 * k * log (2 * k)) ≤ tOf k :=
  ⟨HammingVR.coindexGE_of_connGE_carrier _ (by have := tOf_le k; omega)
    fun _ hF => connGE_carrier_tOf _ hF, le_tOf k⟩

/-! ### Theorems 4 and 3 -/

/-- **Theorem 4** of arXiv:2604.01510: for `k < n/2`,
`coind(S(GHD_k^n)) ≥ t ≥ 2k − 1 − 4√(2k log 2k) = (1 − o_k(1))·2k`, with `t = tOf k`. -/
theorem theorem_4 (h : 2 * k < n) :
    CoindexGE (Sign.neg (ghd n k)) (tOf k) ∧
      (2 * k : ℝ) - 1 - 4 * √(2 * k * log (2 * k)) ≤ tOf k :=
  ⟨lemma_20 h (lemma_5 h).1, le_tOf k⟩

/-- A coindex bound for `S(GHD_k^n)` bounds its sign rank: `coind ≤ ind ≤ rank^± − 1`. -/
theorem le_signRank_of_coindexGE {d : ℕ} (hd : CoindexGE (Sign.neg (ghd n k)) d) :
    d + 1 ≤ signRank (ghd n k) := by
  have h1 := hd.le_of_indexLE (corollary_2 (ghd n k))
  have h2 := lemma_1 (ghd n k)
  omega

/-- **Theorem 3** of arXiv:2604.01510 (Main application): for `k < n/2`,
`rank^±(GHD_k^n) ≥ 2k − 4√(2k log 2k) = (1 − o_k(1))·2k`. -/
theorem theorem_3 (h : 2 * k < n) :
    (2 * k : ℝ) - 4 * √(2 * k * log (2 * k)) ≤ signRank (ghd n k) := by
  obtain ⟨hc, hb⟩ := theorem_4 h
  have : ((tOf k + 1 : ℕ) : ℝ) ≤ signRank (ghd n k) := by
    exact_mod_cast le_signRank_of_coindexGE hc
  push_cast at this
  linarith

/-- **Theorem 3** of arXiv:2604.01510 with `o_k(1) = 4√(log k / k)`: for `2 ≤ k < n/2`,
`rank^±(GHD_k^n) ≥ (1 − 4√(log k / k))·2k`. -/
theorem theorem_3_ratio (hk : 2 ≤ k) (h : 2 * k < n) :
    (1 - 4 * √(log k / k)) * (2 * k) ≤ signRank (ghd n k) := by
  refine le_trans ?_ (theorem_3 h)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- `log (2k) ≤ 2 log k`
  have hlog : log (2 * k) ≤ 2 * log k := by
    rw [← log_rpow hk0, show ((k : ℝ) ^ (2 : ℝ)) = k * k by rw [rpow_two]; ring]
    exact log_le_log (by positivity) (by nlinarith)
  have hsq : √(2 * k * log (2 * k)) ≤ 2 * k * √(log k / k) := by
    have e : 2 * k * √(log k / k) = √((2 * k) ^ 2 * (log k / k)) := by
      rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
    rw [e]
    apply sqrt_le_sqrt
    have : (2 * k : ℝ) ^ 2 * (log k / k) = 2 * k * (2 * log k) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/-! ### The remark after Lemma 5 -/

/-- The remark after Lemma 5 of arXiv:2604.01510: the bound of Lemma 5 is essentially sharp,
`coind(VR(Q_n, k)) ≤ ind(VR(Q_n, k)) ≤ rank^±(GHD_k^n) − 1 ≤ 2k`. -/
theorem lemma_5_sharp (h : 2 * k < n) :
    IndexLE (vrAction (lt_of_two_mul_lt h)) (2 * k) ∧
      ∀ d : ℕ, CoindexGE (vrAction (lt_of_two_mul_lt h)) d → d ≤ 2 * k := by
  have hi : IndexLE (vrAction (lt_of_two_mul_lt h)) (2 * k) :=
    ((corollary_2 (ghd n k)).mono (by have := fact_16 h; omega)).pullback (ghdMap h)
      (ghdMap_action h)
  exact ⟨hi, fun d hd => hd.le_of_indexLE hi⟩

end SignRank
