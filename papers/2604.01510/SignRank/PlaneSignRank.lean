module

public import SignRank.ProjectivePlane
public import SignRank.Warren
public import SignRank.MainLemma
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Proposition 34: the sign rank of randomly signed projective planes

Section 6.2 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski), the sign rank half of
Proposition 34, for every finite projective plane of order `q` with `N = q² + q + 1` points.

* `card_signRankLE_le`: if `1 ≤ d` and `2^18 d ≤ q + 1`, at most a fraction `2^{−N}` of the
  signings `σ` have `rank^±(A_σ) ≤ d`. If `rank^±(A_σ) ≤ d`, the signs of `A_σ` on the `N(q + 1)`
  incidences are a sign vector of the bilinear polynomials `⟨u_ℓ, v_p⟩` in `2Nd` variables, and
  Warren's theorem (`theorem_33_explicit`, `k = 2`) bounds their number by
  `(32 e (q + 1)/d)^{2Nd} ≤ 2^{qN}`.
* `proposition_34_signRank`: with `γ = 2^{−18}`, the fraction of the signings with
  `rank^±(A_σ) < γ √N` tends to `0` as `N → ∞`;
* `proposition_34`: both halves, `ind(S(A)) ≤ 1` and `rank^±(A) ≥ γ √N`, with probability
  `1 − o(1)`.
-/

noncomputable section

open MvPolynomial Finset Filter Topology
open scoped RealInnerProductSpace
open TopComb TopologicalFLM

namespace SignRank

section PlaneSignRank

attribute [local instance] Classical.propDecidable

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]

/-- The incidences `p ∈ ℓ`. -/
abbrev Inc (P L : Type) [Membership P L] : Type := {q : L × P // q.2 ∈ q.1}

/-- The non-incidences. -/
abbrev NonInc (P L : Type) [Membership P L] : Type := {q : L × P // q.2 ∉ q.1}

/-- The bilinear polynomial `⟨u_ℓ, v_p⟩` of an incidence, in the variables `u_{ℓ,r}`, `v_{p,r}`. -/
def bilinear (d : ℕ) (q : Inc P L) : MvPolynomial ((L × Fin d) ⊕ (P × Fin d)) ℝ :=
  ∑ r, X (.inl (q.1.1, r)) * X (.inr (q.1.2, r))

omit [Fintype P] [Fintype L] in
theorem totalDegree_bilinear (d : ℕ) (q : Inc P L) : (bilinear d q).totalDegree ≤ 2 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

/-- The signs of `A_σ` on the incidences. -/
def incSigns (σ : L → P → Bool) (q : Inc P L) : SignType := if σ q.1.1 q.1.2 then 1 else -1

omit [Fintype P] [Fintype L] in
theorem incSigns_mem (σ : L → P → Bool) {d : ℕ} (h : SignRankLE (signedIncidence σ) d) :
    incSigns σ ∈ signPatterns (bilinear (P := P) (L := L) d) := by
  obtain ⟨u, v, -, -, huv⟩ := h
  refine ⟨Sum.elim (fun lr => u lr.1 lr.2) fun pr => v pr.1 pr.2, ?_⟩
  funext q
  have hev : eval (Sum.elim (fun lr => u lr.1 lr.2) fun pr => v pr.1 pr.2) (bilinear d q) =
      ⟪u q.1.1, v q.1.2⟫ := by
    simp [bilinear, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  beta_reduce
  rw [hev]
  have hq := q.2
  have h1 := (huv q.1.1 q.1.2).1
  have h2 := (huv q.1.1 q.1.2).2
  simp only [signedIncidence, hq, ↓reduceIte] at h1 h2
  unfold incSigns
  cases hσ : σ q.1.1 q.1.2
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte, forall_const] at h2 ⊢
    simp [h2]
  · simp only [hσ, ↓reduceIte, forall_const] at h1 ⊢
    simp [h1]

theorem card_inc_add [Configuration.ProjectivePlane P L] :
    Fintype.card (Inc P L) = Fintype.card L * (Configuration.ProjectivePlane.order P L + 1) := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_congr rfl fun ℓ _ => (show (∑ p : P, if p ∈ ℓ then 1 else 0) =
    Configuration.ProjectivePlane.order P L + 1 by
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Configuration.ProjectivePlane.pointCount_eq P ℓ)]
  simp

/-- The numerical estimate: `(32 e (q + 1)/d)^{2d} · 2 ≤ 2^{q+1}` for `1 ≤ d`,
`2^18 d ≤ q + 1`. -/
theorem num_bound {q d : ℕ} (hd : 1 ≤ d) (hdq : 2 ^ 18 * d ≤ q + 1) :
    (32 * Real.exp 1 * (q + 1) / d) ^ (2 * d) * 2 ≤ 2 ^ (q + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set y : ℝ := (q + 1) / d
  have hy : 2 ^ 18 ≤ y := by
    rw [le_div_iff₀ hd0]; exact_mod_cast hdq
  have he := Real.exp_one_lt_d9
  have hl := Real.log_two_gt_d9
  set z := (y - 1) * Real.log 2
  have hz : 0.69 * y ≤ z := by simp only [z]; nlinarith
  have hz0 : 0 ≤ 0.69 * y := by positivity
  have h3 : z ^ 3 / 6 ≤ Real.exp z := by
    have := Real.pow_div_factorial_le_exp _ (hz0.trans hz) 3
    simpa [Nat.factorial] using this
  have hkey : (32 * Real.exp 1 * y) ^ 2 ≤ Real.exp z := by
    have h88 : 32 * Real.exp 1 * y ≤ 88 * y := by nlinarith
    have h0 : 0 ≤ 32 * Real.exp 1 * y := by positivity
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hcube : (0.69 * y) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hz0 hz 3
    have hlin : (88 * y) ^ 2 ≤ (0.69 * y) ^ 3 / 6 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (7744 : ℝ) ≤ 0.054 * y by linarith) hy2]
    calc (32 * Real.exp 1 * y) ^ 2 ≤ (88 * y) ^ 2 := pow_le_pow_left₀ h0 h88 2
      _ ≤ (0.69 * y) ^ 3 / 6 := hlin
      _ ≤ z ^ 3 / 6 := by gcongr
      _ ≤ Real.exp z := h3
  have hyd : y * d = q + 1 := by simp only [y]; field_simp
  have hzd : z * d = ((q + 1 - d : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast
    simp only [z]; rw [← hyd]; ring
  have hpow : (32 * Real.exp 1 * y) ^ (2 * d) ≤ 2 ^ (q + 1 - d) := by
    calc (32 * Real.exp 1 * y) ^ (2 * d) = ((32 * Real.exp 1 * y) ^ 2) ^ d := by rw [pow_mul]
      _ ≤ (Real.exp z) ^ d := by gcongr
      _ = Real.exp (z * d) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = 2 ^ (q + 1 - d) := by
        rw [hzd, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have : (32 * Real.exp 1 * (q + 1) / d) = 32 * Real.exp 1 * y := by simp only [y]; ring
  rw [this]
  calc (32 * Real.exp 1 * y) ^ (2 * d) * 2 ≤ 2 ^ (q + 1 - d) * 2 := by gcongr
    _ = 2 ^ (q + 1 - d + 1) := by rw [pow_succ]
    _ ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Proposition 34, sign rank half, the count.** If `1 ≤ d` and `2^18 d ≤ q + 1`, at most
`2^{|L||P|} / 2^N` of the `2^{|L||P|}` signings `σ` have `rank^±(A_σ) ≤ d`. -/
theorem card_signRankLE_le [Configuration.ProjectivePlane P L] {d : ℕ} (hd : 1 ≤ d)
    (hdq : 2 ^ 18 * d ≤ Configuration.ProjectivePlane.order P L + 1) :
    ((univ.filter fun σ : L → P → Bool => SignRankLE (signedIncidence σ) d).card : ℝ) *
      2 ^ Fintype.card P ≤ 2 ^ (Fintype.card L * Fintype.card P) := by
  set q := Configuration.ProjectivePlane.order P L
  set N := Fintype.card P
  have hLN : Fintype.card L = N := (Configuration.ProjectivePlane.card_points_eq_card_lines P L).symm
  have hN : 1 ≤ N := by
    rw [show N = q ^ 2 + q + 1 from Configuration.ProjectivePlane.card_points P L]; omega
  have hfin : (signPatterns (bilinear (P := P) (L := L) d)).Finite := Set.toFinite _
  -- Warren's bound for the bilinear polynomials
  have hV : Fintype.card ((L × Fin d) ⊕ (P × Fin d)) = 2 * N * d := by
    simp [Fintype.card_sum, Fintype.card_prod, hLN]; ring
  have hI : Fintype.card (Inc P L) = N * (q + 1) := by rw [card_inc_add, hLN]
  have htm : Fintype.card ((L × Fin d) ⊕ (P × Fin d)) ≤ Fintype.card (Inc P L) := by
    rw [hV, hI]
    have : 2 * d ≤ q + 1 := by have := hdq; norm_num at this; omega
    nlinarith
  have hW := theorem_33_explicit 2 (by norm_num) (bilinear (P := P) (L := L) d)
    (totalDegree_bilinear d) htm
  rw [hV, hI] at hW
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hW' : ((signPatterns (bilinear (P := P) (L := L) d)).ncard : ℝ) ≤ (2 : ℝ) ^ (q * N) := by
    refine hW.trans ?_
    have hrw : (32 * Real.exp 1 * ((2 : ℕ) : ℝ) * ((N * (q + 1) : ℕ) : ℝ) / ((2 * N * d : ℕ) : ℝ))
        ^ (2 * N * d) = ((32 * Real.exp 1 * (q + 1) / d) ^ (2 * d)) ^ N := by
      rw [← pow_mul]
      congr 1
      · push_cast; field_simp
      · ring
    rw [hrw, pow_mul (2 : ℝ) q N]
    gcongr
    have := num_bound hd hdq
    rw [pow_succ] at this
    linarith
  -- the injection into patterns and the values off the incidences
  set Φ : (L → P → Bool) → (Inc P L → SignType) × (NonInc P L → Bool) :=
    fun σ => (incSigns σ, fun q => σ q.1.1 q.1.2)
  have hinj : Set.InjOn Φ (univ.filter fun σ : L → P → Bool =>
      SignRankLE (signedIncidence σ) d) := by
    intro σ _ σ' _ h
    funext ℓ p
    by_cases hp : p ∈ ℓ
    · have := congrFun (congrArg Prod.fst h) ⟨(ℓ, p), hp⟩
      simp only [Φ, incSigns] at this
      cases h1 : σ ℓ p <;> cases h2 : σ' ℓ p <;> simp_all
    · exact congrFun (congrArg Prod.snd h) ⟨(ℓ, p), hp⟩
  have hcard := Finset.card_le_card_of_injOn Φ (t := hfin.toFinset ×ˢ univ) (by
      intro σ hσ
      exact mem_product.mpr ⟨hfin.mem_toFinset.mpr (incSigns_mem σ (mem_filter.mp hσ).2),
        mem_univ _⟩) hinj
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
    ← Set.ncard_eq_toFinset_card _ hfin] at hcard
  have hnon : Fintype.card (NonInc P L) + N * (q + 1) = Fintype.card L * N := by
    have h1 : Fintype.card (NonInc P L) = Fintype.card (L × P) - Fintype.card (Inc P L) :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card (Inc P L) ≤ Fintype.card (L × P) := Fintype.card_subtype_le _
    have hNP : Fintype.card P = N := rfl
    rw [Fintype.card_prod, hNP] at h1 h2
    rw [hI] at h1 h2
    omega
  have hcardR : ((univ.filter fun σ : L → P → Bool => SignRankLE (signedIncidence σ) d).card : ℝ)
      ≤ (2 : ℝ) ^ (q * N) * 2 ^ Fintype.card (NonInc P L) := by
    refine (Nat.cast_le.mpr hcard).trans ?_
    push_cast
    gcongr
  calc ((univ.filter fun σ : L → P → Bool => SignRankLE (signedIncidence σ) d).card : ℝ) * 2 ^ N
      ≤ (2 : ℝ) ^ (q * N) * 2 ^ Fintype.card (NonInc P L) * 2 ^ N := by gcongr
    _ = 2 ^ (Fintype.card L * N) := by
        rw [← pow_add, ← pow_add, ← hnon]; ring_nf

/-- A partial sign matrix with a row has sign rank at least `1`, and its sign rank is realized. -/
theorem signRankLE_signRank {I J : Type} [Fintype J] [Nonempty I] (A : I → J → ℝ) :
    SignRankLE A (signRank A) ∧ 1 ≤ signRank A := by
  obtain ⟨m, hm⟩ := exists_linIndexLE A
  have hs : SignRankLE A (signRank A) :=
    Nat.sInf_mem (s := {d | SignRankLE A d}) ⟨_, signRankLE_of_linIndexLE hm⟩
  refine ⟨hs, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_⟩
  obtain ⟨u, -, hu, -, -⟩ := hs
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin (signRank A))) := by rw [h0]; infer_instance
  exact hu (Classical.arbitrary I) (Subsingleton.elim _ _)

/-- **Proposition 34**, the sign rank half: with `γ = 2^{−18}`, the fraction of the signings `σ`
of the incidences of a projective plane with `N` points for which `rank^±(A_σ) < γ √N` is at most
`N / 2^N`. -/
theorem proposition_34_signRank_le [Configuration.ProjectivePlane P L] :
    ((univ.filter fun σ : L → P → Bool =>
        (signRank (signedIncidence σ) : ℝ) < 2⁻¹ ^ 18 * √(Fintype.card P)).card : ℝ) /
      2 ^ (Fintype.card L * Fintype.card P) ≤ Fintype.card P / 2 ^ Fintype.card P := by
  set q := Configuration.ProjectivePlane.order P L
  set N := Fintype.card P
  have hN : N = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_points P L
  have hsq : √(N : ℝ) ≤ q + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [hN]; push_cast; nlinarith
  have hpos : (0 : ℝ) < 2 ^ (Fintype.card L * N) := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  -- the bad signings have sign rank `d` with `1 ≤ d ≤ D`, `D = ⌊(q + 1)/2^18⌋`
  set D := (q + 1) / 2 ^ 18
  have hsub : (univ.filter fun σ : L → P → Bool =>
        (signRank (signedIncidence σ) : ℝ) < 2⁻¹ ^ 18 * √(N : ℝ)) ⊆
      (Finset.Icc 1 D).biUnion fun d => (univ.filter fun σ : L → P → Bool =>
        SignRankLE (signedIncidence σ) d) := by
    intro σ hσ
    have hlt := (mem_filter.mp hσ).2
    have hne : Nonempty L := by
      have : 0 < Fintype.card L := by
        rw [← Configuration.ProjectivePlane.card_points_eq_card_lines P L,
          Configuration.ProjectivePlane.card_points P L]; omega
      exact Fintype.card_pos_iff.mp this
    obtain ⟨hs, h1⟩ := signRankLE_signRank (signedIncidence σ)
    have h18 : 2 ^ 18 * signRank (signedIncidence σ) ≤ q + 1 := by
      have : (2 : ℝ) ^ 18 * signRank (signedIncidence σ) < q + 1 := by
        have h2 : (2 : ℝ) ^ 18 * 2⁻¹ ^ 18 = 1 := by norm_num
        nlinarith
      exact_mod_cast this.le
    refine mem_biUnion.mpr ⟨signRank (signedIncidence σ), mem_Icc.mpr ⟨h1, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact h18)
  have hcard := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans card_biUnion_le)
  have hterm : ∀ d ∈ Finset.Icc 1 D, ((univ.filter fun σ : L → P → Bool =>
      SignRankLE (signedIncidence σ) d).card : ℝ) * 2 ^ N ≤ 2 ^ (Fintype.card L * N) := by
    intro d hd
    refine card_signRankLE_le (P := P) (L := L) (mem_Icc.mp hd).1 ?_
    have := (Nat.le_div_iff_mul_le (by norm_num)).mp (mem_Icc.mp hd).2
    rw [mul_comm]; exact this
  have hD : (D : ℝ) ≤ N := by
    have : D ≤ N := (Nat.div_le_self _ _).trans (by rw [hN]; nlinarith)
    exact_mod_cast this
  push_cast at hcard
  calc ((univ.filter fun σ : L → P → Bool =>
        (signRank (signedIncidence σ) : ℝ) < 2⁻¹ ^ 18 * √(N : ℝ)).card : ℝ) * 2 ^ N
      ≤ (∑ d ∈ Finset.Icc 1 D, ((univ.filter fun σ : L → P → Bool =>
          SignRankLE (signedIncidence σ) d).card : ℝ)) * 2 ^ N := by
        gcongr
    _ = ∑ d ∈ Finset.Icc 1 D, ((univ.filter fun σ : L → P → Bool =>
          SignRankLE (signedIncidence σ) d).card : ℝ) * 2 ^ N := by
        rw [Finset.sum_mul]
    _ ≤ ∑ _d ∈ Finset.Icc 1 D, (2 : ℝ) ^ (Fintype.card L * N) := Finset.sum_le_sum hterm
    _ = D * 2 ^ (Fintype.card L * N) := by simp
    _ ≤ N * 2 ^ (Fintype.card L * N) := by gcongr

end PlaneSignRank

open Classical in
/-- **Proposition 34** of arXiv:2604.01510. For the random signing `σ` of the incidences of a
finite projective plane with `N` points (rows the lines, columns the points), with probability
`1 − o(1)` as `N → ∞`, `ind(S(A_σ)) ≤ 1` and `rank^±(A_σ) ≥ γ √N`, here with `γ = 2^{−18}`: for
every `ε > 0` there is `N₀` such that for every projective plane with `N ≥ N₀` points the fraction
of the `2^{|L||P|}` signings for which this fails is at most `ε`. -/
theorem proposition_34 : ∃ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ (P L : Type) [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L],
      N₀ ≤ Fintype.card P →
        ((univ.filter fun σ : L → P → Bool => ¬ (IndexLE (Sign.neg (signedIncidence σ)) 1 ∧
          γ * √(Fintype.card P) ≤ signRank (signedIncidence σ))).card : ℝ) /
            2 ^ (Fintype.card L * Fintype.card P) ≤ ε := by
  refine ⟨2⁻¹ ^ 18, by positivity, fun ε hε => ?_⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨N₀, fun P L _ _ _ _ hN => ?_⟩
  classical
  refine le_trans ?_ ((proposition_34_signRank_le (P := P) (L := L)).trans
    (by simpa using (hN₀ _ hN).le))
  gcongr with σ
  intro h
  rw [not_and_or] at h
  rcases h with h | h
  · exact absurd (proposition_34_index σ) h
  · push Not at h; exact h

end SignRank
