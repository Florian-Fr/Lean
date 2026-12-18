module

public import TopComb.MassPartition.WkDegree
public import TopComb.Index.BoundaryDegree
public import GHRTopology.EquatorDegree

@[expose] public section

/-!
# Theorem 5.3 (Kushkuley–Balanov) and Corollary 5.4

Write the paper's `d` as `n + 1`. For `j` masses `μ` on `ℝ^d`, the test map `φ_M` on the oriented
linear hyperplanes `Y_{d−1,k} = (S^n)^k ⊂ Y_{d,k}` (`SphereDegree.equatorPow`) is `linTest μ`, a
map to `U_k^{⊕j} = SphereDegree.testSpace j k`; if the masses cannot be equiparted by `k` linear
hyperplanes it has no zeros (`linTest_ne_zero`), and its normalization is `restrictedTest`, the
map `φ̃ : Y_{d−1,k} → S(U_k^{⊕j})` of the paper.

* `theorem_5_3`: Theorem 5.3 for `M = (S^n)^k`, `n ≥ 2`, and `G = W_k` acting on
  `S(U_k^{⊕j})` by permuting the orthant labels (the case of Corollary 5.4), with the equivariant
  homotopy on the non-free part given by the normalized straight-line homotopy;
  `TopComb.EquivHopf.card_dvd_degree_sub` is the general version for linear actions on
  `(S^m)^k`.
* `corollary_5_4`: if `deg φ̃ ≢ 0 mod 2^k k!`, then `Δ(j, k) = d`.

On the points with `x_r = ±x_s` (`r ≠ s`) the Walsh coordinate of the test map of any masses at
`e_r + e_s` is `±μ_l(ℝ^d)` (`walsh_testMap_of_not_mem_freeConfig`), with the sign of the case, so
the normalized test maps of two mass configurations are never antipodal there
(`restrictedTest_ne_neg`).
-/

noncomputable section

open MeasureTheory Set Module TauCeti TopComb TopComb.MassPartition TopComb.SphereDegree
  TopComb.Products

namespace GHRTopology

variable {j k n : ℕ}

/-! ### The test map on linear hyperplanes -/

/-- A vector of `WkTarget j k` as a vector of `ℝ^{[j] × (ℤ/2)^k}`. -/
def toTest (w : WkTarget j k) : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)) :=
  WithLp.toLp 2 fun p => w p.1 p.2

theorem toTest_apply (w : WkTarget j k) (l : Fin j) (β : Fin k → ZMod 2) :
    toTest w (l, β) = w l β := rfl

theorem toTest_tgtAct (g : Wk k) (w : WkTarget j k) :
    toTest (tgtAct g w) = tgtLin g (toTest w) := rfl

/-- The test map `φ_M` of `j` masses on `ℝ^{n+1}` on the oriented linear hyperplanes
`Y_{n,k} ⊂ Y_{n+1,k}`, with values in `U_k^{⊕j}`. -/
def linTest (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l))
    (x : Fin k → Examples.Sphere n) : testSpace j k :=
  ⟨toTest (testMap μ (equatorPow k n x)), mem_testSpace.2 fun l =>
    (isWkMapOn_testMap hμ).sum_eq_zero _ (mem_univ _) l⟩

theorem continuous_linTest (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l)) :
    Continuous (linTest (k := k) μ hμ) := by
  have h : Continuous (testMap (k := k) μ) :=
    continuousOn_univ.1 (isWkMapOn_testMap hμ).continuousOn
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (continuous_apply p.2).comp ((continuous_apply p.1).comp (h.comp (equatorPow k n).continuous)))

/-- The products of equators commute with the signed permutations. -/
theorem equatorPow_wkAct (g : Wk k) (x : Fin k → Examples.Sphere n) :
    equatorPow k n (wkAct g x) = wkAct g (equatorPow k n x) := by
  funext i
  apply Subtype.ext
  simp only [equatorPow_apply, coe_equator, wkAct, coe_signFlip_sphere]
  rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> rw [h]
  · simp
  · ext m
    simp only [signFlip_one, PiLp.neg_apply]
    refine Fin.lastCases ?_ (fun m => ?_) m
    · simp [equatorVec_apply_last]
    · simp [equatorVec_apply_castSucc]

theorem linTest_wkAct (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l)) (g : Wk k)
    (x : Fin k → Examples.Sphere n) : linTest μ hμ (wkAct g x) = wkTest j k g (linTest μ hμ x) := by
  apply Subtype.ext
  rw [coe_wkTest_apply]
  simp only [linTest]
  rw [equatorPow_wkAct, (isWkMapOn_testMap hμ).equivariant g _ (mem_univ _), toTest_tgtAct]

/-- **The normalized test map `φ̃ : Y_{d−1,k} → S(U_k^{⊕j})`** of masses whose test map has no
zero on the linear hyperplanes. -/
def restrictedTest (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l))
    (h0 : ∀ x : Fin k → Examples.Sphere n, linTest μ hμ x ≠ 0) :
    C(Fin k → Examples.Sphere n, testSphere j k) :=
  (BoundaryDegree.radial (testSpace j k)).comp
    ⟨fun x => ⟨linTest μ hμ x, h0 x⟩, (continuous_linTest μ hμ).subtype_mk _⟩

theorem coe_restrictedTest (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l))
    (h0 : ∀ x : Fin k → Examples.Sphere n, linTest μ hμ x ≠ 0) (x : Fin k → Examples.Sphere n) :
    (restrictedTest μ hμ h0 x : testSpace j k) = ‖linTest μ hμ x‖⁻¹ • linTest μ hμ x :=
  BoundaryDegree.coe_radial_apply _

theorem restrictedTest_wkAct (μ : Fin j → Measure (E (n + 1))) (hμ : ∀ l, IsMass (μ l))
    (h0 : ∀ x : Fin k → Examples.Sphere n, linTest μ hμ x ≠ 0) (g : Wk k)
    (x : Fin k → Examples.Sphere n) :
    (restrictedTest μ hμ h0 (wkAct g x) : testSpace j k) =
      wkTest j k g (restrictedTest μ hμ h0 x) := by
  rw [coe_restrictedTest, coe_restrictedTest, linTest_wkAct, map_smul]
  congr 2
  exact (wkSphAct j k n).norm_rep g _

/-! ### Walsh coordinates on the non-free part -/

theorem sum_walshSign_rs {r s : Fin k} (hrs : r ≠ s) :
    ∑ β : Fin k → ZMod 2, walshSign (β r + β s) = 0 := by
  have h := Fintype.sum_equiv (Equiv.addRight (Pi.single r (1 : ZMod 2)))
    (fun β : Fin k → ZMod 2 => walshSign (β r + β s))
    (fun β => -walshSign (β r + β s)) fun β => by
      simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hrs.symm, add_zero]
      rw [add_right_comm, Products.walshSign_add_one, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem add_self_zmod2 (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem add_zmod2_of_ne {a b : ZMod 2} (h : a ≠ b) : a + b = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    first | exact absurd rfl h | decide

/-- **The Walsh coordinates of test maps on the non-free part.** If two hyperplanes `x_r, x_s`
(`r ≠ s`) of `x ∈ Y_{d,k}` coincide up to orientation, the coordinate
`∑_β (−1)^{β_r + β_s} φ(x)_{l,β}` of the test map of any masses is `ε μ_l(ℝ^d)`, with `ε = 1` if
`x_r = x_s` and `ε = −1` if `x_r = −x_s`. -/
theorem walsh_testMap_of_not_mem_freeConfig {d : ℕ} {y : Fin k → Examples.Sphere d}
    (hy : y ∉ freeConfig d k) :
    ∃ r s : Fin k, r ≠ s ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ν : Fin j → Measure (E d)), (∀ l, IsMass (ν l)) → ∀ l,
        ∑ β, walshSign (β r + β s) * testMap ν y l β = ε * (ν l).real univ := by
  simp only [freeConfig, mem_ofPred_eq, not_forall, not_and_or, not_not] at hy
  obtain ⟨r, s, hrs, h | h⟩ := hy
  all_goals refine ⟨r, s, hrs, ?_⟩
  · -- `x_r = x_s`: the orthants with `β_r ≠ β_s` are empty.
    refine ⟨1, Or.inl rfl, fun ν hν l => ?_⟩
    have hempty : ∀ β : Fin k → ZMod 2, β r ≠ β s →
        orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β = ∅ := by
      intro β hβ
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      have h1 := hz r
      have h2 := hz s
      simp only [h] at h1
      rw [Products.walshSign_ne _ _ hβ] at h1
      linarith
    have hterm : ∀ β : Fin k → ZMod 2, walshSign (β r + β s) * testMap ν y l β =
        (ν l).real (orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β) -
          walshSign (β r + β s) * ((ν l).real univ / 2 ^ k) := by
      intro β
      simp only [testMap, mul_sub]
      by_cases hβ : β r = β s
      · rw [hβ, add_self_zmod2, Products.walshSign_zero, one_mul]
      · rw [hempty β hβ, measureReal_empty, mul_zero]
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_walshSign_rs hrs, zero_mul,
      sub_zero, one_mul]
    exact (hν l).sum_measureReal_orthant fun i => sphere_ne_zero (y i)
  · -- `x_r = −x_s`: the orthants with `β_r = β_s` are empty.
    refine ⟨-1, Or.inr rfl, fun ν hν l => ?_⟩
    have hempty : ∀ β : Fin k → ZMod 2, β r = β s →
        orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β = ∅ := by
      intro β hβ
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      have h1 := hz r
      have h2 := hz s
      simp only [h, Examples.Sphere, coe_neg_sphere, hypValue_neg, hβ] at h1
      linarith
    have hterm : ∀ β : Fin k → ZMod 2, walshSign (β r + β s) * testMap ν y l β =
        -(ν l).real (orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β) -
          walshSign (β r + β s) * ((ν l).real univ / 2 ^ k) := by
      intro β
      simp only [testMap, mul_sub]
      by_cases hβ : β r = β s
      · rw [hempty β hβ, measureReal_empty]; ring
      · rw [add_zmod2_of_ne hβ, Products.walshSign_one]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_walshSign_rs hrs, zero_mul, sub_zero, neg_one_mul]
    rw [(hν l).sum_measureReal_orthant fun i => sphere_ne_zero (y i)]

theorem equator_neg (v : Examples.Sphere n) : equator n (-v) = -equator n v := by
  apply Subtype.ext
  simp only [coe_equator, Examples.Sphere, coe_neg_sphere]
  ext m
  simp only [PiLp.neg_apply]
  refine Fin.lastCases ?_ (fun m => ?_) m
  · simp [equatorVec_apply_last]
  · simp [equatorVec_apply_castSucc]

theorem equatorPow_not_mem_freeConfig {x : Fin k → Examples.Sphere n} (hx : x ∉ freeConfig n k) :
    equatorPow k n x ∉ freeConfig (n + 1) k := by
  simp only [freeConfig, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx ⊢
  obtain ⟨r, s, hrs, h | h⟩ := hx
  · exact ⟨r, s, hrs, Or.inl (by simp [h])⟩
  · exact ⟨r, s, hrs, Or.inr (by simp [h, equator_neg])⟩

/-- **The normalized test maps of two mass configurations are not antipodal on the non-free
part** (the argument in the proof of Corollary 5.4). -/
theorem restrictedTest_ne_neg {μ μ' : Fin j → Measure (E (n + 1))} (hμ : ∀ l, IsMass (μ l))
    (hμ' : ∀ l, IsMass (μ' l)) (h0 : ∀ x : Fin k → Examples.Sphere n, linTest μ hμ x ≠ 0)
    (h0' : ∀ x : Fin k → Examples.Sphere n, linTest μ' hμ' x ≠ 0)
    {x : Fin k → Examples.Sphere n} (hx : x ∉ freeConfig n k) :
    (restrictedTest μ hμ h0 x : testSpace j k) ≠
      -(restrictedTest μ' hμ' h0' x : testSpace j k) := by
  intro heq
  obtain ⟨r, s, -, ε, hε, hw⟩ := walsh_testMap_of_not_mem_freeConfig (j := j)
    (equatorPow_not_mem_freeConfig hx)
  set a := linTest μ hμ x
  set b := linTest μ' hμ' x
  rw [coe_restrictedTest, coe_restrictedTest] at heq
  have hcoord : ∀ l β, ‖a‖⁻¹ * testMap μ (equatorPow k n x) l β =
      -(‖b‖⁻¹ * testMap μ' (equatorPow k n x) l β) := fun l β => by
    have := congrArg (fun v : testSpace j k => (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))
      (l, β)) heq
    simpa [a, b, linTest, toTest_apply] using this
  have hpos : 0 < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (h0 x))
  have hpos' : 0 < ‖b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (h0' x))
  -- Every mass vanishes.
  have hzero : ∀ l, (μ l).real univ = 0 := by
    intro l
    have h1 := hw μ hμ l
    have h2 := hw μ' hμ' l
    have h3 : ‖a‖⁻¹ * (ε * (μ l).real univ) = -(‖b‖⁻¹ * (ε * (μ' l).real univ)) := by
      rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_left_comm, hcoord, mul_left_comm (‖b‖⁻¹), mul_neg]
    have h4 : ‖a‖⁻¹ * (μ l).real univ + ‖b‖⁻¹ * (μ' l).real univ = 0 := by
      rcases hε with rfl | rfl <;> linarith
    have := measureReal_nonneg (μ := μ l) (s := univ)
    have := measureReal_nonneg (μ := μ' l) (s := univ)
    nlinarith [mul_nonneg hpos.le (measureReal_nonneg (μ := μ l) (s := univ)),
      mul_nonneg hpos'.le (measureReal_nonneg (μ := μ' l) (s := univ))]
  apply h0 x
  apply Subtype.ext
  ext ⟨l, β⟩
  have hO := measureReal_mono (μ := μ l) (subset_univ
    (orthant (fun i => ((equatorPow k n x i : Examples.Sphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1 + 1)))) β)) (by have := (hμ l).1; exact measure_ne_top _ _)
  have hO' := measureReal_nonneg (μ := μ l)
    (s := orthant (fun i => ((equatorPow k n x i : Examples.Sphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1 + 1)))) β)
  rw [hzero l] at hO
  show testMap μ (equatorPow k n x) l β = 0
  simp only [testMap, hzero l, zero_div, sub_zero]
  linarith

/-! ### Masses without equipartitions by linear hyperplanes -/

/-- If the masses cannot be equiparted by `k` linear hyperplanes, their test map has no zeros on
the linear hyperplanes `Y_{d−1,k}`. -/
theorem linTest_ne_zero {μ : Fin j → Measure (E (n + 1))} (hμ : ∀ l, IsMass (μ l))
    (hlin : ¬ ∃ u : Fin k → E (n + 1), ∀ l, IsEquipartitionK (μ l) u 0)
    (x : Fin k → Examples.Sphere n) : linTest μ hμ x ≠ 0 := by
  intro h0
  set y := equatorPow k n x
  have hx : testMap μ y = 0 := by
    funext l β
    have := congrArg (fun v : testSpace j k => (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))
      (l, β)) h0
    simpa [linTest, toTest_apply] using this
  have := fun l => (hμ l).1
  rw [testMap_eq_zero_iff] at hx
  apply hlin
  by_cases hall : ∀ l, μ l univ = 0
  · refine ⟨fun _ => EuclideanSpace.single ⟨0, by omega⟩ 1, fun l => ⟨fun i => by simp,
      fun β γ => ?_⟩⟩
    rw [measure_mono_null (subset_univ _) (hall l), measure_mono_null (subset_univ _) (hall l)]
  push Not at hall
  obtain ⟨l₀, hl₀⟩ := hall
  have hlast : ∀ i, ((y i : Examples.Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1)))
      (Fin.last (n + 1)) = 0 := fun i => by
    simp [y, coe_equator, equatorVec_apply_last]
  have hnorm : ∀ i, hypNormal ((y i : Examples.Sphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1 + 1))) ≠ 0 := by
    intro i h0
    obtain ⟨β, hβ⟩ := exists_orthant_eq_empty_of_hypNormal_eq_zero
      (x := fun i => ((y i : Examples.Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))))
      (sphere_ne_zero (y i)) h0
    have := hx l₀ β
    rw [hβ, measureReal_empty] at this
    have hpos : 0 < (μ l₀).real univ := ENNReal.toReal_pos hl₀ (measure_ne_top _ _)
    have : (0 : ℝ) < (μ l₀).real univ / 2 ^ k := by positivity
    linarith
  refine ⟨fun i => hypNormal ((y i : Examples.Sphere (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1 + 1))), fun l => ⟨hnorm, fun β γ => ?_⟩⟩
  have hO : ∀ β, affineOrthant (fun i => hypNormal ((y i : Examples.Sphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1 + 1)))) 0 β =
      orthant (fun i => ((y i : Examples.Sphere (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1 + 1)))) β := fun β => by
    ext z
    simp [affineOrthant, orthant, hypValue, hlast]
  rw [hO, hO, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ (orthant _ γ)), hx l β, hx l γ]

/-! ### Theorem 5.3 and Corollary 5.4 -/

/-- **Theorem 5.3 of arXiv:1502.02975** (Kushkuley and Balanov) for `M = Y_{d−1,k} = (S^n)^k`,
`n ≥ 2`, and `G = W_k` acting on `S(U_k^{⊕j})`, `k(d − 1) = (2^k − 1) j − 1`: if two `W_k`-maps
`φ, ψ : (S^n)^k → S(U_k^{⊕j})` are never antipodal on the non-free part `N` (so that the
normalized straight-line homotopy is a `W_k`-homotopy on `N`), then
`deg φ ≡ deg ψ mod |W_k| = 2^k k!`, for all orientations. The general version for linear actions
on `(S^m)^k` is `TopComb.EquivHopf.card_dvd_degree_sub`. -/
theorem theorem_5_3 [NeZero j] [NeZero k] (hn : 2 ≤ n) (hdim : k * n = (2 ^ k - 1) * j - 1)
    (o : HomologicalOrientation (Fin k → Examples.Sphere n) (Fin k → EuclideanSpace ℝ (Fin n))
      (k * n))
    (o' : HomologicalOrientation (testSphere j k) (EuclideanSpace ℝ (Fin ((2 ^ k - 1) * j - 1)))
      (k * n))
    (φ ψ : C(Fin k → Examples.Sphere n, testSphere j k))
    (hφ : ∀ g x, (φ (wkAct g x) : testSpace j k) = wkTest j k g (φ x))
    (hψ : ∀ g x, (ψ (wkAct g x) : testSpace j k) = wkTest j k g (ψ x))
    (hN : ∀ x, x ∉ freeConfig n k → (φ x : testSpace j k) ≠ -(ψ x : testSpace j k)) :
    ((2 ^ k * k.factorial : ℕ) : ℤ) ∣
      o.degree o' (finrank_spherePowModel k n) φ - o.degree o' (finrank_spherePowModel k n) ψ :=
  card_wk_dvd_degree_sub hn hdim.symm rfl o _ o' φ ψ hφ hψ hN

theorem add_three_le_two_pow {k : ℕ} (hk : 3 ≤ k) : k + 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

theorem le_ramosBound_of_dim (hk : 1 ≤ k) (hdim : k * n = (2 ^ k - 1) * j - 1)
    (hj1 : 1 ≤ (2 ^ k - 1) * j) : n + 1 ≤ ramosBound j k := by
  have h : j * (2 ^ k - 1) = k * n + 1 := by rw [mul_comm]; omega
  rw [ramosBound, h, Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ (by exact_mod_cast hk)]
  push_cast
  linarith

/-- **Corollary 5.4 of arXiv:1502.02975** (with `d = n + 1`). Let `k(d − 1) = (2^k − 1) j − 1` and
`d ∤ k(d − 1)`, and let `μ` be `j` masses on `ℝ^d` that cannot be equiparted by `k` linear
hyperplanes, with normalized test map `φ̃ : Y_{d−1,k} → S(U_k^{⊕j})` on the linear hyperplanes. If
`deg φ̃ ≢ 0 mod 2^k k!` (for some orientations), then `Δ(j, k) = d`. -/
theorem corollary_5_4 [NeZero j] [NeZero k] (hdim : k * n = (2 ^ k - 1) * j - 1)
    (hdiv : ¬ (n + 1) ∣ k * n) {μ : Fin j → Measure (E (n + 1))} (hμ : ∀ l, IsMass (μ l))
    (hlin : ¬ ∃ u : Fin k → E (n + 1), ∀ l, IsEquipartitionK (μ l) u 0)
    (o : HomologicalOrientation (Fin k → Examples.Sphere n) (Fin k → EuclideanSpace ℝ (Fin n))
      (k * n))
    (o' : HomologicalOrientation (testSphere j k) (EuclideanSpace ℝ (Fin ((2 ^ k - 1) * j - 1)))
      (k * n))
    (hdeg : ¬ ((2 ^ k * k.factorial : ℕ) : ℤ) ∣
      o.degree o' (finrank_spherePowModel k n) (restrictedTest μ hμ (linTest_ne_zero hμ hlin))) :
    massDelta j k = n + 1 := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (NeZero.ne j)
  have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (NeZero.ne k) 2
  have hj1 : 1 ≤ (2 ^ k - 1) * j := Nat.mul_le_mul (by omega : 1 ≤ 2 ^ k - 1) hj
  rcases lt_or_ge n 2 with hn | hn
  · -- `d ≤ 2`: `d ∤ k(d − 1)` leaves `k = 1`, `j = 2`, and `Δ(2, 1) = 2`.
    interval_cases n
    · exact absurd (one_dvd _) hdiv
    · have hk1 : k = 1 := by
        by_contra hk1
        rcases lt_or_ge k 3 with hk3 | hk3
        · have : k = 2 := by omega
          subst this
          exact hdiv (by norm_num)
        · have h3 := add_three_le_two_pow hk3
          have : 2 ^ k - 1 ≤ (2 ^ k - 1) * j := Nat.le_mul_of_pos_right _ hj
          omega
      subst hk1
      have hj2 : j = 2 := by simp at hdim; omega
      subst hj2
      exact massDelta_one (by norm_num)
  · refine massDelta_eq_of_le_ramosBound hk ?_ (le_ramosBound_of_dim hk hdim hj1)
    intro μ' hμ'
    by_contra hno
    have hno' : ¬ ∃ u : Fin k → E (n + 1), ∀ l, IsEquipartitionK (μ' l) u 0 :=
      fun ⟨u, hu⟩ => hno ⟨u, 0, hu⟩
    have hfull : ∀ y : Fin k → Examples.Sphere (n + 1), testMap μ' y ≠ 0 := fun y hy =>
      hno (exists_isEquipartitionK_of_testMap_eq_zero (by omega) hμ' hy)
    have hcont : Continuous fun y : Fin k → Examples.Sphere (n + 1) =>
        (⟨toTest (testMap μ' y), mem_testSpace.2 fun l =>
          (isWkMapOn_testMap hμ').sum_eq_zero _ (mem_univ _) l⟩ : testSpace j k) := by
      have h : Continuous (testMap (k := k) μ') :=
        continuousOn_univ.1 (isWkMapOn_testMap hμ').continuousOn
      refine Continuous.subtype_mk ?_ _
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
        (continuous_apply p.2).comp ((continuous_apply p.1).comp h))
    -- The `W_k`-map `ψ : Y_{d,k} → S(U_k^{⊕j})` of the masses `μ'`, and its restriction.
    let ψ : C(Fin k → Examples.Sphere (n + 1), testSphere j k) :=
      (BoundaryDegree.radial (testSpace j k)).comp
        ⟨fun y => ⟨⟨toTest (testMap μ' y), mem_testSpace.2 fun l =>
          (isWkMapOn_testMap hμ').sum_eq_zero _ (mem_univ _) l⟩, fun h =>
            hfull y (by
              funext l β
              have := congrArg (fun v : testSpace j k =>
                (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) (l, β)) h
              simpa [toTest_apply] using this)⟩, hcont.subtype_mk _⟩
    have hψ : ψ.comp (equatorPow k n) = restrictedTest μ' hμ' (linTest_ne_zero hμ' hno') := rfl
    have hdeg0 : o.degree o' (finrank_spherePowModel k n)
        (restrictedTest μ' hμ' (linTest_ne_zero hμ' hno')) = 0 := by
      rw [← hψ]
      exact lemma_5_2' hdim (Nat.mul_le_mul hk (by omega : 1 ≤ n)) o o' ψ
    have h53 := theorem_5_3 hn hdim o o' (restrictedTest μ hμ (linTest_ne_zero hμ hlin))
      (restrictedTest μ' hμ' (linTest_ne_zero hμ' hno'))
      (restrictedTest_wkAct μ hμ _) (restrictedTest_wkAct μ' hμ' _)
      (fun x hx => restrictedTest_ne_neg hμ hμ' _ _ hx)
    rw [hdeg0, sub_zero] at h53
    exact hdeg h53

end GHRTopology
