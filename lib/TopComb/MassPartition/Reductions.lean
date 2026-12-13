module

public import TopComb.MassPartition.Masses

/-!
# Reductions for `Δ(j, k)`

* `IsMass.sum_measure_affineOrthant`: the `2^k` orthants of `k` affine hyperplanes carry the whole
  mass;
* `IsEquipartitionK.le`: `k` affine hyperplanes can equipartition a nonzero mass on `ℝ^d` only if
  `k ≤ d` (the `2^k` open orthants are all nonempty, while the values of the `k` affine functions
  lie in an affine subspace of dimension at most `d`); `le_massDelta`: `k ≤ Δ(j, k)` for `j ≥ 1`;
* `MassEquipartPropK.of_two_mul`, `massDelta_succ_le_two_mul`: the reduction
  `Δ(j, k + 1) ≤ Δ(2j, k)` used by Hadwiger and Ramos (display (3.1) of P. V. M. Blagojević,
  F. Frick, A. Haase, G. M. Ziegler, *Topology of the Grünbaum–Hadwiger–Ramos hyperplane mass
  partition problem*, arXiv:1502.02975): bisect the `j` masses by one hyperplane (ham sandwich),
  restrict them to the two open half-spaces and equipartition the `2j` restrictions by `k`
  hyperplanes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k : ℕ}

/-! ### The orthants carry the whole mass -/

theorem measurableSet_affineOrthant (u : Fin k → E d) (a : Fin k → ℝ) (β : Fin k → ZMod 2) :
    MeasurableSet (affineOrthant u a β) := by
  rw [affineOrthant_eq_orthant]
  exact measurableSet_orthant _ β

theorem hypPoint_ne_zero {u : E d} (hu : u ≠ 0) (a : ℝ) : hypPoint u a ≠ 0 := by
  intro h0
  apply hu
  ext m
  have := congrArg (fun p : EuclideanSpace ℝ (Fin (d + 1)) => p (Fin.castSucc m)) h0
  simpa [hypPoint] using this

/-- If the boundaries of `k` oriented hyperplanes of `S^d` (at infinity or not) are null, the open
orthants carry the whole measure. -/
theorem sum_measure_orthant_of_null {μ : Measure (E d)} (x : Fin k → EuclideanSpace ℝ (Fin (d + 1)))
    (hx : ∀ i, μ {y | hypValue (x i) y = 0} = 0) :
    ∑ β, μ (orthant x β) = μ univ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun β => orthant x β) :=
    fun β γ h => disjoint_orthant x h
  have hunion : μ (⋃ β, orthant x β) = ∑ β, μ (orthant x β) := by
    rw [measure_iUnion hdisj (measurableSet_orthant x), tsum_fintype]
  have hnull : μ (⋃ β, orthant x β)ᶜ = 0 := by
    refine measure_mono_null (t := ⋃ i, {y | hypValue (x i) y = 0}) ?_ (measure_iUnion_null hx)
    intro y hy
    by_contra h
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at h
    exact hy (mem_iUnion.mpr (existsUnique_mem_orthant x h).exists)
  rw [← hunion, ← measure_add_measure_compl (MeasurableSet.iUnion (measurableSet_orthant x)),
    hnull, add_zero]

/-- For a mass, the open orthants of `k` oriented hyperplanes of `S^d` carry the whole mass. -/
theorem IsMass.sum_measure_orthant {μ : Measure (E d)} (hμ : IsMass μ)
    {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0) :
    ∑ β, μ (orthant x β) = μ univ :=
  sum_measure_orthant_of_null x fun i => hμ.measure_hypValue_eq_zero (hx i)

/-- For a mass, the open orthants of `k` affine hyperplanes carry the whole mass. -/
theorem IsMass.sum_measure_affineOrthant {μ : Measure (E d)} (hμ : IsMass μ)
    {u : Fin k → E d} (hu : ∀ i, u i ≠ 0) (a : Fin k → ℝ) :
    ∑ β, μ (affineOrthant u a β) = μ univ := by
  simp_rw [affineOrthant_eq_orthant]
  exact hμ.sum_measure_orthant fun i => hypPoint_ne_zero (hu i) _

/-- In an equipartition of a mass by `k` hyperplanes, `2^k` times the mass of any orthant is the
total mass. -/
theorem IsEquipartitionK.two_pow_mul {μ : Measure (E d)} (hμ : IsMass μ) {u : Fin k → E d}
    {a : Fin k → ℝ} (h : IsEquipartitionK μ u a) (β : Fin k → ZMod 2) :
    2 ^ k * μ (affineOrthant u a β) = μ univ := by
  rw [← hμ.sum_measure_affineOrthant h.1 a]
  simp only [h.2 _ β, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul]
  norm_cast

/-! ### Equipartitions need `k ≤ d` -/

/-- **`k` hyperplanes equipartition a nonzero mass on `ℝ^d` only if `k ≤ d`.** All `2^k` open
orthants are nonempty; for `k > d` the normals satisfy a nontrivial linear relation
`∑ cᵢ uᵢ = 0`, so `∑ cᵢ (⟪uᵢ, y⟫ − aᵢ)` is constant, but it is positive on one orthant and negative
on the opposite one. -/
theorem IsEquipartitionK.le {μ : Measure (E d)} (hμ : IsMass μ) (h0 : μ univ ≠ 0)
    {u : Fin k → E d} {a : Fin k → ℝ} (h : IsEquipartitionK μ u a) : k ≤ d := by
  by_contra hlt
  push Not at hlt
  -- every orthant is nonempty
  have hne : ∀ β, (affineOrthant u a β).Nonempty := by
    intro β
    by_contra hβ
    rw [not_nonempty_iff_eq_empty] at hβ
    have := h.two_pow_mul hμ β
    rw [hβ, measure_empty, mul_zero] at this
    exact h0 this.symm
  -- a nontrivial relation between the normals
  have hli : ¬ LinearIndependent ℝ u := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace] at this
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  have hconst : ∀ y, ∑ i, c i * (inner ℝ (u i) y - a i) = -∑ i, c i * a i := by
    intro y
    have : ∑ i, c i * inner ℝ (u i) y = inner ℝ (∑ i, c i • u i) y := by
      rw [sum_inner]
      simp [inner_smul_left]
    simp only [mul_sub, Finset.sum_sub_distrib, this, hc, inner_zero_left, zero_sub]
  -- the orthant on the side `sign cᵢ` of every hyperplane, and the opposite one
  let β : Fin k → ZMod 2 := fun i => if 0 ≤ c i then 0 else 1
  have hcβ : ∀ i, c i = |c i| * walshSign (β i) := fun i => by
    simp only [β]
    split_ifs with hc0
    · rw [walshSign_zero, abs_of_nonneg hc0, mul_one]
    · rw [walshSign_one, abs_of_neg (not_le.mp hc0)]; ring
  have hf : ∀ y, ∑ i, c i * (inner ℝ (u i) y - a i) =
      ∑ i, |c i| * (walshSign (β i) * (inner ℝ (u i) y - a i)) := fun y =>
    Finset.sum_congr rfl fun i _ => by
      have := hcβ i
      calc c i * (inner ℝ (u i) y - a i)
          = (|c i| * walshSign (β i)) * (inner ℝ (u i) y - a i) := by rw [← this]
        _ = _ := by ring
  obtain ⟨y, hy⟩ := hne β
  obtain ⟨y', hy'⟩ := hne (β + fun _ => 1)
  have h1 : 0 < ∑ i, |c i| * (walshSign (β i) * (inner ℝ (u i) y - a i)) :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hi₀) (hy i₀))
      (Finset.single_le_sum (fun i _ => mul_nonneg (abs_nonneg _) (hy i).le)
        (Finset.mem_univ i₀))
  have hy'' : ∀ i, walshSign (β i) * (inner ℝ (u i) y' - a i) < 0 := fun i => by
    have := hy' i
    rw [Pi.add_apply, walshSign_add_one] at this
    linarith
  have h2 : ∑ i, |c i| * (walshSign (β i) * (inner ℝ (u i) y' - a i)) < 0 := by
    have : 0 < ∑ i, -(|c i| * (walshSign (β i) * (inner ℝ (u i) y' - a i))) :=
      lt_of_lt_of_le (neg_pos.mpr (mul_neg_of_pos_of_neg (abs_pos.mpr hi₀) (hy'' i₀)))
        (Finset.single_le_sum (f := fun i => -(|c i| * (walshSign (β i) *
          (inner ℝ (u i) y' - a i)))) (fun i _ => neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hy'' i).le)) (Finset.mem_univ i₀))
    rw [Finset.sum_neg_distrib, neg_pos] at this
    exact this
  rw [← hf, hconst] at h1 h2
  linarith

/-- `k ≤ ⌈j (2^k − 1)/k⌉` for `j ≥ 1`. -/
theorem le_ramosBound {j : ℕ} (hj : 1 ≤ j) : k ≤ ramosBound j k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  by_contra hlt
  push Not at hlt
  have h := (ramosBound_le_iff (j := j) (d := k - 1) hk).mp (by omega)
  -- `k (k − 1) < 2^k − 1 ≤ (2^k − 1) j`
  have hpow : ∀ n : ℕ, 1 ≤ n → n * (n - 1) + 2 ≤ 2 ^ n ∧ 2 * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simp
      · obtain ⟨ih1, ih2⟩ := ih hn'
        rw [pow_succ]
        simp only [Nat.add_sub_cancel]
        have : n * (n - 1) + 2 * n = (n + 1) * n := by
          cases n with
          | zero => omega
          | succ n => simp only [Nat.add_sub_cancel]; ring
        omega
  have := (hpow k hk).1
  have : 2 ^ k - 1 ≤ (2 ^ k - 1) * j := Nat.le_mul_of_pos_right _ hj
  omega

/-- **`k ≤ Δ(j, k)`** for `j ≥ 1` (from the bound of Avis and Ramos). -/
theorem le_massDelta {j : ℕ} (hj : 1 ≤ j) : k ≤ massDelta j k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  exact (le_ramosBound hj).trans (ramosBound_le_massDelta j hk)

/-! ### The reduction `Δ(j, k + 1) ≤ Δ(2j, k)` -/

/-- The restriction of a mass is a mass. -/
theorem IsMass.restrict {μ : Measure (E d)} (hμ : IsMass μ) (s : Set (E d)) :
    IsMass (μ.restrict s) := by
  have := hμ.1
  exact ⟨inferInstance, fun u hu a =>
    le_antisymm ((Measure.restrict_apply_le s _).trans (hμ.2 u hu a).le) bot_le⟩

/-- The orthants of `k + 1` hyperplanes: the half-space of the first, intersected with an orthant of
the others. -/
theorem affineOrthant_cons (u₀ : E d) (u : Fin k → E d) (a₀ : ℝ) (a : Fin k → ℝ)
    (β : Fin (k + 1) → ZMod 2) :
    affineOrthant (Fin.cons u₀ u) (Fin.cons a₀ a) β =
      affineOrthant (fun _ : Fin 1 => u₀) (fun _ => a₀) (fun _ => β 0) ∩
        affineOrthant u a (Fin.tail β) := by
  ext y
  simp only [affineOrthant, mem_ofPred_eq, mem_inter_iff, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail, forall_const]

/-- **The reduction of Hadwiger and Ramos** (display (3.1) of arXiv:1502.02975): if any `2j`
masses on `ℝ^d` have a common equipartition by `k ≥ 1` hyperplanes, then any `j` masses on `ℝ^d`
have one by `k + 1` hyperplanes. Bisect the `j` masses by one hyperplane (the ham sandwich
theorem; `d ≥ j` by the bound of Avis and Ramos) and equipartition the `2j` restrictions to the two
open half-spaces. -/
theorem MassEquipartPropK.of_two_mul {j : ℕ} (hk : 1 ≤ k) (h : MassEquipartPropK (2 * j) k d) :
    MassEquipartPropK j (k + 1) d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact massEquipartPropK_zero _ _
  have hjd : j ≤ d := by
    have h1 := h.avis_ramos
    have h2 : k ≤ 2 ^ k - 1 := by have := Nat.lt_two_pow_self (n := k); omega
    have h3 : k * (2 * j) ≤ (2 ^ k - 1) * (2 * j) := Nat.mul_le_mul_right _ h2
    nlinarith
  intro μ hμ
  -- bisect all masses
  obtain ⟨u₀, a₀, h₀⟩ := (massEquipartPropK_ham_sandwich hj).mono hjd μ hμ
  let H : ZMod 2 → Set (E d) := fun b =>
    affineOrthant (fun _ : Fin 1 => u₀ 0) (fun _ => a₀ 0) (fun _ => b)
  have hu₀ : (fun _ : Fin 1 => u₀ 0) = u₀ := funext fun i => by rw [Subsingleton.elim i 0]
  have ha₀ : (fun _ : Fin 1 => a₀ 0) = a₀ := funext fun i => by rw [Subsingleton.elim i 0]
  have hH : ∀ l b, μ l (H b) = μ l (H 0) := fun l b => by
    simp only [H, hu₀, ha₀]
    exact (h₀ l).2 _ _
  have hHmeas : ∀ b, MeasurableSet (H b) := fun b => measurableSet_affineOrthant _ _ _
  -- the `2j` restrictions
  let ν : Fin (2 * j) → Measure (E d) := fun i =>
    (μ (finProdFinEquiv.symm i).2).restrict (H ((finProdFinEquiv.symm i).1 : ZMod 2))
  obtain ⟨u, a, hua⟩ := h ν fun i => (hμ _).restrict _
  have hu0 : u₀ 0 ≠ 0 := (h₀ ⟨0, hj⟩).1 0
  refine ⟨Fin.cons (u₀ 0) u, Fin.cons (a₀ 0) a, fun l => ⟨fun i => ?_, fun β γ => ?_⟩⟩
  · refine Fin.cases hu0 (fun i => ?_) i
    simpa using (hua ⟨0, by omega⟩).1 i
  -- the orthant `β` of `μ l` is the orthant `tail β` of the restriction to `H (β 0)`
  have hres : ∀ β : Fin (k + 1) → ZMod 2, μ l (affineOrthant (Fin.cons (u₀ 0) u)
      (Fin.cons (a₀ 0) a) β) = ν (finProdFinEquiv ((β 0 : Fin 2), l))
        (affineOrthant u a (Fin.tail β)) := fun β => by
    simp only [ν, Equiv.symm_apply_apply]
    rw [Measure.restrict_apply (measurableSet_affineOrthant _ _ _), affineOrthant_cons,
      inter_comm]
  -- in each restriction all orthants have mass `μ l (H b) / 2^k`, and `μ l (H b)` does not
  -- depend on `b`
  have hval : ∀ β : Fin (k + 1) → ZMod 2, 2 ^ k * μ l (affineOrthant (Fin.cons (u₀ 0) u)
      (Fin.cons (a₀ 0) a) β) = μ l (H 0) := fun β => by
    rw [hres, (hua _).two_pow_mul ((hμ _).restrict _), Measure.restrict_apply_univ]
    simp only [Equiv.symm_apply_apply]
    exact hH l _
  have h2 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact (ENNReal.mul_right_inj h2 h2').mp ((hval β).trans (hval γ).symm)

/-- **`Δ(j, k + 1) ≤ Δ(2j, k)`** for `k ≥ 1` (display (3.1) of arXiv:1502.02975). -/
theorem massDelta_succ_le_two_mul (j : ℕ) (hk : 1 ≤ k) :
    massDelta j (k + 1) ≤ massDelta (2 * j) k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [massDelta_zero]; exact Nat.zero_le _
  exact Nat.sInf_le ((massEquipartPropK_massDelta (by omega)).of_two_mul hk)

end TopComb.MassPartition
