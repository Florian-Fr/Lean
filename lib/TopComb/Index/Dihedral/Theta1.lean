module

public import TopComb.Index.Dihedral.Theta0
public import TopComb.Index.Dihedral.Signs
public import TopComb.Index.Dihedral.Transfer

@[expose] public section

/-!
# The contradiction on the cell `θ₁`

For `2(n + 1) = 3m + 2e + 1` (so `m` is odd) and `c = n + 1 − e` even, a reference map with the
hypotheses `IsReference₁` forces a zero of every shielded `D₄`-map on `(S^{n+1})²`
(`exists_zero_of_isReference₁`; arXiv:1509.02959, Section 4, `ℓ = 1`; arXiv:1502.02975,
Theorem 5.1).
The form `exists_zero_of_isReference₁_of_homotopy` uses any `IsJoinHomotopy` from the joined
reference map to the joined test map, without a sign condition on the test map.

Suppose a `D₄`-map `(F, G)` has no zero. As on `θ₀`, a join homotopy `H` (`IsJoinHomotopy`; for
shielded maps the homotopy `homotopy`) from the joined reference map to the joined map of `(F, G)`
has a positive margin on the non-free part, at time `1`, and at time `0` on the walls of `θ₁`; it is
moved by less than a fraction of the margin to an equivariant homotopy with no zeros on the corner
`{x₀ = x₁ = y₀ = 0}` and the three separators `{x₀ = y₀ = 0, y₁ ∈ {0, ±x₁}}` for `t ∈ [0, 1]` (each
cut out by three linear equations, of dimension `2n + 1` below the dimension `2n + 2` of the
target). Its degree at time `0` on `θ₁` is divisible by four (`four_dvd_degree_cell₁`, the signs of
the target from `det_tgtNeg` and `det_tgtSwap`), and by Rouché's comparison and the orientation
transfer (`brouwerDegree_cell₁_eq`) it is `±` the degree in the graph chart, which is `2 mod 4`.
-/

noncomputable section

open Set Real TauCeti Module Metric

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- Three linear functionals as a map to `ℝ³`. -/
def tripleL (ℓ₀ ℓ₁ ℓ₂ : Amb n →ₗ[ℝ] ℝ) : Amb n →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![ℓ₀, ℓ₁, ℓ₂]

theorem mem_ker_tripleL {ℓ₀ ℓ₁ ℓ₂ : Amb n →ₗ[ℝ] ℝ} {z : Amb n} :
    z ∈ LinearMap.ker (tripleL ℓ₀ ℓ₁ ℓ₂) ↔ ℓ₀ z = 0 ∧ ℓ₁ z = 0 ∧ ℓ₂ z = 0 := by
  simp only [LinearMap.mem_ker, tripleL, funext_iff, LinearMap.pi_apply, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply, IsEmpty.forall_iff, and_true]

theorem surjective_tripleL {ℓ₀ ℓ₁ ℓ₂ : Amb n →ₗ[ℝ] ℝ} (z₀ z₁ z₂ : Amb n)
    (h : ∀ i j : Fin 3, (![ℓ₀, ℓ₁, ℓ₂] i) (![z₀, z₁, z₂] j) = if i = j then 1 else 0) :
    Function.Surjective (tripleL ℓ₀ ℓ₁ ℓ₂) := fun c => ⟨c 0 • z₀ + c 1 • z₁ + c 2 • z₂, by
  ext i
  have h0 := h i 0
  have h1 := h i 1
  have h2 := h i 2
  fin_cases i <;> simp_all [tripleL]⟩

/-- The kernel of a surjection `Amb (n + 1) → ℝ³` has dimension `2n + 1`. -/
theorem finrank_ker_of_surjective₃ {L : Amb (n + 1) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hL : Function.Surjective L) : finrank ℝ (LinearMap.ker L) = 2 * n + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_amb] at h
  simp at h
  omega

/-- `[0, 1] × (ker ∩ join)` has small images, for three independent functionals. -/
theorem dimH_image_ker₃_lt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hY : finrank ℝ Y = 2 * n + 2) {ℓ₀ ℓ₁ ℓ₂ : Amb (n + 1) →ₗ[ℝ] ℝ}
    (hsurj : Function.Surjective (tripleL ℓ₀ ℓ₁ ℓ₂)) {g : ℝ × Amb (n + 1) → Y}
    (hg : Differentiable ℝ g) :
    dimH (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker (tripleL ℓ₀ ℓ₁ ℓ₂) ∧ jn z = 1})) <
      finrank ℝ Y := by
  refine (dimH_image_Icc_prod_le _ hg).trans_lt ?_
  rw [finrank_ker_of_surjective₃ hsurj, hY]
  exact_mod_cast Nat.lt_succ_self _

/-- The unit vector of the coordinate `z i k`. -/
def unitAmb (n : ℕ) (i : Fin 2) (k : Fin (n + 1)) : Amb n :=
  fun i' => if i' = i then EuclideanSpace.single k 1 else 0

theorem coordL_unitAmb (i i' : Fin 2) (k k' : Fin (n + 1)) :
    coordL n i k (unitAmb n i' k') = if i = i' ∧ k = k' then 1 else 0 := by
  simp only [coordL_apply, unitAmb]
  by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

theorem neg_one_pow_eq_of_mod {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [← Nat.mod_add_div a 2, ← Nat.mod_add_div b 2, pow_add, pow_add, pow_mul, pow_mul, h]
  simp

/-- **The contradiction on `θ₁`.** If `2(n + 1) = 3m + 2e + 1`, `n + e` is odd (`c` even), and a
reference `(φ, ψ)` satisfies `IsReference₁`, then every `D₄`-map `(F, G)` on `(S^{n+1})²`
with a nonvanishing join homotopy has a zero. This is the relative obstruction argument of
arXiv:1509.02959, Section 4. -/
theorem exists_zero_of_isReference₁_of_homotopy (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1)
    (hc : Odd (n + e)) {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (href : IsReference₁ hdim φ ψ)
    {F : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ} {G : Pt (n + 1) → Fin 2 → Fin e → ℝ}
    (hFG : IsD4Map F G) {H : ℝ × Amb (n + 1) → Tgt m e}
    (hH : IsJoinHomotopy φ F ψ G H) : ∃ x, x ∈ zeroSet F G := by
  by_contra hno
  push Not at hno
  have hmodd : Odd m := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨k, hk⟩ := h
    omega
  have hm : 0 < m := hmodd.pos
  have hfr : finrank ℝ (Tgt m e) = finrank ℝ (ℝ × Dom n) := by
    rw [finrank_tgt, finrank_cellSp]; omega
  let ι : Tgt m e ≃L[ℝ] (ℝ × Dom n) := ContinuousLinearEquiv.ofFinrankEq hfr
  have hι : ∀ x, ‖x‖ ≤ (1 + ‖(ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e)‖) * ‖ι x‖ := fun x => by
    have := (ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e).le_opNorm (ι x)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    nlinarith [norm_nonneg (ι x)]
  set D := dihedralAct (n + 1) m e
  have hHc : Continuous H := hH.continuous
  have hHe : D.Equivariant H := hH.equivariant
  set J : Set (Amb (n + 1)) := {z | jn z = 1}
  have hJ : IsCompact J := isCompact_join
  set NF : Set (Amb (n + 1)) := {z | z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0}
  set W : Set (Amb (n + 1)) :=
    {z | z 0 0 = 0 ∧ 0 ≤ z 0 1 ∧ 0 ≤ z 1 0 ∧ (z 0 1 = 0 ∨ z 1 0 = 0)}
  have hc' (i : Fin 2) (k : Fin (n + 2)) : Continuous fun z : Amb (n + 1) => z i k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ).continuous.comp
      (continuous_apply i)
  have hNF : IsClosed NF :=
    (isClosed_eq (continuous_apply 0) continuous_const).union
      ((isClosed_eq (continuous_apply 1) continuous_const).union
        ((isClosed_eq (continuous_apply 1) (continuous_apply 0)).union
          (isClosed_eq (continuous_apply 1) (continuous_apply 0).neg)))
  have hW : IsClosed W :=
    (isClosed_eq (hc' 0 0) continuous_const).inter
      ((isClosed_le continuous_const (hc' 0 1)).inter
        ((isClosed_le continuous_const (hc' 1 0)).inter
          ((isClosed_eq (hc' 0 1) continuous_const).union
            (isClosed_eq (hc' 1 0) continuous_const))))
  set Q : Set (ℝ × Amb (n + 1)) :=
    ({1} ×ˢ J) ∪ ({0} ×ˢ (J ∩ W)) ∪ (Icc (0 : ℝ) 1 ×ˢ (J ∩ NF))
  have hQ : IsCompact Q :=
    ((isCompact_singleton.prod hJ).union (isCompact_singleton.prod (hJ.inter_right hW))).union
      (isCompact_Icc.prod (hJ.inter_right hNF))
  have hQH : ∀ p ∈ Q, H p ≠ 0 := by
    rintro ⟨t, z⟩ ((⟨ht, hz⟩ | ⟨ht, hz, hzW⟩) | ⟨ht, hz, hzNF⟩)
    · rw [mem_singleton_iff] at ht; subst ht
      rw [show H (1, z) = joinMap F G z from hH.at_one z]
      intro h0
      exact hno _ ((joinMap_eq_zero_iff hFG.sum_eq_zero hz).1 h0).2
    · rw [mem_singleton_iff] at ht; subst ht
      rw [show H (0, z) = joinMap φ ψ z from hH.at_zero z]
      obtain ⟨a, b, c, d⟩ := hzW
      exact joinMap_ne_zero_of_wall href.isD4Map.sum_eq_zero href.notMem_wall hz a b c d
    · exact hH.nonfree ht hz hzNF
  obtain ⟨μ, hμ, hμQ⟩ := exists_margin hQ hHc.continuousOn hQH
  set C := (1 + ‖(ι : Tgt m e →L[ℝ] (ℝ × Dom n))‖) *
    (1 + ‖(ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e)‖)
  have hC : 1 ≤ C := by
    have := norm_nonneg (ι : Tgt m e →L[ℝ] (ℝ × Dom n))
    have := norm_nonneg (ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e)
    nlinarith
  set η := μ / (2 * C)
  have hη : 0 < η := by positivity
  have hημ : η < μ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  -- the strata
  set St : Set (Amb (n + 1)) := {z | jn z = 1 ∧ z 0 0 = 0 ∧
    ((z 0 1 = 0 ∧ z 1 0 = 0) ∨ (z 1 0 = 0 ∧ z 1 1 = 0) ∨ (z 1 0 = 0 ∧ z 1 1 = z 0 1) ∨
      (z 1 0 = 0 ∧ z 1 1 = -z 0 1))}
  have hSt : IsClosed St :=
    (isClosed_eq continuous_jn continuous_const).inter
      ((isClosed_eq (hc' 0 0) continuous_const).inter
        (((isClosed_eq (hc' 0 1) continuous_const).inter
            (isClosed_eq (hc' 1 0) continuous_const)).union
          (((isClosed_eq (hc' 1 0) continuous_const).inter
              (isClosed_eq (hc' 1 1) continuous_const)).union
            (((isClosed_eq (hc' 1 0) continuous_const).inter
                (isClosed_eq (hc' 1 1) (hc' 0 1))).union
              ((isClosed_eq (hc' 1 0) continuous_const).inter
                (isClosed_eq (hc' 1 1) (hc' 0 1).neg))))))
  have hStJ : IsCompact St := hJ.of_isClosed_subset hSt fun z hz => hz.1
  set S : Set (Amb (n + 1)) := Prod.snd '' {p ∈ Icc (0 : ℝ) 1 ×ˢ St | ‖H p‖ ≤ η}
  have hS : IsCompact S := ((isCompact_Icc.prod hStJ).inter_right
    (isClosed_le (continuous_norm.comp hHc) continuous_const)).image continuous_snd
  have hSSt : S ⊆ St := by rintro _ ⟨p, ⟨⟨_, hp⟩, _⟩, rfl⟩; exact hp
  have hfree : ∀ z ∈ S, D.Free z := by
    rintro _ ⟨⟨t, z⟩, ⟨⟨ht, hz⟩, hle⟩, rfl⟩
    have hnf : z ∉ NF := fun hzNF => by
      have := hμQ (t, z) (Or.inr ⟨ht, hz.1, hzNF⟩)
      linarith
    simp only [NF, mem_ofPred_eq, not_or] at hnf
    exact free_of_ne hnf.1 hnf.2.1 hnf.2.2.1 hnf.2.2.2
  -- the four strata are small
  have hY : finrank ℝ (Tgt m e) = 2 * n + 2 := by rw [finrank_tgt]; omega
  let c00 := coordL (n + 1) 0 0
  let c01 := coordL (n + 1) 0 1
  let c10 := coordL (n + 1) 1 0
  let c11 := coordL (n + 1) 1 1
  let u00 := unitAmb (n + 1) 0 0
  let u01 := unitAmb (n + 1) 0 1
  let u10 := unitAmb (n + 1) 1 0
  let u11 := unitAmb (n + 1) 1 1
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have hsurj₁ : Function.Surjective (tripleL c00 c01 c10) :=
    surjective_tripleL u00 u01 u10 fun i j => by
      fin_cases i <;> fin_cases j <;> simp [c00, c01, c10, u00, u01, u10, coordL_unitAmb, h10]
  have hsurj₂ : Function.Surjective (tripleL c00 c10 c11) :=
    surjective_tripleL u00 u10 u11 fun i j => by
      fin_cases i <;> fin_cases j <;> simp [c00, c11, c10, u00, u11, u10, coordL_unitAmb, h10]
  have hsurj₃ : Function.Surjective (tripleL c00 c10 (c11 - c01)) :=
    surjective_tripleL u00 u10 u11 fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [c00, c11, c10, c01, u00, u11, u10, coordL_unitAmb, h10]
  have hsurj₄ : Function.Surjective (tripleL c00 c10 (c11 + c01)) :=
    surjective_tripleL u00 u10 u11 fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [c00, c11, c10, c01, u00, u11, u10, coordL_unitAmb, h10]
  have hR : ∀ g : ℝ × Amb (n + 1) → Tgt m e, Differentiable ℝ g →
      Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ := by
    intro g hg
    apply dense_compl_of_dimH_lt_finrank
    have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ S) ⊆
        g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker (tripleL c00 c01 c10) ∧ jn z = 1}) ∪
          (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker (tripleL c00 c10 c11) ∧ jn z = 1}) ∪
            (g '' (Icc (0 : ℝ) 1 ×ˢ
                {z | z ∈ LinearMap.ker (tripleL c00 c10 (c11 - c01)) ∧ jn z = 1}) ∪
              g '' (Icc (0 : ℝ) 1 ×ˢ
                {z | z ∈ LinearMap.ker (tripleL c00 c10 (c11 + c01)) ∧ jn z = 1}))) := by
      rintro _ ⟨⟨t, z⟩, ⟨ht, hzS⟩, rfl⟩
      obtain ⟨hzJ, h0, h | h | h | h⟩ := hSSt hzS
      · exact Or.inl ⟨(t, z), ⟨ht, mem_ker_tripleL.2 ⟨h0, h.1, h.2⟩, hzJ⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨(t, z), ⟨ht, mem_ker_tripleL.2 ⟨h0, h.1, h.2⟩, hzJ⟩, rfl⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨(t, z), ⟨ht, mem_ker_tripleL.2 ⟨h0, h.1, ?_⟩, hzJ⟩,
          rfl⟩))
        simp only [LinearMap.sub_apply, c11, c01, coordL_apply, sub_eq_zero]; exact h.2
      · refine Or.inr (Or.inr (Or.inr ⟨(t, z), ⟨ht, mem_ker_tripleL.2 ⟨h0, h.1, ?_⟩, hzJ⟩,
          rfl⟩))
        simp only [LinearMap.add_apply, c11, c01, coordL_apply]; rw [h.2]; ring
    refine (dimH_mono hsub).trans_lt ?_
    rw [dimH_union, dimH_union, dimH_union]
    exact max_lt (dimH_image_ker₃_lt hY hsurj₁ hg)
      (max_lt (dimH_image_ker₃_lt hY hsurj₂ hg)
        (max_lt (dimH_image_ker₃_lt hY hsurj₃ hg) (dimH_image_ker₃_lt hY hsurj₄ hg)))
  -- avoidance
  obtain ⟨H', hH'c, hH'e, hH'η, hH'S⟩ := D.exists_avoid hHc hHe hS hfree hR hη
  have hQ' : ∀ p ∈ Q, H' p ≠ 0 := fun p hp h0 => by
    have h1 := hμQ p hp
    have h2 := hH'η p
    rw [h0, zero_sub, norm_neg] at h2
    linarith
  have hSt' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ St, H' (t, z) ≠ 0 := by
    intro t ht z hz
    by_cases hzS : z ∈ S
    · exact hH'S t ht z hzS
    · have hgt : η < ‖H (t, z)‖ := by
        by_contra hle
        exact hzS ⟨(t, z), ⟨⟨ht, hz⟩, not_lt.1 hle⟩, rfl⟩
      intro h0
      have h2 := hH'η (t, z)
      rw [h0, zero_sub, norm_neg] at h2
      linarith
  -- the chart
  have hJc : ∀ u : ℝ × Dom n, u.2 ∈ closure (wallDom n) → jn (chart₁ u) = 1 := fun u hu =>
    jn_chart₁ (closure_wallDom_subset hu).2
  have hcosβ : ∀ v ∈ closure (wallDom n), 0 ≤ cos v.1 := fun v hv =>
    cos_nonneg_of_mem_Icc (closure_wallDom_subset hv).1
  have hcorner0 : ∀ α, ∀ v ∈ frontier (wallDom n), jn (chart₁ (α, v)) = 1 ∧
      chart₁ (α, v) 0 0 = 0 ∧ chart₁ (α, v) 0 1 = 0 ∧ chart₁ (α, v) 1 0 = 0 := by
    intro α v hv
    obtain ⟨hcl, hb⟩ := frontier_wallDom_subset v hv
    have hρ : rad v.2 * cos v.1 = 0 := by
      rcases hb with h | h | h
      · rw [h, cos_neg, cos_pi_div_two, mul_zero]
      · rw [h, cos_pi_div_two, mul_zero]
      · rw [rad_eq_zero h, zero_mul]
    refine ⟨jn_chart₁ hcl.2, chart₁_zero_zero _, ?_, ?_⟩
    · rw [chart₁_zero_one]; simp [hρ]
    · rw [chart₁_one_zero]; simp [hρ]
  have hcorner : ∀ α, ∀ v ∈ frontier (wallDom n), chart₁ (α, v) ∈ St := fun α v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := hcorner0 α v hv
    exact ⟨h1, h2, Or.inl ⟨h3, h4⟩⟩
  set Φ : ℝ → Amb (n + 1) → ℝ × Dom n := fun t z => ι (H' (t, z))
  have hΦ : ∀ t z, H' (t, z) ≠ 0 → Φ t z ≠ 0 := fun t z h => by
    simp only [Φ]; exact (ι.map_ne_zero_iff).2 h
  have hwall0 : ∀ v ∈ closure (wallDom n), chart₁ (0, v) ∈ W := fun v hv => by
    refine ⟨chart₁_zero_zero _, ?_, ?_, Or.inr ?_⟩
    · rw [chart₁_zero_one]; simp only [cos_zero, mul_one]
      exact mul_nonneg (rad_nonneg _) (hcosβ v hv)
    · rw [chart₁_one_zero]; simp
    · rw [chart₁_one_zero]; simp
  have hwall1 : ∀ v ∈ closure (wallDom n), chart₁ (π / 2, v) ∈ W := fun v hv => by
    refine ⟨chart₁_zero_zero _, ?_, ?_, Or.inl ?_⟩
    · rw [chart₁_zero_one]; simp
    · rw [chart₁_one_zero]; simp only [sin_pi_div_two, mul_one]
      exact mul_nonneg (rad_nonneg _) (hcosβ v hv)
    · rw [chart₁_zero_one]; simp
  have hcol : CollarHyp Φ chart₁ 0 (π / 2) (wallDom n) :=
    { lt := by linarith [pi_pos]
      isOpen := isOpen_wallDom
      isBounded := isBounded_wallDom
      continuous := ι.continuous.comp hH'c
      continuous_chart := continuous_chart₁
      one := fun α _ v hv => hΦ _ _ (hQ' _ (Or.inl (Or.inl ⟨rfl, hJc (α, v) hv⟩)))
      corner := fun t ht α _ v hv => hΦ _ _ (hSt' t ht _ (hcorner α v hv))
      wallLo := fun v hv => hΦ _ _ (hQ' _ (Or.inl (Or.inr ⟨rfl, hJc (0, v) hv, hwall0 v hv⟩)))
      wallHi := fun v hv =>
        hΦ _ _ (hQ' _ (Or.inl (Or.inr ⟨rfl, hJc (π / 2, v) hv, hwall1 v hv⟩))) }
  let T₀ : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n) := (ι.symm.trans (tgtNeg m e 0)).trans ι
  let T₁ : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n) := (ι.symm.trans (tgtNeg m e 1)).trans ι
  let Tτ : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n) := (ι.symm.trans (tgtSwap m e)).trans ι
  have heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z) := fun t z => by
    simp only [Φ, T₀, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg ι (hH'e.map_A₀ t z)
  have heq₁ : ∀ t z, Φ t (Function.update z 1 (-z 1)) = T₁ (Φ t z) := fun t z => by
    simp only [Φ, T₁, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg ι (hH'e.map_A₁ t z)
  have heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z) := fun t z => by
    simp only [Φ, Tτ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg ι (hH'e.map_Aτ t z)
  have hpe : (-1 : ℤ) ^ e = (-1) ^ (n + 1) := by
    obtain ⟨k, hk⟩ := hc
    exact neg_one_pow_eq_of_mod (by omega)
  have hpm : (-1 : ℤ) ^ (1 + m + e) = (-1) ^ (n + 1) := by
    obtain ⟨k, hk⟩ := hc
    obtain ⟨j, hj⟩ := hmodd
    exact neg_one_pow_eq_of_mod (by omega)
  have hT₀ : (SignType.sign (T₀ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1) := by
    rw [det_conj_clm, det_tgtNeg, sign_neg_one_pow, hpe]
  have hT₁ : (SignType.sign (T₁ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1) := by
    rw [det_conj_clm, det_tgtNeg, sign_neg_one_pow, hpe]
  have hTτ : (SignType.sign (Tτ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1) := by
    rw [det_conj_clm, det_tgtSwap, sign_neg_one_pow, hpm]
  have hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ wallDom n, (v.1 = 0 ∨ v.1 = π / 4 ∨ v.1 = -(π / 4)) →
      Φ t (chart₁ (0, v)) ≠ 0 := by
    intro t ht v hv hb
    refine hΦ _ _ (hSt' t ht _ ⟨hJc (0, v) (subset_closure hv), chart₁_zero_zero _, Or.inr ?_⟩)
    have hy0 : chart₁ (0, v) 1 0 = 0 := by rw [chart₁_one_zero]; simp
    rcases hb with h | h | h
    · refine Or.inl ⟨hy0, ?_⟩
      rw [chart₁_one_one]; simp [h]
    · refine Or.inr (Or.inl ⟨hy0, ?_⟩)
      rw [chart₁_one_one, chart₁_zero_one]; simp [h, cos_pi_div_four, sin_pi_div_four]
    · refine Or.inr (Or.inr ⟨hy0, ?_⟩)
      rw [chart₁_one_one, chart₁_zero_one]; simp [h, cos_pi_div_four, sin_pi_div_four]
  have hfour := four_dvd_degree_cell₁ hcol T₀ T₁ Tτ heq₀ heq₁ heqτ hT₀ hT₁ hTτ hsep
  -- Rouché's comparison with the joined reference map
  have hfront : ∀ u ∈ frontier (cellDom₁ n), (0, chart₁ u) ∈ Q := by
    intro u hu
    rcases frontier_Ioo_prod (by linarith [pi_pos]) u hu with ⟨_, hw⟩ | ⟨hα, hw⟩
    · obtain ⟨hJ', h0, h1, h2⟩ := hcorner0 u.1 u.2 hw
      exact Or.inl (Or.inr ⟨rfl, hJ', h0, h1.ge, h2.ge, Or.inl h1⟩)
    · obtain ⟨α, v⟩ := u
      simp only at hα hw
      rcases hα with rfl | rfl
      · exact Or.inl (Or.inr ⟨rfl, hJc _ hw, hwall0 v hw⟩)
      · exact Or.inl (Or.inr ⟨rfl, hJc _ hw, hwall1 v hw⟩)
  have hrou : brouwerDegree (fun u => ι (H (0, chart₁ u))) (cellDom₁ n) 0 =
      brouwerDegree (fun u => Φ 0 (chart₁ u)) (cellDom₁ n) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt isOpen_cellDom₁
      ((Metric.isBounded_Ioo _ _).prod isBounded_wallDom)
      (ι.continuous.comp (hHc.comp (continuous_const.prodMk continuous_chart₁))).continuousOn
      (ι.continuous.comp (hH'c.comp (continuous_const.prodMk continuous_chart₁))).continuousOn
      fun u hu => ?_
    have hm := hμQ _ (hfront u hu)
    have h1 := hι (H (0, chart₁ u))
    have h2 : ‖ι (H' (0, chart₁ u)) - ι (H (0, chart₁ u))‖ ≤
        ‖(ι : Tgt m e →L[ℝ] (ℝ × Dom n))‖ * η := by
      rw [← map_sub]
      exact ((ι : Tgt m e →L[ℝ] (ℝ × Dom n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hH'η _).le (norm_nonneg _))
    simp only [Φ, sub_zero]
    have hb := norm_nonneg (ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e)
    have ha := norm_nonneg (ι : Tgt m e →L[ℝ] (ℝ × Dom n))
    have hηC : 2 * C * η = μ := by simp only [η]; field_simp
    have hfu : μ ≤ (1 + ‖(ι.symm : (ℝ × Dom n) →L[ℝ] Tgt m e)‖) * ‖ι (H (0, chart₁ u))‖ :=
      hm.trans h1
    nlinarith
  have hH0 : (fun u => ι (joinMap φ ψ (chart₁ u))) = fun u => ι (H (0, chart₁ u)) :=
    funext fun u => by rw [show H (0, chart₁ u) = joinMap φ ψ (chart₁ u) from
      hH.at_zero _]
  obtain ⟨ε, hε, htr⟩ := brouwerDegree_cell₁_eq hdim ι
  have heq := htr φ ψ href.isD4Map.continuous_F href.isD4Map.continuous_G
    href.isD4Map.sum_eq_zero href.notMem_wall href.regular
  rw [hH0, hrou] at heq
  rw [heq] at hfour
  have hres := href.residue
  set d := brouwerDegree (fun v => crdSl hdim (coordMap φ ψ (slice₁ v))) (sliceDom₁ n) 0
  have h4 : (4 : ℤ) ∣ d := by
    rcases hε with rfl | rfl
    · simpa using hfour
    · simpa using hfour
  have := (Int.ModEq.dvd hres.symm)
  omega

/-- **The contradiction on `θ₁`.** If `2(n + 1) = 3m + 2e + 1`, `n + e` is odd (`c` even), and a
reference `(φ, ψ)` satisfies `IsReference₁`, then every shielded `D₄`-map `(F, G)` on
`(S^{n+1})²` has a zero. -/
theorem exists_zero_of_isReference₁ (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1)
    (hc : Odd (n + e)) {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (href : IsReference₁ hdim φ ψ)
    {F : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ} {G : Pt (n + 1) → Fin 2 → Fin e → ℝ}
    (hFG : IsD4Map F G) (hF : IsShielded F) : ∃ x, x ∈ zeroSet F G := by
  classical
  by_contra hno
  push Not at hno
  have hm : 0 < m := by omega
  obtain ⟨x, hx⟩ := exists_zero_of_isReference₁_of_homotopy hdim hc href hFG
    (isJoinHomotopy_shielded hm href.isD4Map hFG href.isShielded hF href.notMem_diag
      fun x _ => hno x)
  exact hno x hx

end TopComb.Dihedral
