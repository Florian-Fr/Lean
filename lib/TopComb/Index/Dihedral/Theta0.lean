module

public import TopComb.Index.Dihedral.HomotopyData
public import TopComb.Index.Dihedral.Count0
public import TopComb.Index.Dihedral.Strata

@[expose] public section

/-!
# The contradiction on the cell `θ₀`

The hypotheses on a reference map on the cell `θ₀` (`IsReference₀`) and the conclusion that every
shielded `D₄`-map has a zero (`exists_zero_of_isReference₀`), for the dimensions
`2n = 3m + 2e` of the two-hyperplane problem (arXiv:1509.02959, arXiv:1502.02975).
The form `exists_zero_of_isReference₀_of_homotopy` uses any `IsJoinHomotopy` from the joined
reference map to the joined test map, without a sign condition on the test map.

Suppose a `D₄`-map `(F, G)` has no zero. The joined maps of the reference `(φ, ψ)` and of `(F, G)`
are connected by a join homotopy `H` (`IsJoinHomotopy`; for shielded maps the homotopy `homotopy`),
which has no zeros on the non-free part of the join, at time `1`, and at time `0` on the two walls
of `θ₀`; let `μ` be a margin for this on the compact set `Q` of these points. The homotopy is moved
by less than a fraction of `μ` to an equivariant homotopy with no zeros on the corner
`{x₀ = y₀ = 0}` and on the two separators `{x₀ = 0, x₁ = 0}`, `{x₀ = y₀, x₁ = y₁}` for `t ∈ [0, 1]`
(`D4Act.exists_avoid`; the strata are cut out by two linear equations, `dimH_image_Icc_prod_le`).
The parity theorem on the cell (`even_degree_cell₀`) makes its degree at time `0` even; by Rouché's
comparison it equals the degree of the joined reference map, which is odd by the count
(`odd_degree_joinMap_cell₀`).
-/

noncomputable section

open Set Real TauCeti Module Metric

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- **Reference hypotheses on the cell `θ₀`.** A shielded `D₄`-map with no zeros on the diagonal
`x₁ = x₀` and on the walls `x₀ = 0 ≤ y₀`, `0 ≤ x₀ = y₀` of the region `{0 < x₀ < y₀}`, whose
zeros in the region are finitely many, odd in number, and points at which the Walsh coordinates
form a local homeomorphism. -/
structure IsReference₀ (φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ : Pt n → Fin 2 → Fin e → ℝ) : Prop where
  isD4Map : IsD4Map φ ψ
  isShielded : IsShielded φ
  notMem_diag : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ
  notMem_wall : ∀ p : Pt n, 0 ≤ (p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 →
    (p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 ≤ (p 1 : EuclideanSpace ℝ (Fin (n + 1))) 0 →
    ((p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 ∨
      (p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 = (p 1 : EuclideanSpace ℝ (Fin (n + 1))) 0) →
    p ∉ zeroSet φ ψ
  finite : (zeroSet φ ψ ∩ region₀ n).Finite
  odd_ncard : Odd (zeroSet φ ψ ∩ region₀ n).ncard
  isLocalHomeomorphOn : IsLocalHomeomorphOn (coordMap φ ψ) (zeroSet φ ψ ∩ region₀ n)

/-- A continuous map with no zeros on a compact set has a positive margin there. -/
theorem exists_margin {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] {K : Set X}
    (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (h : ∀ x ∈ K, f x ≠ 0) :
    ∃ μ > 0, ∀ x ∈ K, μ ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨1, one_pos, by simp [hK0]⟩
  · obtain ⟨q, hq, hqmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hf)
    exact ⟨‖f q‖, norm_pos_iff.2 (h q hq), fun x hx => hqmin hx⟩

theorem isCompact_join : IsCompact {z : Amb n | jn z = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_jn continuous_const) ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨1, fun z hz => ?_⟩
  have hz' : jn z = 1 := hz
  simp only [jn] at hz'
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]

theorem jn_chart₀ {u : Dom n} (hu : sqn u.2 ≤ 1) : jn (chart₀ u) = 1 := norm_chart₀_sq hu

theorem chart₀_succ (u : Dom n) (i : Fin 2) (j : Fin n) : chart₀ u i j.succ = u.2 i j := by
  fin_cases i <;> simp [chart₀, col_succ]

theorem rad_nonneg (w : Fin 2 → Fin n → ℝ) : 0 ≤ rad w := sqrt_nonneg _

theorem rad_eq_zero {w : Fin 2 → Fin n → ℝ} (h : sqn w = 1) : rad w = 0 := by
  rw [rad, h, sub_self, sqrt_zero]

theorem chart₀_pi_div_two (w : Fin 2 → Fin n → ℝ) :
    chart₀ (π / 2, w) 0 0 = 0 ∧ chart₀ (π / 2, w) 1 0 = rad w := by
  rw [chart₀_apply_zero_zero, chart₀_apply_one_zero]
  simp

theorem chart₀_pi_div_four (w : Fin 2 → Fin n → ℝ) :
    chart₀ (π / 4, w) 0 0 = chart₀ (π / 4, w) 1 0 ∧ 0 ≤ chart₀ (π / 4, w) 0 0 := by
  rw [chart₀_apply_zero_zero, chart₀_apply_one_zero, cos_pi_div_four, sin_pi_div_four]
  exact ⟨rfl, mul_nonneg (rad_nonneg w) (by positivity)⟩

/-- The coordinate `z i k` as a linear functional. -/
def coordL (n : ℕ) (i : Fin 2) (k : Fin (n + 1)) : Amb n →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap.comp
    (LinearMap.proj i)

theorem coordL_apply (i : Fin 2) (k : Fin (n + 1)) (z : Amb n) : coordL n i k z = z i k := rfl

/-- Two linear functionals as a map to `ℝ²`. -/
def pairL (ℓ₀ ℓ₁ : Amb n →ₗ[ℝ] ℝ) : Amb n →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![ℓ₀, ℓ₁]

theorem mem_ker_pairL {ℓ₀ ℓ₁ : Amb n →ₗ[ℝ] ℝ} {z : Amb n} :
    z ∈ LinearMap.ker (pairL ℓ₀ ℓ₁) ↔ ℓ₀ z = 0 ∧ ℓ₁ z = 0 := by
  simp only [LinearMap.mem_ker, pairL, funext_iff, LinearMap.pi_apply, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]

theorem surjective_pairL {ℓ₀ ℓ₁ : Amb n →ₗ[ℝ] ℝ} (z₀ z₁ : Amb n) (h00 : ℓ₀ z₀ = 1)
    (h01 : ℓ₁ z₀ = 0) (h10 : ℓ₀ z₁ = 0) (h11 : ℓ₁ z₁ = 1) :
    Function.Surjective (pairL ℓ₀ ℓ₁) := fun c => ⟨c 0 • z₀ + c 1 • z₁, by
  ext i
  fin_cases i <;> simp [pairL, h00, h01, h10, h11]⟩

/-- `[0, 1] × (ker ∩ join)` has small images, for a pair of independent functionals. -/
theorem dimH_image_ker_lt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hY : finrank ℝ Y = 2 * n + 1) {ℓ₀ ℓ₁ : Amb n →ₗ[ℝ] ℝ}
    (hsurj : Function.Surjective (pairL ℓ₀ ℓ₁)) {g : ℝ × Amb n → Y} (hg : Differentiable ℝ g) :
    dimH (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker (pairL ℓ₀ ℓ₁) ∧ jn z = 1})) <
      finrank ℝ Y := by
  refine (dimH_image_Icc_prod_le _ hg).trans_lt ?_
  rw [finrank_ker_of_surjective hsurj, hY]
  exact_mod_cast Nat.lt_succ_self _

theorem finrank_tgt : finrank ℝ (Tgt m e) = 1 + 3 * m + 2 * e := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype]; ring

theorem finrank_dom : finrank ℝ (Dom n) = 2 * n + 1 := by
  simp [Dom, Module.finrank_prod, Module.finrank_pi_fintype]; ring

/-- **The contradiction on `θ₀`.** If `2n = 3m + 2e`, `m > 0`, and a reference `(φ, ψ)` satisfies
the hypotheses on the cell `θ₀`, then every `D₄`-map `(F, G)` on `(S^n)²` with a nonvanishing
join homotopy has a zero. This is the relative obstruction argument of arXiv:1509.02959,
Section 4. -/
theorem exists_zero_of_isReference₀_of_homotopy (hdim : 2 * n = 3 * m + 2 * e) (hm : 0 < m)
    {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ} {ψ : Pt n → Fin 2 → Fin e → ℝ}
    (href : IsReference₀ φ ψ) {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) {H : ℝ × Amb n → Tgt m e}
    (hH : IsJoinHomotopy φ F ψ G H) : ∃ x, x ∈ zeroSet F G := by
  by_contra hno
  push Not at hno
  have hn : 0 < n := by omega
  let j : Fin n := ⟨0, hn⟩
  have hfr : finrank ℝ (Tgt m e) = finrank ℝ (Dom n) := by
    rw [finrank_tgt, finrank_dom]; omega
  let ι : Tgt m e ≃L[ℝ] Dom n := ContinuousLinearEquiv.ofFinrankEq hfr
  have hι : ∀ x, ‖x‖ ≤ (1 + ‖(ι.symm : Dom n →L[ℝ] Tgt m e)‖) * ‖ι x‖ := fun x => by
    have := (ι.symm : Dom n →L[ℝ] Tgt m e).le_opNorm (ι x)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    nlinarith [norm_nonneg (ι x)]
  set D := dihedralAct n m e
  have hHc : Continuous H := hH.continuous
  have hHe : D.Equivariant H := hH.equivariant
  set J : Set (Amb n) := {z | jn z = 1}
  have hJ : IsCompact J := isCompact_join
  set NF : Set (Amb n) := {z | z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0}
  set W : Set (Amb n) := {z | (z 0 0 = 0 ∧ 0 ≤ z 1 0) ∨ (z 0 0 = z 1 0 ∧ 0 ≤ z 0 0)}
  have hc (i : Fin 2) (k : Fin (n + 1)) : Continuous fun z : Amb n => z i k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.comp
      (continuous_apply i)
  have hNF : IsClosed NF :=
    (isClosed_eq (continuous_apply 0) continuous_const).union
      ((isClosed_eq (continuous_apply 1) continuous_const).union
        ((isClosed_eq (continuous_apply 1) (continuous_apply 0)).union
          (isClosed_eq (continuous_apply 1) (continuous_apply 0).neg)))
  have hW : IsClosed W :=
    ((isClosed_eq (hc 0 0) continuous_const).inter (isClosed_le continuous_const (hc 1 0))).union
      ((isClosed_eq (hc 0 0) (hc 1 0)).inter (isClosed_le continuous_const (hc 0 0)))
  set Q : Set (ℝ × Amb n) :=
    ({1} ×ˢ J) ∪ ({0} ×ˢ (J ∩ W)) ∪ (Icc (0 : ℝ) 1 ×ˢ (J ∩ NF))
  have hQ : IsCompact Q :=
    ((isCompact_singleton.prod hJ).union (isCompact_singleton.prod (hJ.inter_right hW))).union
      (isCompact_Icc.prod (hJ.inter_right hNF))
  -- the joined maps on the join
  have hpos {z : Amb n} (hz : jn z = 1) (h : ‖z 0‖ = ‖z 1‖) (i : Fin 2) : z i ≠ 0 := by
    intro h0
    have : ‖z 0‖ = 0 := by fin_cases i <;> simp_all
    simp only [jn] at hz
    rw [← h, this] at hz; norm_num at hz
  have hQH : ∀ p ∈ Q, H p ≠ 0 := by
    rintro ⟨t, z⟩ ((⟨ht, hz⟩ | ⟨ht, hz, hzW⟩) | ⟨ht, hz, hzNF⟩)
    · rw [mem_singleton_iff] at ht; subst ht
      rw [show H (1, z) = joinMap F G z from hH.at_one z]
      intro h0
      exact hno _ ((joinMap_eq_zero_iff hFG.sum_eq_zero hz).1 h0).2
    · rw [mem_singleton_iff] at ht; subst ht
      rw [show H (0, z) = joinMap φ ψ z from hH.at_zero z]
      intro h0
      obtain ⟨hnorm, hzero⟩ := (joinMap_eq_zero_iff href.isD4Map.sum_eq_zero hz).1 h0
      have h0z := hpos hz hnorm 0
      have h1z := hpos hz hnorm 1
      have e0 : ((ptOf z 0 : EuclideanSpace ℝ (Fin (n + 1)))) 0 = ‖z 0‖⁻¹ * z 0 0 :=
        normalize_coe_apply h0z 0
      have e1 : ((ptOf z 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0 = ‖z 0‖⁻¹ * z 1 0 := by
        rw [hnorm]; exact normalize_coe_apply h1z 0
      have hinv : 0 < ‖z 0‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0z)
      rcases hzW with ⟨a, b⟩ | ⟨a, b⟩
      · refine href.notMem_wall (ptOf z) ?_ ?_ (Or.inl ?_) hzero
        · rw [e0, a, mul_zero]
        · rw [e0, e1, a, mul_zero]; exact mul_nonneg hinv.le b
        · rw [e0, a, mul_zero]
      · refine href.notMem_wall (ptOf z) ?_ ?_ (Or.inr ?_) hzero
        · rw [e0]; exact mul_nonneg hinv.le b
        · rw [e0, e1, a]
        · rw [e0, e1, a]
    · exact hH.nonfree ht hz hzNF
  obtain ⟨μ, hμ, hμQ⟩ := exists_margin hQ hHc.continuousOn hQH
  set C := (1 + ‖(ι : Tgt m e →L[ℝ] Dom n)‖) * (1 + ‖(ι.symm : Dom n →L[ℝ] Tgt m e)‖)
  have hC : 1 ≤ C := by
    have := norm_nonneg (ι : Tgt m e →L[ℝ] Dom n)
    have := norm_nonneg (ι.symm : Dom n →L[ℝ] Tgt m e)
    nlinarith
  set η := μ / (2 * C)
  have hη : 0 < η := by positivity
  have hημ : η < μ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  -- the strata
  set St : Set (Amb n) := {z | jn z = 1 ∧ ((z 0 0 = 0 ∧ z 1 0 = 0) ∨
    (z 0 0 = 0 ∧ z 0 j.succ = 0) ∨ (z 0 0 = z 1 0 ∧ z 0 j.succ = z 1 j.succ))}
  have hSt : IsClosed St :=
    (isClosed_eq continuous_jn continuous_const).inter
      (((isClosed_eq (hc 0 0) continuous_const).inter (isClosed_eq (hc 1 0) continuous_const)).union
        (((isClosed_eq (hc 0 0) continuous_const).inter
          (isClosed_eq (hc 0 j.succ) continuous_const)).union
          ((isClosed_eq (hc 0 0) (hc 1 0)).inter (isClosed_eq (hc 0 j.succ) (hc 1 j.succ)))))
  have hStJ : IsCompact St := hJ.of_isClosed_subset hSt fun z hz => hz.1
  set S : Set (Amb n) := Prod.snd '' {p ∈ Icc (0 : ℝ) 1 ×ˢ St | ‖H p‖ ≤ η}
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
  -- the three strata are small
  have hY : finrank ℝ (Tgt m e) = 2 * n + 1 := by rw [finrank_tgt]; omega
  let L₁ := pairL (coordL n 0 0) (coordL n 1 0)
  let L₂ := pairL (coordL n 0 0) (coordL n 0 j.succ)
  let L₃ := pairL (coordL n 0 0 - coordL n 1 0) (coordL n 0 j.succ - coordL n 1 j.succ)
  let a₀ : Amb n := fun i => if i = 0 then EuclideanSpace.single 0 1 else 0
  let a₁ : Amb n := fun i => if i = 0 then EuclideanSpace.single j.succ 1 else 0
  let b₁ : Amb n := fun i => if i = 1 then EuclideanSpace.single 0 1 else 0
  have hs₀ : (j.succ : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero j
  have hsurj₁ : Function.Surjective L₁ :=
    surjective_pairL a₀ b₁ (by simp [a₀, coordL_apply]) (by simp [a₀, coordL_apply])
      (by simp [b₁, coordL_apply]) (by simp [b₁, coordL_apply])
  have hsurj₂ : Function.Surjective L₂ :=
    surjective_pairL a₀ a₁ (by simp [a₀, coordL_apply]) (by simp [a₀, coordL_apply, hs₀])
      (by simp [a₁, coordL_apply, hs₀.symm]) (by simp [a₁, coordL_apply])
  have hsurj₃ : Function.Surjective L₃ :=
    surjective_pairL a₀ a₁ (by simp [a₀, coordL_apply]) (by simp [a₀, coordL_apply, hs₀])
      (by simp [a₁, coordL_apply, hs₀.symm]) (by simp [a₁, coordL_apply])
  have hR : ∀ g : ℝ × Amb n → Tgt m e, Differentiable ℝ g →
      Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ := by
    intro g hg
    apply dense_compl_of_dimH_lt_finrank
    have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ S) ⊆
        g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker L₁ ∧ jn z = 1}) ∪
          (g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker L₂ ∧ jn z = 1}) ∪
            g '' (Icc (0 : ℝ) 1 ×ˢ {z | z ∈ LinearMap.ker L₃ ∧ jn z = 1})) := by
      rintro _ ⟨⟨t, z⟩, ⟨ht, hzS⟩, rfl⟩
      obtain ⟨hzJ, h | h | h⟩ := hSSt hzS
      · exact Or.inl ⟨(t, z), ⟨ht, mem_ker_pairL.2 h, hzJ⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨(t, z), ⟨ht, mem_ker_pairL.2 h, hzJ⟩, rfl⟩)
      · refine Or.inr (Or.inr ⟨(t, z), ⟨ht, mem_ker_pairL.2 ⟨?_, ?_⟩, hzJ⟩, rfl⟩) <;>
          simp only [LinearMap.sub_apply, coordL_apply, sub_eq_zero]
        exacts [h.1, h.2]
    refine (dimH_mono hsub).trans_lt ?_
    rw [dimH_union, dimH_union]
    exact max_lt (dimH_image_ker_lt hY hsurj₁ hg)
      (max_lt (dimH_image_ker_lt hY hsurj₂ hg) (dimH_image_ker_lt hY hsurj₃ hg))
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
  -- the cell theorem
  set Φ : ℝ → Amb n → Dom n := fun t z => ι (H' (t, z))
  have hΦ : ∀ t z, H' (t, z) ≠ 0 → Φ t z ≠ 0 := fun t z h => by
    simp only [Φ]; exact (ι.map_ne_zero_iff).2 h
  have hcol : CollarHyp Φ chart₀ (π / 4) (π / 2) (ballW n) :=
    { lt := by linarith [pi_pos]
      isOpen := isOpen_ballW
      isBounded := isBounded_ballW
      continuous := ι.continuous.comp hH'c
      continuous_chart := continuous_chart₀
      one := fun α _ w hw =>
        hΦ _ _ (hQ' _ (Or.inl (Or.inl ⟨rfl, jn_chart₀ (closure_ballW_subset hw)⟩)))
      corner := fun t ht α _ w hw => by
        have hw1 : sqn w = 1 := frontier_ballW_subset hw
        refine hΦ _ _ (hSt' t ht _ ⟨jn_chart₀ hw1.le, Or.inl ⟨?_, ?_⟩⟩)
        · rw [chart₀_apply_zero_zero, rad_eq_zero hw1, zero_mul]
        · rw [chart₀_apply_one_zero, rad_eq_zero hw1, zero_mul]
      wallLo := fun w hw => by
        obtain ⟨h1, h2⟩ := chart₀_pi_div_four w
        exact hΦ _ _ (hQ' _ (Or.inl (Or.inr ⟨rfl, jn_chart₀ (closure_ballW_subset hw),
          Or.inr ⟨h1, h2⟩⟩)))
      wallHi := fun w hw => by
        obtain ⟨h1, h2⟩ := chart₀_pi_div_two w
        exact hΦ _ _ (hQ' _ (Or.inl (Or.inr ⟨rfl, jn_chart₀ (closure_ballW_subset hw),
          Or.inl ⟨h1, h2 ▸ rad_nonneg w⟩⟩))) }
  let T₀ : Dom n ≃L[ℝ] Dom n := (ι.symm.trans (tgtNeg m e 0)).trans ι
  let Tτ : Dom n ≃L[ℝ] Dom n := (ι.symm.trans (tgtSwap m e)).trans ι
  have heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z) := fun t z => by
    simp only [Φ, T₀, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg ι (hH'e.map_A₀ t z)
  have heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z) := fun t z => by
    simp only [Φ, Tτ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg ι (hH'e.map_Aτ t z)
  have hsep₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = 0 → Φ t (chart₀ (π / 2, w)) ≠ 0 :=
    fun t ht w hw hj => hΦ _ _ (hSt' t ht _ ⟨jn_chart₀ (le_of_lt hw),
      Or.inr (Or.inl ⟨(chart₀_pi_div_two w).1, by rw [chart₀_succ]; exact hj⟩)⟩)
  have hsepτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = w 1 j →
      Φ t (chart₀ (π / 4, w)) ≠ 0 :=
    fun t ht w hw hj => hΦ _ _ (hSt' t ht _ ⟨jn_chart₀ (le_of_lt hw),
      Or.inr (Or.inr ⟨(chart₀_pi_div_four w).1, by rw [chart₀_succ, chart₀_succ]; exact hj⟩)⟩)
  have heven := even_degree_cell₀ j hcol T₀ Tτ heq₀ heqτ hsep₀ hsepτ
  -- Rouché's comparison with the joined reference map
  have hfront : ∀ u ∈ frontier (cellDom₀ n), (0, chart₀ u) ∈ Q := by
    intro u hu
    rw [cellDom₀_eq] at hu
    rcases frontier_Ioo_prod (by linarith [pi_pos]) u hu with ⟨_, hw⟩ | ⟨hα, hw⟩
    · have hw1 : sqn u.2 = 1 := frontier_ballW_subset hw
      refine Or.inl (Or.inr ⟨rfl, jn_chart₀ hw1.le, Or.inl ⟨?_, ?_⟩⟩)
      · rw [chart₀_apply_zero_zero, rad_eq_zero hw1, zero_mul]
      · rw [chart₀_apply_one_zero, rad_eq_zero hw1, zero_mul]
    · have hJu : jn (chart₀ u) = 1 := jn_chart₀ (closure_ballW_subset hw)
      obtain ⟨α, w⟩ := u
      simp only at hα hJu
      rcases hα with rfl | rfl
      · obtain ⟨h1, h2⟩ := chart₀_pi_div_four w
        exact Or.inl (Or.inr ⟨rfl, hJu, Or.inr ⟨h1, h2⟩⟩)
      · obtain ⟨h1, h2⟩ := chart₀_pi_div_two w
        exact Or.inl (Or.inr ⟨rfl, hJu, Or.inl ⟨h1, h2 ▸ rad_nonneg w⟩⟩)
  have hrou : brouwerDegree (fun u => ι (H (0, chart₀ u))) (cellDom₀ n) 0 =
      brouwerDegree (fun u => Φ 0 (chart₀ u)) (cellDom₀ n) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt isOpen_cellDom₀
      (cellDom₀_eq (n := n) ▸ isBounded_Ioo_prod isBounded_ballW)
      (ι.continuous.comp (hHc.comp (continuous_const.prodMk continuous_chart₀))).continuousOn
      (ι.continuous.comp (hH'c.comp (continuous_const.prodMk continuous_chart₀))).continuousOn
      fun u hu => ?_
    have hm := hμQ _ (hfront u hu)
    have h1 := hι (H (0, chart₀ u))
    have h2 : ‖ι (H' (0, chart₀ u)) - ι (H (0, chart₀ u))‖ ≤
        ‖(ι : Tgt m e →L[ℝ] Dom n)‖ * η := by
      rw [← map_sub]
      exact ((ι : Tgt m e →L[ℝ] Dom n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hH'η _).le (norm_nonneg _))
    simp only [Φ, sub_zero]
    have hb := norm_nonneg (ι.symm : Dom n →L[ℝ] Tgt m e)
    have ha := norm_nonneg (ι : Tgt m e →L[ℝ] Dom n)
    have hηC : 2 * C * η = μ := by simp only [η]; field_simp
    have hfu : μ ≤ (1 + ‖(ι.symm : Dom n →L[ℝ] Tgt m e)‖) * ‖ι (H (0, chart₀ u))‖ :=
      hm.trans h1
    nlinarith
  have hodd := odd_degree_joinMap_cell₀ href.isD4Map ι href.finite href.odd_ncard
    href.isLocalHomeomorphOn
  have hH0 : (fun u => ι (joinMap φ ψ (chart₀ u))) = fun u => ι (H (0, chart₀ u)) :=
    funext fun u => by rw [show H (0, chart₀ u) = joinMap φ ψ (chart₀ u) from
      hH.at_zero _]
  rw [hH0, hrou] at hodd
  exact (Int.not_even_iff_odd.2 hodd) heven

/-- **The contradiction on `θ₀`.** If `2n = 3m + 2e`, `m > 0`, and a reference `(φ, ψ)` satisfies
the hypotheses on the cell `θ₀`, then every shielded `D₄`-map `(F, G)` on `(S^n)²` has a zero. -/
theorem exists_zero_of_isReference₀ (hdim : 2 * n = 3 * m + 2 * e) (hm : 0 < m)
    {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ} {ψ : Pt n → Fin 2 → Fin e → ℝ}
    (href : IsReference₀ φ ψ) {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) (hF : IsShielded F) :
    ∃ x, x ∈ zeroSet F G := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := exists_zero_of_isReference₀_of_homotopy hdim hm href hFG
    (isJoinHomotopy_shielded hm href.isD4Map hFG href.isShielded hF href.notMem_diag hno)
  exact hno x hx

end TopComb.Dihedral
