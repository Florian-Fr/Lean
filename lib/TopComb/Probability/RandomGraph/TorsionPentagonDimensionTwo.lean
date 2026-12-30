module

public import TopComb.Probability.RandomGraph.TorsionPentagonAllDimensions
public import TopComb.Probability.RandomGraph.PentagonPattern
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Data.Fintype.Perm

/-!
# Torsion of order two in random complexes of dimension two at fixed large density

For `d = 2` the pentagon pattern is a Möbius band with five triangles, and each band is counted by
ten placements. For `p = c / n` the expected number of isolated bands tends to
`λ = c^5 e^{-5c} / 10`.

* `card_pentagon_symmetries`: the pattern has ten symmetries;
* `tendsto_expected_isolated`: the expected number of isolated placements tends to `10 λ`;
* `sq_mul_le_liminf_hasOrder_two`: for fixed `c > 15` the lower limit of the probability that
  `H_1(Y_2(n, c / n); ℤ)` has an element of order two is at least `q² λ / (1 + λ)`, where
  `q = 1 - 15 / c`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.SetChain TopComb.Expansion

namespace TopComb.LinialMeshulam

/-- The symmetries of the pentagon pattern: the permutations of the labels that map facets to
facets. There are ten of them, the rotations and reflections of the pentagon. -/
theorem card_pentagon_symmetries :
    #(univ.filter fun σ : Equiv.Perm (Fin 5) =>
      ∀ i, ∃ j, (pentagonTriangle j).image σ = pentagonTriangle i) = 10 := by
  decide +kernel

theorem pentagon_cover_strict : ∀ K ⊆ pentagon.facets, K.Nonempty → K ≠ pentagon.facets →
    #K + 1 ≤ #(K.biUnion id) := by
  intro K hK hne hK'
  have h : ∀ I : Finset (Fin 5), I.Nonempty → I ≠ univ →
      #I + 1 ≤ #(I.biUnion pentagonTriangle) := by decide
  obtain ⟨I, _, rfl⟩ := Finset.subset_image_iff.1 hK
  rw [Finset.card_image_of_injective _ pentagonTriangle_injective, Finset.image_biUnion]
  refine h I (Finset.image_nonempty.1 hne) ?_
  rintro rfl
  exact hK' rfl

section Placements

variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- If all facets of two placements are common, then they differ by a symmetry of the pattern. -/
theorem exists_symmetry_of_commonFacets (φ ψ : Fin 5 ↪ V)
    (h : pentagon.commonFacets φ ψ = pentagon.facets) :
    ∃ σ : Equiv.Perm (Fin 5), (∀ i, ∃ j, (pentagonTriangle j).image σ = pentagonTriangle i) ∧
      ∀ i, ψ i = φ (σ i) := by
  have h1 (i : Fin 5) : ∃ j, (pentagonTriangle j).map ψ = (pentagonTriangle i).map φ := by
    have hi : pentagonTriangle i ∈ pentagon.commonFacets φ ψ :=
      h ▸ Finset.mem_image_of_mem _ (mem_univ i)
    obtain ⟨_, U, hU, hU'⟩ := mem_filter.1 hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hU
    exact ⟨j, hU'⟩
  have h2 (i : Fin 5) : ∃ k, ψ k = φ i := by
    obtain ⟨j, hj⟩ := h1 i
    have h3 : φ i ∈ (pentagonTriangle j).map ψ :=
      hj ▸ Finset.mem_map_of_mem φ (by simp [pentagonTriangle])
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 h3
    exact ⟨k, hk⟩
  choose τ hτ using h2
  have hinj : Function.Injective τ := fun i j hij => φ.injective (by rw [← hτ i, hij, hτ j])
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have he (i : Fin 5) : ψ (e i) = φ i := hτ i
  have hs (i : Fin 5) : ψ i = φ (e.symm i) := by rw [← he, Equiv.apply_symm_apply]
  refine ⟨e.symm, fun i => ?_, hs⟩
  obtain ⟨j, hj⟩ := h1 i
  refine ⟨j, Finset.map_injective φ ?_⟩
  rw [← hj]
  ext v
  simp only [Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, hs a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (hs a).symm⟩

open scoped Classical in
/-- Each placement has the same five facets as at most ten placements. -/
theorem card_commonFacets_eq_le (φ : Fin 5 ↪ V) :
    #(univ.filter fun ψ : Fin 5 ↪ V => pentagon.commonFacets φ ψ = pentagon.facets) ≤ 10 := by
  rw [← card_pentagon_symmetries]
  have h : ∀ ψ ∈ univ.filter (fun ψ : Fin 5 ↪ V => pentagon.commonFacets φ ψ = pentagon.facets),
      ∃ σ : Equiv.Perm (Fin 5), (∀ i, ∃ j, (pentagonTriangle j).image σ = pentagonTriangle i) ∧
        ∀ i, ψ i = φ (σ i) :=
    fun ψ hψ => exists_symmetry_of_commonFacets φ ψ (mem_filter.1 hψ).2
  choose! f hf using h
  refine Finset.card_le_card_of_injOn f (fun ψ hψ => ?_) fun ψ hψ ψ' hψ' he => ?_
  · exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hf ψ hψ).1⟩)
  · ext i
    rw [(hf ψ hψ).2 i, (hf ψ' hψ').2 i, he]

/-- For `d = 2`, exactly `5 (n - 4)` triangles must be absent. -/
theorem card_forbidden_pentagon (φ : Fin 5 ↪ V) :
    #(pentagon.forbidden φ) = 5 * (Fintype.card V - 4) := by
  have h1 := RandomGraph.card_pentagonForbidden (V := V) (C := ∅) (v := φ) φ.injective
    (by simp) (d := 2) (by simp)
  rw [Nat.sub_sub] at h1
  rw [← h1]
  refine Finset.card_bij (fun θ _ => θ.val) (fun θ hθ => ?_)
    (fun θ _ θ' _ h => Subtype.ext h) fun U hU => ?_
  · obtain ⟨⟨r, hr, hrθ⟩, h2⟩ := (pentagon.mem_forbidden φ).1 hθ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    refine RandomGraph.mem_pentagonForbidden.2 ⟨by simpa using θ.property, ⟨i, ?_⟩, fun j hj => ?_⟩
    · refine subset_trans (fun v hv => ?_) hrθ
      simpa [RandomGraph.pentagonRidge, RandomGraph.pentagonJoin, RandomGraph.pentagonPair,
        pentagonEdge, eq_comm] using hv
    · refine h2 ⟨pentagonTriangle j, Finset.mem_image_of_mem _ (mem_univ j), ?_⟩
      rw [hj]
      ext v
      simp [RandomGraph.pentagonFacet, RandomGraph.pentagonJoin, RandomGraph.pentagonTriple,
        pentagonTriangle]
  · obtain ⟨h2, ⟨i, hi⟩, h3⟩ := RandomGraph.mem_pentagonForbidden.1 hU
    refine ⟨⟨U, by simpa using h2⟩, (pentagon.mem_forbidden φ).2
      ⟨⟨pentagonEdge i, Finset.mem_image_of_mem _ (mem_univ i), subset_trans (fun v hv => ?_) hi⟩,
        ?_⟩, rfl⟩
    · simpa [RandomGraph.pentagonRidge, RandomGraph.pentagonJoin, RandomGraph.pentagonPair,
        pentagonEdge, eq_comm] using hv
    · rintro ⟨T, hT, hTU⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hT
      refine h3 j (hTU.symm.trans ?_)
      ext v
      simp [RandomGraph.pentagonFacet, RandomGraph.pentagonJoin, RandomGraph.pentagonTriple,
        pentagonTriangle]

/-- The expected number of isolated placements in `Y_2(n, p)` is
`n (n-1) (n-2) (n-3) (n-4) p^5 (1 - p)^{5 (n-4)}`. -/
theorem expected_isolated_pentagon (φ : Fin 5 ↪ V) (p : ℝ) :
    (Fintype.card (Fin 5 ↪ V) : ℝ) * pentagon.isolationProb φ p =
      ((Fintype.card V).descFactorial 5 : ℝ) *
        (p ^ 5 * (1 - p) ^ (5 * (Fintype.card V - 4))) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, RidgePattern.isolationProb_eq,
    card_pentagon_facets, card_forbidden_pentagon]

end Placements

/-- For `p = c / n` the expected number of isolated placements tends to `c^5 e^{-5c}`. -/
theorem tendsto_expected_isolated {c : ℝ} (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, p n = c / n) :
    Tendsto (fun n : ℕ => (n.descFactorial 5 : ℝ) * (p n ^ 5 * (1 - p n) ^ (5 * (n - 4))))
      atTop (𝓝 (c ^ 5 * Real.exp (-5 * c))) := by
  have h1 (k : ℕ) : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / n) atTop (𝓝 1) :=
    RidgePattern.tendsto_natCast_sub_div k
  have h2 : Tendsto (fun n : ℕ => (1 + -c / n) ^ n) atTop (𝓝 (Real.exp (-c))) :=
    Real.tendsto_one_add_div_pow_exp (-c)
  have h3 : Tendsto (fun n : ℕ => 1 + -c / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (-c)).const_add 1
  have h4 := (((((h1 4).mul (h1 3)).mul (h1 2)).mul (h1 1)).mul (h1 0)).mul
    (((h2.pow 5).mul ((h3.pow 20).inv₀ (by norm_num))).const_mul (c ^ 5))
  have he : (1 * 1 * 1 * 1 * 1 : ℝ) * (c ^ 5 * (Real.exp (-c) ^ 5 * (1 ^ 20)⁻¹)) =
      c ^ 5 * Real.exp (-5 * c) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he] at h4
  refine h4.congr' ?_
  filter_upwards [hp, eventually_ge_atTop 4, h3.eventually_ne one_ne_zero] with n h5 h6 h7
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h8 : 1 - p n = 1 + -c / n := by rw [h5]; ring
  have h9 : (1 + -c / (n : ℝ)) ^ (5 * (n - 4)) =
      ((1 + -c / (n : ℝ)) ^ n) ^ 5 * ((1 + -c / (n : ℝ)) ^ 20)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ h7), ← pow_add, ← pow_mul]
    congr 1
    omega
  rw [h8, h9, h5]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.cast_mul]
  field_simp

/-- **Torsion of order two in dimension two at fixed large density.** Let `p = c / n` with a fixed
number `c > 15`, and put `q = 1 - 15 / c` and `λ = c^5 e^{-5c} / 10`. Then the lower limit of the
probability that `H_1(Y; ℤ)` has an element of order two, for the random complex `Y = Y_2(n, p)`, is
at least `q² λ / (1 + λ)`. -/
theorem sq_mul_le_liminf_hasOrder_two {c : ℝ} (hc : 15 < c)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / n) :
    (1 - 15 / c) ^ 2 * ((c ^ 5 * Real.exp (-5 * c) / 10) / (1 + c ^ 5 * Real.exp (-5 * c) / 10)) ≤
      liminf (fun n : ℕ =>
        (linialMeshulam (Fin n) 2 (p n)).real (hasOrder (Fin n) 2 2)) atTop := by
  classical
  have hc0 : 0 < c := by linarith
  let L : ℝ := c ^ 5 * Real.exp (-5 * c)
  have hL : 0 < L := by positivity
  have hnp : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n = c := by
    filter_upwards [hp, eventually_ge_atTop 1] with n h1 hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [h1, mul_div_cancel₀ _ hn0]
  have hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ (1 / 10 : ℝ) * Real.log n := by
    have h3 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [hnp, h3.eventually_ge_atTop c] with n h4 h5
    rw [h4]
    exact h5
  obtain ⟨ε, hε, hε0, hpair⟩ := pentagon.exists_pair_bound (δ := 1) (by norm_num)
    (a := 1 / 10) (by norm_num) (by rw [card_pentagon_ridges]; norm_num) hc0 p
    (hnp.mono fun n h => h.ge) hlog
  let C : ℝ := (2 * (Fintype.card (Fin 5) + 1) : ℝ) ^ Fintype.card (Fin 5)
  have hC : 0 ≤ C := by positivity
  let μ : ℕ → ℝ := fun n =>
    (n.descFactorial 5 : ℝ) * ((p n : ℝ) ^ 5 * (1 - p n : ℝ) ^ (5 * (n - 4)))
  have hμ : Tendsto μ atTop (𝓝 L) := tendsto_expected_isolated (fun n => (p n : ℝ)) hp
  let π : ℕ → ℝ := fun n => 1 - 5 * ((2 + 1 : ℝ) / (p n * (n - 2 - 5 : ℕ)))
  have hπ : Tendsto π atTop (𝓝 (1 - 15 / c)) := by
    have h1 : Tendsto (fun n : ℕ => (p n : ℝ) * (n - 2 - 5 : ℕ)) atTop (𝓝 c) := by
      have h := (RidgePattern.tendsto_natCast_sub_div (2 + 5)).const_mul c
      rw [mul_one] at h
      refine h.congr' ?_
      filter_upwards [hp] with n h1
      rw [h1, Nat.sub_sub]
      ring
    have h2 := ((tendsto_const_nhds (x := (2 + 1 : ℝ))).div h1 hc0.ne').const_mul 5
    have h3 : (1 : ℝ) - 5 * ((2 + 1) / c) = 1 - 15 / c := by ring
    rw [← h3]
    exact tendsto_const_nhds.sub h2
  have hq0 : 0 < 1 - 15 / c := sub_pos.2 ((div_lt_one hc0).2 hc)
  let g : ℕ → ℝ := fun n => π n ^ 2 * μ n ^ 2 / (μ n ^ 2 * (1 + C * ε n) + 10 * μ n)
  have hg : Tendsto g atTop (𝓝 ((1 - 15 / c) ^ 2 * L ^ 2 / (L ^ 2 * (1 + C * 0) + 10 * L))) :=
    ((hπ.pow 2).mul (hμ.pow 2)).div (((hμ.pow 2).mul ((hε.const_mul C).const_add 1)).add
      (hμ.const_mul 10)) (by positivity)
  have hval : (1 - 15 / c) ^ 2 * L ^ 2 / (L ^ 2 * (1 + C * 0) + 10 * L) =
      (1 - 15 / c) ^ 2 * ((L / 10) / (1 + L / 10)) := by
    have h1 : 1 + L / 10 ≠ 0 := by positivity
    have h2 : L ^ 2 * (1 + C * 0) + 10 * L ≠ 0 := by positivity
    rw [mul_zero, add_zero, mul_one] at h2 ⊢
    field_simp
    ring
  rw [hval] at hg
  change (1 - 15 / c) ^ 2 * ((L / 10) / (1 + L / 10)) ≤ _
  rw [← hg.liminf_eq]
  refine liminf_le_liminf ?_ hg.isBoundedUnder_ge
    (IsCoboundedUnder.of_frequently_le (a := 1) (Frequently.of_forall fun n => measureReal_le_one))
  filter_upwards [hpair, hμ.eventually_const_lt hL, hπ.eventually_const_lt hq0,
    eventually_ge_atTop 20] with n ⟨hp0, hp1, h1⟩ hμn hπn hn
  obtain ⟨φ₀⟩ : Nonempty (Fin 5 ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have hsupp : (#(bd (ZMod 2) pentagonChain).support : ℝ) ≤ 5 := by
    exact_mod_cast card_support_bd_pentagonChain
  have hmain := pentagon.sq_le_hasOrder_mul (V := Fin n) le_rfl pentagon_integralKernelTrivial
    pentagonChain_isModularKernel (p n) hp0 hp1
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin, card_pentagon_ridges]; omega)
    (q := pentagon.isolationProb φ₀ (p n)) (ε := ε n) hπn.le
    (by
      rw [Fintype.card_fin, card_pentagon_ridges]
      have h5 : 0 ≤ (2 + 1 : ℝ) / (p n * (n - 2 - 5 : ℕ)) :=
        div_nonneg (by positivity) (mul_nonneg hp0.le (Nat.cast_nonneg _))
      have h6 := mul_le_mul_of_nonneg_right hsupp h5
      dsimp only [π]
      push_cast at h6 ⊢
      linarith) (hε0 n)
    (fun φ => pentagon.isolationProb_eq_isolationProb φ φ₀ _)
    (fun φ ψ => pentagon.commonFacets φ ψ = pentagon.facets) 10
    (fun φ => by convert card_commonFacets_eq_le φ)
    (fun φ ψ hr hexc => by
      rw [Fintype.card_fin]
      refine h1 φ ψ hr (or_iff_not_imp_left.2 fun hk0 => ?_)
      exact (pentagon_cover_strict (pentagon.commonFacets φ ψ) (Finset.filter_subset _ _)
        (Finset.card_pos.1 (Nat.pos_of_ne_zero hk0)) hexc).trans
          (pentagon.card_biUnion_le_overlap φ ψ))
  rw [expected_isolated_pentagon, Fintype.card_fin] at hmain
  have hden : 0 < μ n ^ 2 * (1 + C * ε n) + 10 * μ n := by
    have := hε0 n
    positivity
  exact (div_le_iff₀ hden).2 hmain

end TopComb.LinialMeshulam
