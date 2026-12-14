module

public import TopComb.MetricThickening.RealizationComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

@[expose] public section

/-!
# Locally finite complexes: Proposition 6.3 and Corollary 6.4 of arXiv:1706.04876

For a simplicial complex `K` on a metric space `X`, the barycentric map `|K| → K^m` is a continuous
bijection (Proposition 6.1). Proposition 6.3 says that its inverse is continuous exactly when `K`
is locally finite, for a metric `r`-thickening `K^m`.

* If `K` is not locally finite, some vertex `x` has infinitely many neighbours `yᵢ`, and the laws
  `(1 − tᵢ) δ_x + tᵢ δ_{yᵢ}`, `tᵢ → 0`, converge to `δ_x` in `K^m`. Their preimages, together with
  the preimage of `δ_x`, would form a compact subset of `|K|` meeting infinitely many open faces,
  which a compact subset of a weak realization does not do (`not_continuous_symm_of_tendsto`).
* If `K` is locally finite and contains every edge of length `< ε` for some `ε > 0`, then every
  ball `B(x, ε)` is finite, so every point of `X` is isolated. The mass of a law at an isolated
  point depends Lipschitz-continuously on the law (`abs_weights_sub_mul_le_dist`), and for a
  locally finite complex the weak topology of `|K|` is the topology of barycentric coordinates.

The edge hypothesis covers the Vietoris–Rips and Čech complexes at positive scales. Without it the
"if" direction does not hold: for the complex `⊥` on `ℝ` whose faces are the singletons, `K` is
locally finite and `K^m = ℝ`, but `|K|` is discrete (`not_continuous_symm_bot_real`).
-/

noncomputable section

open Topology Filter TopComb AbstractSimplicialComplex

namespace MetricReconstruction

variable {X : Type*}

/-- A simplicial complex is locally finite when every vertex lies in finitely many faces. -/
def IsLocallyFinite (K : AbstractSimplicialComplex X) : Prop :=
  ∀ x : X, {σ : Finset X | σ ∈ K ∧ x ∈ σ}.Finite

/-- The barycentric bijection `|K| ≃ K^m`. -/
def realizationEquiv (K : AbstractSimplicialComplex X) :
    Realization K ≃ ComplexThickening K :=
  Equiv.ofBijective _ (ComplexThickening.ofRealization_bijective K)

@[simp] theorem realizationEquiv_apply (K : AbstractSimplicialComplex X) (p : Realization K) :
    realizationEquiv K p = ComplexThickening.ofRealization K p := rfl

theorem realizationEquiv_symm_val (K : AbstractSimplicialComplex X) (μ : ComplexThickening K) :
    ((realizationEquiv K).symm μ).1 = μ.1.weights := by
  conv_rhs => rw [← (realizationEquiv K).apply_symm_apply μ]
  rfl

/-- A face contains only neighbours of each of its vertices; so a vertex with finitely many
neighbours lies in finitely many faces. -/
theorem isLocallyFinite_iff (K : AbstractSimplicialComplex X) :
    IsLocallyFinite K ↔ ∀ x : X, {y : X | ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ}.Finite := by
  classical
  constructor
  · intro h x
    have hU : (⋃ σ ∈ {σ : Finset X | σ ∈ K ∧ x ∈ σ}, (σ : Set X)).Finite :=
      (h x).biUnion fun σ _ => σ.finite_toSet
    refine hU.subset fun y ⟨σ, hσ, hx, hy⟩ => ?_
    exact Set.mem_biUnion (show σ ∈ {σ : Finset X | σ ∈ K ∧ x ∈ σ} from ⟨hσ, hx⟩) hy
  · intro h x
    refine ((h x).toFinset.powerset : Set (Finset X)).toFinite.subset ?_
    rintro σ ⟨hσ, hx⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro y hy
    exact (h x).mem_toFinset.mpr ⟨σ, hσ, hx, hy⟩

namespace ComplexThickeningAux

variable [MetricSpace X]

/-- At a point `x` at distance at least `η` from every other point, the mass of a law depends
`1/η`-Lipschitz-continuously on the law: `|μ(x) − ν(x)| η ≤ d(μ, ν)`. -/
theorem abs_weights_sub_mul_le_dist {x : X} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ y, y ≠ x → η ≤ dist x y) (μ ν : FiniteProbability X) :
    |μ.weights x - ν.weights x| * η ≤ dist μ ν := by
  have hμ := FiniteProbability.linearExt_bump μ x hη fun y _ hy => h y hy
  have hν := FiniteProbability.linearExt_bump ν x hη fun y _ hy => h y hy
  have h1 := FiniteProbability.linearExt_sub_le_dist (FiniteProbability.lipschitzWith_bump x η)
    μ ν
  have h2 := FiniteProbability.linearExt_sub_le_dist (FiniteProbability.lipschitzWith_bump x η)
    ν μ
  rw [hμ, hν] at h1 h2
  rw [dist_comm] at h2
  have : |μ.weights x * η - ν.weights x * η| ≤ dist μ ν :=
    abs_sub_le_iff.mpr ⟨h1, h2⟩
  rwa [← sub_mul, abs_mul, abs_of_nonneg hη] at this

/-- The mass at an isolated point is a continuous function of the law. -/
theorem continuous_weights_apply {x : X} (hx : IsOpen ({x} : Set X)) :
    Continuous fun μ : FiniteProbability X => μ.weights x := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_singleton_iff.mp hx
  have hfar : ∀ y, y ≠ x → η ≤ dist x y := fun y hy => by
    by_contra hlt
    exact hy (hball y (by rw [dist_comm]; exact lt_of_not_ge hlt))
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal η⁻¹) fun μ ν => ?_).continuous
  have h := abs_weights_sub_mul_le_dist hη.le hfar μ ν
  rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hη.le), ← div_eq_inv_mul, le_div_iff₀ hη]
  exact h

end ComplexThickeningAux

open ComplexThickeningAux

variable [MetricSpace X]

/-- If the inverse of the barycentric map `|K| → K^m` is continuous, a convergent sequence in
`K^m` has only finitely many distinct supports: its preimage, with the preimage of the limit, is
compact in `|K|` and so meets only finitely many open faces. -/
theorem not_continuous_symm_of_tendsto (K : AbstractSimplicialComplex X)
    {μ : ℕ → ComplexThickening K} {μ₀ : ComplexThickening K} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hinj : Function.Injective fun n => (μ n).1.weights.support) :
    ¬ Continuous (realizationEquiv K).symm := by
  intro hc
  have hs := ((hc.tendsto μ₀).comp hμ).isCompact_insert_range
  have hfin := finite_image_support_of_isCompact hs
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨(realizationEquiv K).symm (μ n), Set.mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
  simp only [realizationEquiv_symm_val]

/-- The "only if" direction of Proposition 6.3 of arXiv:1706.04876. -/
theorem isLocallyFinite_of_continuous_symm (K : AbstractSimplicialComplex X) {r : ℝ}
    (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r)
    (hc : Continuous (realizationEquiv K).symm) : IsLocallyFinite K := by
  classical
  by_contra hlf
  obtain ⟨x, hx⟩ : ∃ x : X, ({y : X | ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ} \ {x}).Infinite := by
    by_contra h
    simp only [not_exists, Set.not_infinite] at h
    refine hlf ((isLocallyFinite_iff K).mpr fun x => ?_)
    have h' := (h x).union (Set.finite_singleton x)
    exact h'.subset fun y hy => by
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl ⟨hy, hyx⟩
  let y : ℕ → X := fun n => hx.natEmbedding _ n
  have hy (n : ℕ) : (∃ σ ∈ K, x ∈ σ ∧ y n ∈ σ) ∧ y n ≠ x := (hx.natEmbedding _ n).2
  have hyinj : Function.Injective y := fun m n h =>
    (hx.natEmbedding _).injective (Subtype.ext h)
  -- the masses `t n = 1/(n+2)`
  let t : ℕ → unitInterval := fun n =>
    ⟨1 / ((n : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  have hedge (n : ℕ) : ({x, y n} : Finset X) ∈ K := by
    obtain ⟨σ, hσ, hxσ, hyσ⟩ := (hy n).1
    refine (K.isRelLowerSet_faces hσ).2 ?_ (Finset.insert_nonempty _ _)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxσ
    · rw [Finset.mem_singleton.mp hz]; exact hyσ
  have hsupp (n : ℕ) : (FiniteProbability.mix (t n) (FiniteProbability.dirac x)
      (FiniteProbability.dirac (y n))).weights.support ⊆ {x, y n} := by
    intro z hz
    have h := FiniteProbability.support_mix_subset (t n) _ _ hz
    simp only [Set.mem_union, Finset.mem_coe, FiniteProbability.support_dirac,
      Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp
  have hmem (n : ℕ) : y n ∈ (FiniteProbability.mix (t n) (FiniteProbability.dirac x)
      (FiniteProbability.dirac (y n))).weights.support := by
    have ht : (t n : ℝ) ≠ 0 := (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)).ne'
    rw [Finsupp.mem_support_iff, FiniteProbability.weights_mix]
    simp [(hy n).2, ht]
  let μ : ℕ → ComplexThickening K := fun n =>
    ⟨FiniteProbability.mix (t n) (FiniteProbability.dirac x) (FiniteProbability.dirac (y n)),
      (K.isRelLowerSet_faces (hedge n)).2 (hsupp n) ⟨y n, hmem n⟩⟩
  have hb (n : ℕ) : dist (μ n) (ComplexThickening.dirac (K.singleton_mem x)) ≤
      r * (1 / ((n : ℝ) + 2)) := by
    change dist (FiniteProbability.mix (t n) _ _) (FiniteProbability.dirac x) ≤ _
    have h := FiniteProbability.dist_mix_le_abs_sub (t n) 0 (FiniteProbability.dirac x)
      (FiniteProbability.dirac (y n))
    rw [FiniteProbability.mix_zero, FiniteProbability.dist_dirac] at h
    obtain ⟨σ, hσ, hxσ, hyσ⟩ := (hy n).1
    have hr := hK σ hσ x hxσ (y n) hyσ
    refine h.trans ?_
    simp only [Set.Icc.coe_zero, sub_zero, t]
    rw [abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  have h0 : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have := h.const_mul r
    rwa [mul_zero] at this
  have hlim : Tendsto μ atTop (𝓝 (ComplexThickening.dirac (K.singleton_mem x))) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hb h0)
  refine not_continuous_symm_of_tendsto K hlim (fun m n hmn => ?_) hc
  have h1 := hmem m
  have h2 := hsupp n
  simp only at hmn
  change y m ∈ (μ m).1.weights.support at h1
  rw [hmn] at h1
  rcases Finset.mem_insert.mp (h2 h1) with h | h
  · exact absurd h (hy m).2
  · exact hyinj (Finset.mem_singleton.mp h)

/-- Under the edge hypothesis, a locally finite complex has isolated vertices. -/
theorem isOpen_singleton_of_isLocallyFinite {K : AbstractSimplicialComplex X}
    (hlf : IsLocallyFinite K) {ε : ℝ} (hε : 0 < ε)
    (hedge : ∀ x y : X, dist x y < ε → ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ) (x : X) :
    IsOpen ({x} : Set X) := by
  have hfin : (Metric.ball x ε \ {x}).Finite :=
    ((isLocallyFinite_iff K).mp hlf x).subset fun y hy => hedge x y (by
      rw [dist_comm]; exact hy.1)
  have h : ({x} : Set X) = Metric.ball x ε \ (Metric.ball x ε \ {x}) := by
    rw [Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))]
  rw [h]
  exact Metric.isOpen_ball.sdiff hfin.isClosed

/-- The "if" direction of Proposition 6.3 of arXiv:1706.04876, for a complex containing every edge
of length `< ε`. -/
theorem continuous_symm_of_isLocallyFinite {K : AbstractSimplicialComplex X}
    (hlf : IsLocallyFinite K) {ε : ℝ} (hε : 0 < ε)
    (hedge : ∀ x y : X, dist x y < ε → ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ) :
    Continuous (realizationEquiv K).symm := by
  classical
  have hstar (v : X) : (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex
      {v}).faces.Finite := by
    refine ((hlf v).biUnion fun σ _ => (σ.powerset : Set (Finset X)).toFinite).subset ?_
    intro ρ hρ
    have hρ' : ρ.Nonempty ∧ ρ ∪ {v} ∈ K :=
      PreAbstractSimplicialComplex.mem_closedStar_nonempty.mp hρ
    exact Set.mem_biUnion (show ρ ∪ {v} ∈ {σ : Finset X | σ ∈ K ∧ v ∈ σ} from ⟨hρ'.2, by simp⟩)
      (by simp)
  rw [(isEmbedding_realization_coe_of_finite_vertex_stars K hstar).continuous_iff]
  have h : ((fun p : Realization K => (p.1 : X → ℝ)) ∘ (realizationEquiv K).symm) =
      fun μ : ComplexThickening K => (μ.1.weights : X → ℝ) := by
    funext μ
    simp [realizationEquiv_symm_val]
  rw [h]
  exact continuous_pi fun x =>
    (continuous_weights_apply (isOpen_singleton_of_isLocallyFinite hlf hε hedge x)).comp
      continuous_subtype_val

/-- **Proposition 6.3** of arXiv:1706.04876: if `K^m` is a metric `r`-thickening and `K` contains
every edge of length less than some `ε > 0`, the inverse `K^m → |K|` of the barycentric map is
continuous if and only if `K` is locally finite. -/
theorem proposition_6_3 (K : AbstractSimplicialComplex X) {r : ℝ}
    (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r)
    (hedge : ∃ ε > 0, ∀ x y : X, dist x y < ε → ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ) :
    Continuous (realizationEquiv K).symm ↔ IsLocallyFinite K := by
  obtain ⟨ε, hε, hedge⟩ := hedge
  exact ⟨isLocallyFinite_of_continuous_symm K hK,
    fun hlf => continuous_symm_of_isLocallyFinite hlf hε hedge⟩

/-- **Corollary 6.4** of arXiv:1706.04876: if `K^m` is a metric `r`-thickening, `K` is locally
finite and contains every edge of length less than some `ε > 0`, then the barycentric map
`|K| → K^m` is a homeomorphism. -/
theorem corollary_6_4 (K : AbstractSimplicialComplex X) {r : ℝ}
    (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r)
    (hedge : ∃ ε > 0, ∀ x y : X, dist x y < ε → ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ)
    (hlf : IsLocallyFinite K) : IsHomeomorph (ComplexThickening.ofRealization K) := by
  have hc := (proposition_6_3 K hK hedge).mpr hlf
  exact (⟨realizationEquiv K, ComplexThickening.continuous_ofRealization K, hc⟩ :
    Realization K ≃ₜ ComplexThickening K).isHomeomorph

/-- The complex `⊥` on `ℝ`, whose faces are the singletons, is locally finite and its faces have
diameter `0`, but the inverse `K^m → |K|` of the barycentric map is not continuous: `K^m` is `ℝ`
and `|K|` is discrete. The edge hypothesis of `proposition_6_3` is needed for its "if"
direction. -/
theorem not_continuous_symm_bot_real :
    IsLocallyFinite (⊥ : AbstractSimplicialComplex ℝ) ∧
      (∀ σ ∈ (⊥ : AbstractSimplicialComplex ℝ), ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 0) ∧
      ¬ Continuous (realizationEquiv (⊥ : AbstractSimplicialComplex ℝ)).symm := by
  have hmem (σ : Finset ℝ) : σ ∈ (⊥ : AbstractSimplicialComplex ℝ) ↔ ∃ v, σ = {v} := Iff.rfl
  refine ⟨fun x => (Set.finite_singleton ({x} : Finset ℝ)).subset fun σ ⟨hσ, hx⟩ => ?_,
    fun σ hσ x hx y hy => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := (hmem σ).mp hσ
    rw [Finset.mem_singleton.mp hx]
    rfl
  · obtain ⟨v, rfl⟩ := (hmem σ).mp hσ
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, dist_self]
  · let μ : ℕ → ComplexThickening (⊥ : AbstractSimplicialComplex ℝ) := fun n =>
      ComplexThickening.dirac ((⊥ : AbstractSimplicialComplex ℝ).singleton_mem (1 / ((n : ℝ) + 1)))
    refine not_continuous_symm_of_tendsto (μ := μ)
      (μ₀ := ComplexThickening.dirac ((⊥ : AbstractSimplicialComplex ℝ).singleton_mem 0)) _ ?_
      ?_
    · refine tendsto_iff_dist_tendsto_zero.mpr ?_
      have h : ∀ n : ℕ, dist (μ n) (ComplexThickening.dirac
          ((⊥ : AbstractSimplicialComplex ℝ).singleton_mem 0)) = 1 / ((n : ℝ) + 1) := fun n => by
        change dist (FiniteProbability.dirac (X := ℝ) _) (FiniteProbability.dirac _) = _
        rw [FiniteProbability.dist_dirac, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      simp only [h]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · intro m n hmn
      simp only [μ, ComplexThickening.dirac, FiniteProbability.support_dirac,
        Finset.singleton_inj] at hmn
      have : (m : ℝ) + 1 = n + 1 := by
        have h1 : (0 : ℝ) < m + 1 := by positivity
        have h2 : (0 : ℝ) < n + 1 := by positivity
        field_simp at hmn
        linarith
      exact_mod_cast add_right_cancel this

/-- **Main Theorem (2)** of arXiv:1706.04876, convention `<`: for `r > 0`, if `VR_<(X; r)` is
locally finite, then the barycentric map `VR_<(X; r) → VR^m_<(X; r)` is a homeomorphism. -/
theorem main_theorem_2_lt {r : ℝ} (hr : 0 < r)
    (hlf : IsLocallyFinite (vietorisRipsLtComplex X hr)) :
    IsHomeomorph (ComplexThickening.ofRealization (vietorisRipsLtComplex X hr)) :=
  corollary_6_4 _ (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ)
    ⟨r, hr, fun _ _ h => exists_mem_vietorisRipsLtComplex hr h⟩ hlf

/-- **Main Theorem (2)** of arXiv:1706.04876, convention `≤`: for `r > 0`, if `VR_≤(X; r)` is
locally finite, then the barycentric map `VR_≤(X; r) → VR^m_≤(X; r)` is a homeomorphism. -/
theorem main_theorem_2_le {r : ℝ} (hr : 0 < r)
    (hlf : IsLocallyFinite (vietorisRipsLeComplex X hr.le)) :
    IsHomeomorph (ComplexThickening.ofRealization (vietorisRipsLeComplex X hr.le)) :=
  corollary_6_4 _ (fun _ hσ => hσ.2)
    ⟨r, hr, fun _ _ h => exists_mem_vietorisRipsLeComplex hr h⟩ hlf

end MetricReconstruction
