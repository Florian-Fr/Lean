module

public import TopComb.Probability.RandomGraph.TorsionPatternMoments
public import TopComb.Probability.RandomGraph.TorsionExteriorFilling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Isolated patterns with filled boundary in random complexes

Let a ridge pattern of dimension `d ≥ 2` with `N` facets and `R` interior ridges have trivial
integral kernel and a kernel vector `z` modulo a prime `ℓ`, and let `W` be the number of ridges in
the support of `∂z`.

* `goodProb_ge`: for a fixed placement, the probability that the pattern is isolated in `Y_d(n, p)`
  and that the image of `∂z` is a combination of boundaries of exterior facets is at least
  `1 - W (d + 1) / (p (n - d - R))` times the probability that the pattern is isolated;
* `sq_le_hasOrder_mul`: the resulting finite lower bound for the probability that
  `H_{d-1}(Y_d(n, p); ℤ)` has an element of order `ℓ`;
* `eventually_le_hasOrder`: if any `k ≥ 1` facets of the pattern have together at least `k + δ`
  labels, and `n p` is bounded away from `0` and at most `a log n` with `a R < δ ≤ d`, then the
  number of isolated placements is concentrated, and the lower limit of this probability is at least
  the square of the limit of the conditional probability in `goodProb_ge`;
* `tendsto_hasOrder`: if moreover `n p → ∞`, then the probability tends to one;
* `sq_le_liminf_hasOrder`: for `p = c / n` with fixed `c > W (d + 1)` the lower limit of the
  probability is at least `(1 - W (d + 1) / c)²`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.SetChain TopComb.Expansion
open scoped Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

namespace RidgePattern

variable {Λ V : Type} [LinearOrder Λ] [LinearOrder V] [Fintype V] {d ℓ : ℕ}

/-- The placement `φ` is isolated and the image of `∂z` is filled by exterior facets. -/
def Good (P : RidgePattern Λ d) (z : Finset Λ →₀ ZMod ℓ) (φ : Λ ↪ V)
    (X : Finset (SizeFaces V (d + 1))) : Prop :=
  P.IsolatedIn φ (facetSet X) ∧
    P.FilledIn φ (facetSet X) (chainMap (ZMod ℓ) φ (bd (ZMod ℓ) z))

variable (P : RidgePattern Λ d)

omit [Fintype V] in
theorem card_support_chainMap_le {R : Type} [CommRing R] (φ : Λ ↪ V) (c : Finset Λ →₀ R) :
    #(chainMap R φ c).support ≤ #c.support := by
  have h : (chainMap R φ c).support ⊆ c.support.image (Finset.map φ) := by
    intro θ hθ
    obtain ⟨s, hs, h⟩ := exists_of_chainMap_apply_ne_zero φ c (Finsupp.mem_support_iff.1 hθ)
    exact Finset.mem_image.2 ⟨s, Finsupp.mem_support_iff.2 hs, h⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- **Filling the boundary of an isolated pattern.** For a fixed placement, the pattern is isolated
and the image of `∂z` is filled by exterior facets with probability at least
`1 - W (d + 1) / (p (n - d - R))` times the probability that the pattern is isolated. -/
theorem goodProb_ge [Fintype Λ] [Fact ℓ.Prime] {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z)
    (φ : Λ ↪ V) (hΛ : Fintype.card Λ < Fintype.card V) (hn : d + #P.ridges < Fintype.card V)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    P.isolationProb φ p * (1 - (#(bd (ZMod ℓ) z).support : ℝ) *
        ((d + 1 : ℝ) / (p * (Fintype.card V - d - #P.ridges : ℕ)))) ≤
      ∑ X ∈ univ.filter (P.Good z φ), bernoulliSubsetWeight p X := by
  let S : Finset (Finset V) := P.ridges.image (Finset.map φ)
  have hScard : #S = #P.ridges := Finset.card_image_of_injective _ (Finset.map_injective φ)
  have hS (r : Finset V) : r ∈ S ↔ ∃ s ∈ P.ridges, s.map φ = r := by simp [S]
  let ξ : Finset V →₀ ZMod ℓ := chainMap (ZMod ℓ) φ (bd (ZMod ℓ) z)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ univ.map φ := by
    by_contra! h
    have h1 := Finset.card_le_card (fun v _ => h v : (univ : Finset V) ⊆ univ.map φ)
    rw [Finset.card_map, Finset.card_univ, Finset.card_univ] at h1
    omega
  have hsuppz : supp (ZMod ℓ) (Set.univ : Set (Finset Λ)) (d + 1) z :=
    (supp_iff (ZMod ℓ)).2 fun T hT => ⟨trivial, P.card_facets T (hz.supported T hT)⟩
  have hbdz := (supp_iff (ZMod ℓ)).1 (supp_bd (ZMod ℓ) (fun _ _ _ _ => trivial) hsuppz)
  have hξ : ∀ r ∈ ξ.support, #r = d ∧ r ∉ S := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := exists_of_chainMap_apply_ne_zero φ _ (Finsupp.mem_support_iff.1 hr)
    refine ⟨by rw [Finset.card_map]; exact (hbdz s hs).2, fun h => ?_⟩
    obtain ⟨s', hs', h'⟩ := (hS _).1 h
    rw [Finset.map_inj] at h'
    exact hs (h' ▸ hz.bd_eq_zero s' hs')
  have key := exterior_fillProb (K := ZMod ℓ) d S (P.present φ) (P.forbidden φ)
    (P.disjoint_present_forbidden φ)
    (fun θ hθ => by
      obtain ⟨r, hr, hrθ⟩ := P.exists_ridge_of_mem φ hθ
      exact ⟨r.map φ, (hS _).2 ⟨r, hr, rfl⟩, hrθ⟩)
    (by rw [hScard]; exact hn) ξ u
    (fun r hr => by
      obtain ⟨s, hs, rfl⟩ := (hS r).1 hr
      rw [Finset.card_map, P.card_ridges s hs])
    (fun r hr h => by
      obtain ⟨s, hs, rfl⟩ := (hS r).1 hr
      exact hu (Finset.map_subset_map.2 (Finset.subset_univ s) h))
    hξ (by rw [bd_chainMap _ φ.injective, bd_bd, map_zero]) hp hp'
  rw [hScard] at key
  refine le_trans ?_ (key.trans (le_of_eq
    (Finset.sum_congr (Finset.ext fun X => ?_) fun _ _ => rfl)))
  · refine mul_le_mul_of_nonneg_left ?_
      (Finset.sum_nonneg fun X _ => bernoulliSubsetWeight_nonneg hp.le hp' X)
    have h1 : (#ξ.support : ℝ) ≤ #(bd (ZMod ℓ) z).support := by
      exact_mod_cast card_support_chainMap_le φ _
    have h2 : 0 ≤ (d + 1 : ℝ) / (p * (Fintype.card V - d - #P.ridges : ℕ)) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  · rw [Finset.mem_filter, P.mem_samples_iff, Finset.mem_filter]
    simp only [mem_univ, true_and, Good]
    refine and_congr_right fun _ => ?_
    unfold ExteriorFills FilledIn
    refine exists_congr fun c => and_congr_right fun _ => ?_
    constructor
    · intro h θ hθ
      obtain ⟨⟨t, ht, h1⟩, h2⟩ := h θ (Finsupp.mem_support_iff.2 hθ)
      exact ⟨⟨t, ht, h1⟩, h1 ▸ t.property, fun r hr => h2 _ ((hS _).2 ⟨r, hr, rfl⟩)⟩
    · intro h θ hθ
      obtain ⟨h1, _, h2⟩ := h θ (Finsupp.mem_support_iff.1 hθ)
      refine ⟨h1, fun r hr => ?_⟩
      obtain ⟨s, hs, rfl⟩ := (hS r).1 hr
      exact h2 s hs

/-- **Finite lower bound for the probability of torsion.** Here `N q` is the expected number of
isolated placements, `q` being the probability that a fixed placement is isolated, and `π` is a
lower bound for the conditional probability that the boundary is filled. -/
theorem sq_le_hasOrder_mul [Fintype Λ] [Fact ℓ.Prime] (hd : 2 ≤ d) (hP : P.IntegralKernelTrivial)
    {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hΛ : Fintype.card Λ < Fintype.card V)
    (hΛ' : 2 * Fintype.card Λ ≤ Fintype.card V) (hn : d + #P.ridges < Fintype.card V)
    {π q ε : ℝ} (hπ : 0 ≤ π)
    (hπ' : π ≤ 1 - (#(bd (ZMod ℓ) z).support : ℝ) *
        ((d + 1 : ℝ) / (p * (Fintype.card V - d - #P.ridges : ℕ))))
    (hε : 0 ≤ ε) (hq : ∀ φ : Λ ↪ V, P.isolationProb φ p = q)
    (exc : (Λ ↪ V) → (Λ ↪ V) → Prop) (s : ℕ) (hs : ∀ φ, #(univ.filter (exc φ)) ≤ s)
    (hpair : ∀ φ ψ : Λ ↪ V, overlap φ ψ ≠ 0 → ¬ exc φ ψ →
      ((p : ℝ)⁻¹) ^ #(P.commonFacets φ ψ) *
        ((1 - p : ℝ)⁻¹) ^ (#(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2) ≤
          ε * (Fintype.card V : ℝ) ^ overlap φ ψ) :
    π ^ 2 * ((Fintype.card (Λ ↪ V) : ℝ) * q) ^ 2 ≤
      (linialMeshulam V d p).real (hasOrder V d ℓ) *
        (((Fintype.card (Λ ↪ V) : ℝ) * q) ^ 2 *
          (1 + (2 * (Fintype.card Λ + 1) : ℝ) ^ Fintype.card Λ * ε) +
        s * ((Fintype.card (Λ ↪ V) : ℝ) * q)) := by
  obtain ⟨φ₀⟩ : Nonempty (Λ ↪ V) := Function.Embedding.nonempty_of_card_le hΛ.le
  have hq0 : 0 ≤ q := hq φ₀ ▸ P.isolationProb_nonneg φ₀ hp.le hp'.le
  refine (P.sq_mul_le_eventProb_mul hp.le hp'.le hq0 hπ (P.Good z)
    (fun φ X hX => (P.mem_samples_iff φ X).2 hX.1) (fun φ => ?_)
    (P.sum_jointProb_le hd hp hp' hε hq hΛ' exc s hs hpair)).trans ?_
  · refine le_trans ?_ (P.goodProb_ge hz φ hΛ hn hp hp'.le)
    rw [hq φ, mul_comm]
    exact mul_le_mul_of_nonneg_left hπ' hq0
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [linialMeshulam_real_eq, bernoulliEventProb_setOf, bernoulliEventProb_setOf]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
      fun X _ _ => bernoulliSubsetWeight_nonneg hp.le hp'.le X
    obtain ⟨φ, h1, h2⟩ := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, hasOrder_of_filled hd P hP hz φ h1 h2⟩

omit [LinearOrder Λ] [Fintype V] in
private theorem card_le_overlap [Fintype Λ] (φ ψ : Λ ↪ V) (A : Finset Λ)
    (h : ∀ i ∈ A, ∃ j, ψ j = φ i) : #A ≤ overlap φ ψ := by
  rcases isEmpty_or_nonempty Λ with h0 | h0
  · rw [Finset.eq_empty_of_isEmpty A]; exact Nat.zero_le _
  choose! f hf using h
  exact Finset.card_le_card_of_injOn f
    (fun i hi => mem_filter.2 ⟨mem_univ _, i, (hf i hi).symm⟩)
    fun i hi j hj he => φ.injective ((hf i hi).symm.trans (by rw [he, hf j hj]))

omit [LinearOrder Λ] [Fintype V] in
/-- Two placements with a common interior ridge have at least `d` common vertices. -/
theorem le_overlap_of_commonRidges [Fintype Λ] (φ ψ : Λ ↪ V)
    (h : (P.commonRidges φ ψ).Nonempty) : d ≤ overlap φ ψ := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨hr, s, _, hsr⟩ := mem_filter.1 hr
  rw [← P.card_ridges r hr]
  refine card_le_overlap φ ψ r fun i hi => ?_
  have h1 : φ i ∈ s.map ψ := hsr ▸ Finset.mem_map_of_mem φ hi
  obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h1
  exact ⟨j, hj⟩

omit [Fintype V] in
/-- The labels of the common facets of two placements give common vertices. -/
theorem card_biUnion_le_overlap [Fintype Λ] (φ ψ : Λ ↪ V) :
    #((P.commonFacets φ ψ).biUnion id) ≤ overlap φ ψ := by
  refine card_le_overlap φ ψ _ fun i hi => ?_
  obtain ⟨T, hT, hiT⟩ := mem_biUnion.1 hi
  obtain ⟨_, U, _, hU⟩ := mem_filter.1 hT
  have h1 : φ i ∈ U.map ψ := hU ▸ Finset.mem_map_of_mem φ hiT
  obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h1
  exact ⟨j, hj⟩

end RidgePattern

/-- If `p ≤ a log n / n`, then `(1 - p)^{-n} ≤ n^b` for large `n` and `b > a`. -/
theorem eventually_inv_pow_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (p : ℕ → unitInterval)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2 ∧ ((1 - p n : ℝ)⁻¹) ^ n ≤ (n : ℝ) ^ b := by
  have h0 : Tendsto (fun n : ℕ => a * (Real.log n / n)) atTop (𝓝 0) := by
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul a
    simpa using h1
  have hb : 0 < b := ha.trans hab
  have h2 : 0 < min (1 / 2) (1 - a / b) :=
    lt_min (by norm_num) (sub_pos.2 ((div_lt_one hb).2 hab))
  filter_upwards [hlog, h0.eventually_lt_const h2, eventually_ge_atTop 1] with n h3 h4 h5
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  have h6 : (p n : ℝ) ≤ a * (Real.log n / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn]; linarith
  have h7 : (p n : ℝ) ≤ 1 / 2 := h6.trans (h4.le.trans (min_le_left _ _))
  have h8 : (p n : ℝ) ≤ 1 - a / b := h6.trans (h4.le.trans (min_le_right _ _))
  refine ⟨h7, ?_⟩
  have hq : 0 < 1 - (p n : ℝ) := by linarith
  have h9 : -Real.log (1 - p n) ≤ p n / (1 - p n) := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    have h' : (p n : ℝ) / (1 - p n) = (1 - (p n : ℝ))⁻¹ - 1 := by field_simp; ring
    rw [h']; linarith
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h10 : (n : ℝ) * (p n / (1 - p n)) ≤ b * Real.log n := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    have h11 : a ≤ b * (1 - p n) := by
      have := mul_le_mul_of_nonneg_left (show a / b ≤ 1 - p n by linarith) hb.le
      rwa [mul_div_cancel₀ _ hb.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_right h11 hlogn]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.2 hq), Real.rpow_def_of_pos hn,
    Real.log_inv, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h9 hn.le]

namespace RidgePattern

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ] {d ℓ : ℕ} (P : RidgePattern Λ d)

omit [LinearOrder Λ] in
/-- **Uniform comparison of pairs.** Let `n p` be bounded away from `0` and at most `a log n` with
`a R < δ ≤ d`, where `R` is the number of interior ridges. Then there is a sequence `ε n → 0` such
that, for large `n`, the ratio in `jointProb_le` is at most `ε n * n^r` for all pairs of placements
with `r > 0` common vertices and `k` common facets for which `k = 0` or `k + δ ≤ r`. -/
theorem exists_pair_bound {δ : ℕ} (hδ : δ ≤ d) {a c₀ : ℝ} (ha : 0 < a) (haR : a * #P.ridges < δ)
    (hc₀ : 0 < c₀) (p : ℕ → unitInterval) (hlow : ∀ᶠ n : ℕ in atTop, c₀ ≤ n * p n)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧
        ∀ φ ψ : Λ ↪ Fin n, overlap φ ψ ≠ 0 →
          (#(P.commonFacets φ ψ) = 0 ∨ #(P.commonFacets φ ψ) + δ ≤ overlap φ ψ) →
          ((p n : ℝ)⁻¹) ^ #(P.commonFacets φ ψ) *
            ((1 - p n : ℝ)⁻¹) ^ (#(P.commonRidges φ ψ) * n + #P.ridges ^ 2) ≤
              ε n * (n : ℝ) ^ overlap φ ψ := by
  let R : ℝ := #P.ridges
  have hR : 0 ≤ R := Nat.cast_nonneg _
  obtain ⟨b, hab, hbR⟩ : ∃ b, a < b ∧ b * R < δ := by
    have h1 : 0 < (δ - a * R) / (R + 1) := div_pos (sub_pos.2 haR) (by positivity)
    refine ⟨a + (δ - a * R) / (R + 1), by linarith, ?_⟩
    have h2 : (δ - a * R) / (R + 1) * (R + 1) = δ - a * R := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hb : 0 < b := ha.trans hab
  let e : ℝ := min (δ - b * R) 1
  have he : 0 < e := lt_min (sub_pos.2 hbR) one_pos
  let K₀ : ℝ := max 1 c₀⁻¹
  let M : ℝ := K₀ ^ #P.facets * 2 ^ (#P.ridges ^ 2)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hM : 0 ≤ M := by positivity
  refine ⟨fun n => M * (n : ℝ) ^ (-e), ?_, fun n => by positivity, ?_⟩
  · simpa using ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul M
  filter_upwards [hlow, eventually_inv_pow_le ha hab p hlog, eventually_ge_atTop 1]
    with n h1 ⟨h2, h3⟩ h6
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h6
  have hp : 0 < (p n : ℝ) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h)
    linarith
  have hq : 0 < 1 - (p n : ℝ) := by linarith
  refine ⟨hp, by linarith, fun φ ψ hr hcase => ?_⟩
  have hpinv : (p n : ℝ)⁻¹ ≤ K₀ * n := by
    rw [inv_le_iff_one_le_mul₀ hp]
    have h7 : c₀⁻¹ * c₀ ≤ K₀ * (n * p n) :=
      mul_le_mul (le_max_right _ _) h1 hc₀.le (by positivity)
    rw [inv_mul_cancel₀ hc₀.ne'] at h7
    linarith
  let k := #(P.commonFacets φ ψ)
  let t := #(P.commonRidges φ ψ)
  have hk : k ≤ #P.facets := Finset.card_filter_le _ _
  have ht : t ≤ #P.ridges := Finset.card_filter_le _ _
  have hk1 : ((p n : ℝ)⁻¹) ^ k ≤ K₀ ^ #P.facets * (n : ℝ) ^ (k : ℝ) := by
    refine (pow_le_pow_left₀ (inv_nonneg.2 hp.le) hpinv k).trans ?_
    rw [mul_pow, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₀ hk) (by positivity)
  have ht1 : ((1 - p n : ℝ)⁻¹) ^ (t * n + #P.ridges ^ 2) ≤
      (n : ℝ) ^ (b * t) * 2 ^ (#P.ridges ^ 2) := by
    rw [pow_add, mul_comm t n, pow_mul, Real.rpow_mul hn.le, Real.rpow_natCast]
    have h7 : (1 - p n : ℝ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hq (by norm_num)]; linarith
    have h8 : 0 ≤ (1 - p n : ℝ)⁻¹ := inv_nonneg.2 hq.le
    gcongr
  have hexp : (k : ℝ) + b * t ≤ -e + overlap φ ψ := by
    have ht' : b * t ≤ b * R := mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) hb.le
    have he1 : e ≤ δ - b * R := min_le_left _ _
    have he2 : e ≤ 1 := min_le_right _ _
    rcases hcase with hk0 | h7
    · by_cases ht0 : t = 0
      · have h7 : (1 : ℝ) ≤ overlap φ ψ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
        rw [show k = 0 from hk0, ht0]
        push_cast
        linarith
      · have h7 := P.le_overlap_of_commonRidges φ ψ
          (Finset.card_pos.1 (Nat.pos_of_ne_zero ht0))
        have h8 : (δ : ℝ) ≤ overlap φ ψ := by exact_mod_cast hδ.trans h7
        rw [show k = 0 from hk0]
        push_cast
        linarith
    · have h8 : (k : ℝ) + δ ≤ overlap φ ψ := by exact_mod_cast h7
      linarith
  calc _ ≤ K₀ ^ #P.facets * (n : ℝ) ^ (k : ℝ) *
        ((n : ℝ) ^ (b * t) * 2 ^ (#P.ridges ^ 2)) := mul_le_mul hk1 ht1 (by positivity)
          (by positivity)
    _ = M * (n : ℝ) ^ ((k : ℝ) + b * t) := by
        rw [Real.rpow_add hn]; simp only [M]; ring
    _ ≤ M * (n : ℝ) ^ (-e + (overlap φ ψ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) hM
    _ = _ := by rw [Real.rpow_add hn, Real.rpow_natCast]; ring

/-- **Concentration of the number of isolated placements.** Let any `k ≥ 1` facets of the pattern
have together at least `k + δ` labels, where `δ ≤ d`, and let `n p` be bounded away from `0` and at
most `a log n` with `a R < δ`. If the conditional probability that the boundary is filled is at
least `π` for large `n`, then the lower limit of the probability that `H_{d-1}(Y_d(n, p); ℤ)` has an
element of order `ℓ` is at least `π²`. -/
theorem eventually_le_hasOrder [Fact ℓ.Prime] (hd : 2 ≤ d) (hP : P.IntegralKernelTrivial)
    {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z) {δ : ℕ} (hδ : δ ≤ d)
    (hcover : ∀ K ⊆ P.facets, K.Nonempty → #K + δ ≤ #(K.biUnion id))
    {a c₀ : ℝ} (ha : 0 < a) (haR : a * #P.ridges < δ) (hc₀ : 0 < c₀) (p : ℕ → unitInterval)
    (hlow : ∀ᶠ n : ℕ in atTop, c₀ ≤ n * p n)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) {π : ℝ} (hπ : 0 ≤ π)
    (hπ' : ∀ᶠ n : ℕ in atTop, π ≤ 1 - (#(bd (ZMod ℓ) z).support : ℝ) *
        ((d + 1 : ℝ) / (p n * (n - d - #P.ridges : ℕ)))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      π ^ 2 - η ≤ (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ) := by
  obtain ⟨ε, hε, hε0, hpair⟩ := P.exists_pair_bound hδ ha haR hc₀ p hlow hlog
  let C : ℝ := (2 * (Fintype.card Λ + 1) : ℝ) ^ Fintype.card Λ
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun n : ℕ => π ^ 2 * (C * ε n)) atTop (𝓝 0) := by
    simpa using (hε.const_mul C).const_mul (π ^ 2)
  filter_upwards [hpair, hπ', hlim.eventually_lt_const hη,
    eventually_ge_atTop (2 * Fintype.card Λ + Fintype.card Λ + d + #P.ridges + 1)]
    with n ⟨hp, hp1, h1⟩ h4 h5 h6
  have hq : 0 < 1 - (p n : ℝ) := by linarith
  obtain ⟨φ₀⟩ : Nonempty (Λ ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hmain := P.sq_le_hasOrder_mul (V := Fin n) hd hP hz (p n) hp hp1
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (q := P.isolationProb φ₀ (p n)) (ε := ε n) hπ
    (by rw [Fintype.card_fin]; exact h4) (hε0 n)
    (fun φ => P.isolationProb_eq_isolationProb φ φ₀ _) (fun _ _ => False) 0 (fun φ => by simp)
    (fun φ ψ hr _ => by
      rw [Fintype.card_fin]
      refine h1 φ ψ hr (or_iff_not_imp_left.2 fun hk0 => ?_)
      exact (hcover (P.commonFacets φ ψ) (Finset.filter_subset _ _)
        (Finset.card_pos.1 (Nat.pos_of_ne_zero hk0))).trans (P.card_biUnion_le_overlap φ ψ))
  have hμ : 0 < ((Fintype.card (Λ ↪ Fin n) : ℝ) * P.isolationProb φ₀ (p n)) ^ 2 := by
    have h7 : 0 < (Fintype.card (Λ ↪ Fin n) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨φ₀⟩
    rw [isolationProb_eq]
    positivity
  rw [Nat.cast_zero, zero_mul, add_zero, mul_comm (((Fintype.card (Λ ↪ Fin n) : ℝ) * _) ^ 2),
    ← mul_assoc] at hmain
  have h7 := le_of_mul_le_mul_right hmain hμ
  have h8 : (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ) ≤ 1 := measureReal_le_one
  have h10 : 0 ≤ C * ε n := mul_nonneg hC (hε0 n)
  change π ^ 2 ≤ _ * (1 + C * ε n) at h7
  generalize (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ) = x at *
  by_contra hx
  push Not at hx
  nlinarith [mul_le_mul_of_nonneg_right hx.le h10, mul_nonneg hη.le h10]

/-- A subset of the vertices with a bounded number of elements deleted does not change the order of
the expected degree. -/
theorem tendsto_natCast_sub_div (k : ℕ) :
    Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub (by omega), sub_div, div_self hn0]

/-- **Torsion is typical at slowly growing density.** Let any `k ≥ 1` facets of the pattern have
together at least `k + δ` labels, where `δ ≤ d`. If `n p → ∞` and `n p ≤ a log n` with `a R < δ`,
where `R` is the number of interior ridges, then `H_{d-1}(Y_d(n, p); ℤ)` has an element of order `ℓ`
with probability tending to one. -/
theorem tendsto_hasOrder [Fact ℓ.Prime] (hd : 2 ≤ d) (hP : P.IntegralKernelTrivial)
    {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z) {δ : ℕ} (hδ : δ ≤ d)
    (hcover : ∀ K ⊆ P.facets, K.Nonempty → #K + δ ≤ #(K.biUnion id))
    {a : ℝ} (ha : 0 < a) (haR : a * #P.ridges < δ) (p : ℕ → unitInterval)
    (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ))
      atTop (𝓝 1) := by
  let W : ℝ := #(bd (ZMod ℓ) z).support
  have h1 : Tendsto (fun n : ℕ => (p n : ℝ) * (n - d - #P.ridges : ℕ)) atTop atTop := by
    refine (htop.atTop_mul_pos one_pos (tendsto_natCast_sub_div (d + #P.ridges))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.sub_sub]
    field_simp
  have h2 : Tendsto (fun n : ℕ => W * ((d + 1 : ℝ) / (p n * (n - d - #P.ridges : ℕ))))
      atTop (𝓝 0) := by
    simpa using (h1.const_div_atTop (d + 1 : ℝ)).const_mul W
  rw [tendsto_order]
  constructor
  · intro x hx
    let e : ℝ := min ((1 - x) / 4) 1
    have he : 0 < e := lt_min (by linarith) one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have he4 : e ≤ (1 - x) / 4 := min_le_left _ _
    have h3 := P.eventually_le_hasOrder hd hP hz hδ hcover ha haR one_pos p
      (htop.eventually_ge_atTop 1) hlog (π := 1 - e) (by linarith)
      (by filter_upwards [h2.eventually_lt_const he] with n hn; linarith) he
    filter_upwards [h3] with n hn
    nlinarith
  · intro x hx
    exact Eventually.of_forall fun n => measureReal_le_one.trans_lt hx

/-- **Torsion at fixed large density.** Under the same condition on the pattern, with `1 ≤ δ`, let
`p = c / n` with fixed `c > W (d + 1)`. Then the lower limit of the probability that
`H_{d-1}(Y_d(n, p); ℤ)` has an element of order `ℓ` is at least `(1 - W (d + 1) / c)²`. -/
theorem sq_le_liminf_hasOrder [Fact ℓ.Prime] (hd : 2 ≤ d) (hP : P.IntegralKernelTrivial)
    {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z) {δ : ℕ} (hδ0 : 1 ≤ δ) (hδ : δ ≤ d)
    (hcover : ∀ K ⊆ P.facets, K.Nonempty → #K + δ ≤ #(K.biUnion id))
    {W c : ℝ} (hW : (#(bd (ZMod ℓ) z).support : ℝ) ≤ W) (hc0 : 0 < c) (hc : W * (d + 1) < c)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / n) :
    (1 - W * (d + 1) / c) ^ 2 ≤ liminf (fun n : ℕ =>
      (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ)) atTop := by
  have hW0 : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have hnp : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n = c := by
    filter_upwards [hp, eventually_ge_atTop 1] with n h1 hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [h1, mul_div_cancel₀ _ hn0]
  have h1 : Tendsto (fun n : ℕ => (p n : ℝ) * (n - d - #P.ridges : ℕ)) atTop (𝓝 c) := by
    have h := (tendsto_natCast_sub_div (d + #P.ridges)).const_mul c
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hp] with n h1
    rw [h1, Nat.sub_sub]
    ring
  have h2 : Tendsto (fun n : ℕ => 1 - W * ((d + 1 : ℝ) / (p n * (n - d - #P.ridges : ℕ))))
      atTop (𝓝 (1 - W * ((d + 1) / c))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.div h1 hc0.ne').const_mul W)
  let q : ℝ := 1 - W * (d + 1) / c
  have hq0 : 0 < q := sub_pos.2 ((div_lt_one hc0).2 hc)
  have hq1 : q ≤ 1 := by
    have : 0 ≤ W * (d + 1) / c := by positivity
    linarith
  obtain ⟨a, ha, haR⟩ : ∃ a : ℝ, 0 < a ∧ a * #P.ridges < δ := by
    refine ⟨1 / (#P.ridges + 1), by positivity, ?_⟩
    have h3 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ0
    refine lt_of_lt_of_le ?_ h3
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n := by
    have h3 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
    filter_upwards [hnp, h3.eventually_ge_atTop c] with n h4 h5
    rw [h4]
    exact h5
  refine le_of_forall_pos_le_add fun x hx => ?_
  let e : ℝ := min (x / 4) q
  have he : 0 < e := lt_min (by linarith) hq0
  have heq : e ≤ q := min_le_right _ _
  have hex : e ≤ x / 4 := min_le_left _ _
  have h3 := P.eventually_le_hasOrder hd hP hz hδ hcover ha haR hc0 p
    (hnp.mono fun n h => h.ge) hlog (π := q - e) (by linarith)
    (by
      have h4 : q - e < 1 - W * ((d + 1) / c) := by
        rw [← mul_div_assoc]
        change q - e < q
        linarith
      filter_upwards [h2.eventually_const_lt h4] with n hn
      have h5 : 0 ≤ (d + 1 : ℝ) / (p n * (n - d - #P.ridges : ℕ)) :=
        div_nonneg (by positivity) (mul_nonneg (p n).2.1 (Nat.cast_nonneg _))
      linarith [mul_le_mul_of_nonneg_right hW h5]) he
  have h4 : (q - e) ^ 2 - e ≤ liminf (fun n : ℕ =>
      (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ)) atTop :=
    le_liminf_of_le (IsCoboundedUnder.of_frequently_le (a := 1)
      (Frequently.of_forall fun n => measureReal_le_one)) h3
  change q ^ 2 ≤ _
  nlinarith

end RidgePattern

end TopComb.LinialMeshulam
