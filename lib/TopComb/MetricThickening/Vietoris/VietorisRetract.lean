module

public import TopComb.MetricThickening.Vietoris.Retract
public import TopComb.MetricThickening.Vietoris.Basic
import TopComb.MetricThickening.RealizationComplex
import TopComb.MetricThickening.Vietoris.Approximation
import TopComb.MetricThickening.Vietoris.Selection
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Metric thickenings of Vietoris complexes are absolute neighborhood retracts

Let `K` be a simplicial complex on a metric space `X` with open faces, for example the Vietoris
complex of an open cover. Every continuous map `f` from a closed subset `A` of a metrizable space
`Z` to the metric thickening of `K` extends to an open neighborhood of `A`
(`TopComb.exists_continuous_extension_nhds`), so the metric thickening is an absolute neighborhood
retract (`TopComb.HasOpenFaces.isANR_complexThickening`). There is no condition of separability or
completeness on `X`.

The proof is direct. Dugundji's theorem gives an extension `F` of `f` to `Z` with values in the
space of all finitely supported probability measures on `X`. In a neighborhood `N` of `A` the
measures `F z` can be approximated by measures whose supports are faces of `K`, and the
approximation is chosen closer and closer near `A`: a bound for the distance is a continuous
function on `N` that vanishes on `A` (`TopComb.exists_continuous_bound`). The approximations on
`N ∖ A` and the map `f` on `A` together are the extension.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Metric Filter Topology Function TopologicalSpace AbstractSimplicialComplex

universe v u

namespace TopComb

open FiniteProbability ComplexThickening

/-- **A continuous bound.** Let `O 0, O 1, …` be open sets that contain the closed set `A`, where
`O 0` is the whole space. There is a continuous function `θ` that vanishes on `A` and has, at every
point `z` outside of `A`, a value larger than `2⁻ᵏ` for some `k` with `z ∈ O k`. -/
theorem exists_continuous_bound {N : Type v} [MetricSpace N] {A : Set N} (hA : IsClosed A)
    {O : ℕ → Set N} (hO : ∀ k, IsOpen (O k)) (hAO : ∀ k, A ⊆ O k) (h0 : O 0 = univ) :
    ∃ θ : C(N, ℝ), (∀ a ∈ A, θ a = 0) ∧ ∀ z ∉ A, ∃ k, z ∈ O k ∧ (1 / 2) ^ k < θ z := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨.const N 2, fun a ha => ha.elim, fun z _ => ⟨0, h0 ▸ mem_univ z, by norm_num⟩⟩
  -- functions that vanish on `A` and are one outside of `O k`
  have hu (k : ℕ) : ∃ u : C(N, ℝ), EqOn u 0 A ∧ EqOn u 1 (O k)ᶜ ∧ ∀ x, u x ∈ Icc (0 : ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed hA (hO k).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (hAO k))
  choose u huA huO hu using hu
  have hle (k : ℕ) (z : N) : (1 / 2) ^ k * u k z ≤ (1 / 2 : ℝ) ^ k :=
    mul_le_of_le_one_right (by positivity) (hu k z).2
  have hnn (k : ℕ) (z : N) : 0 ≤ (1 / 2 : ℝ) ^ k * u k z := mul_nonneg (by positivity) (hu k z).1
  have hsum : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_two
  have hsumz (z : N) : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * u k z :=
    Summable.of_nonneg_of_le (fun k => hnn k z) (fun k => hle k z) hsum
  have hcont : Continuous fun z => ∑' k : ℕ, (1 / 2 : ℝ) ^ k * u k z :=
    continuous_tsum (fun k => continuous_const.mul (u k).continuous) hsum fun k z => by
      rw [Real.norm_of_nonneg (hnn k z)]
      exact hle k z
  refine ⟨⟨fun z => 2 * (∑' k : ℕ, (1 / 2 : ℝ) ^ k * u k z) + infDist z A,
    (continuous_const.mul hcont).add (continuous_infDist_pt A)⟩, fun a ha => ?_, fun z hz => ?_⟩
  · have (k : ℕ) : u k a = 0 := huA k ha
    simp [this, infDist_zero_of_mem ha]
  · have hd : 0 < infDist z A := (hA.notMem_iff_infDist_pos hne).1 hz
    have hs : 0 ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * u k z := tsum_nonneg fun k => hnn k z
    by_cases h : ∀ k, z ∈ O k
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hd (show (1 / 2 : ℝ) < 1 by norm_num)
      exact ⟨k, h k, hk.trans_le (le_add_of_nonneg_left (by positivity))⟩
    · push Not at h
      -- `m + 1` is the first index of a set that does not contain `z`
      obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 =>
        (h1 ▸ Nat.find_spec h) (h0 ▸ mem_univ z)
      refine ⟨m, not_not.1 (Nat.find_min h (hm ▸ m.lt_succ_self)), ?_⟩
      have h1 : u (m + 1) z = 1 := huO (m + 1) (hm ▸ Nat.find_spec h)
      have h2 := (hsumz z).le_tsum (m + 1) fun k _ => hnn k z
      rw [h1, mul_one, pow_succ] at h2
      change _ < 2 * (∑' k : ℕ, (1 / 2 : ℝ) ^ k * u k z) + infDist z A
      linarith

variable {X : Type u} [MetricSpace X]

/-- **Extension to a neighborhood.** Let `K` be a simplicial complex with open faces on a metric
space. Every continuous map from a closed subset `A` of a metrizable space to the metric thickening
of `K` extends to an open neighborhood of `A`. -/
theorem exists_continuous_extension_nhds {K : AbstractSimplicialComplex X} (hK : HasOpenFaces K)
    {Z : Type v} [TopologicalSpace Z] [MetrizableSpace Z] {A : Set Z} (hA : IsClosed A)
    (f : C(A, ComplexThickening K)) :
    ∃ (N : Set Z) (_ : IsOpen N) (hAN : A ⊆ N) (f' : C(N, ComplexThickening K)),
      ∀ a : A, f' ⟨a, hAN a.2⟩ = f a := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isOpen_empty, subset_rfl, f, fun a => a.2.elim⟩
  let := metrizableSpaceMetric Z
  obtain ⟨P⟩ := ScalePartition.nonempty X
  obtain ⟨x₀, -⟩ := (f ⟨hne.some, hne.some_mem⟩).1.support_nonempty
  obtain ⟨F, hF⟩ := exists_continuous_extension_finiteProbability hA hne
    (continuous_subtype_val.comp f.continuous)
  -- the points at which good pairs exist at a scale at most `2⁻ᵏ`
  let O (k : ℕ) : Set Z := {z | ∃ n ≥ k, ∃ B, P.IsGood K x₀ n B (F z)}
  have hO (k : ℕ) : IsOpen (O k) := by
    have : O k = ⋃ n ≥ k, ⋃ B, F ⁻¹' {ν | P.IsGood K x₀ n B ν} := by
      ext z; simp [O]
    rw [this]
    exact isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun B =>
      (P.isOpen_setOf_isGood K x₀ n B).preimage F.continuous
  have hAO (k : ℕ) : A ⊆ O k := fun a ha => by
    have h1 := P.eventually_exists_isGood hK x₀ (f ⟨a, ha⟩).2
    obtain ⟨n, ⟨B, hB⟩, hn⟩ := (h1.and (eventually_ge_atTop k)).exists
    exact ⟨n, hn, B, by rw [hF ⟨a, ha⟩]; exact hB⟩
  let N : Set Z := O 0
  let A' : Set N := Subtype.val ⁻¹' A
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  obtain ⟨θ, hθ0, hθ⟩ := exists_continuous_bound hA' (O := fun k => Subtype.val ⁻¹' O k)
    (fun k => (hO k).preimage continuous_subtype_val) (fun k z hz => hAO k hz)
    (eq_univ_of_forall fun z => z.2)
  -- the approximation on the complement of `A`
  let F' : (A'ᶜ : Set N) → FiniteProbability X := fun z => F z.1
  have hF' : Continuous F' := F.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨S⟩ := ScaleSelection.nonempty P K x₀ hF' (θ := fun z => θ z.1)
    (θ.continuous.comp continuous_subtype_val) fun z => by
      obtain ⟨k, ⟨n, hn, B, hB⟩, hk⟩ := hθ z.1 z.2
      exact ⟨n, B, hB, (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hk⟩
  obtain ⟨G, -, -, -, hG, -⟩ := S.exists_approximation hF'
  -- the extension
  let f' (z : N) : ComplexThickening K :=
    if h : z ∈ A' then f ⟨z, h⟩ else toThickening K (G ⟨z, h⟩)
  have hf'A (z : N) (h : z ∈ A') : f' z = f ⟨z, h⟩ := dite_eq_left h
  have hθnn (z : N) : 0 ≤ θ z := by
    by_cases h : z ∈ A'
    · exact (hθ0 z h).ge
    · obtain ⟨k, -, hk⟩ := hθ z h
      exact (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k).trans hk.le
  have hdist (z : N) : dist (f' z).1 (F z) ≤ 13 * θ z * linearExt (radialWeight x₀) (F z) := by
    by_cases h : z ∈ A'
    · rw [hf'A z h, hF ⟨z, h⟩, comp_apply, dist_self]
      exact mul_nonneg (mul_nonneg (by norm_num) (hθnn z))
        (zero_le_one.trans (one_le_linearExt_radialWeight x₀ _))
    · rw [show f' z = toThickening K (G ⟨z, h⟩) from dite_eq_right h]
      exact hG ⟨z, h⟩
  have hcont : Continuous f' := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    by_cases h : z₀ ∈ A'
    · refine tendsto_iff_dist_tendsto_zero.2 ?_
      have hb : Continuous fun z : N => 13 * θ z * linearExt (radialWeight x₀) (F z) +
          dist (F z) (F z₀) :=
        ((continuous_const.mul θ.continuous).mul ((continuous_linearExt_radialWeight x₀).comp
          (F.continuous.comp continuous_subtype_val))).add
          ((F.continuous.comp continuous_subtype_val).dist continuous_const)
      refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_)
        (by simpa [hθ0 z₀ h] using hb.tendsto z₀)
      have : (f' z₀).1 = F z₀ := by rw [hf'A z₀ h, hF ⟨z₀, h⟩]; rfl
      calc dist (f' z) (f' z₀) = dist (f' z).1 (F z₀) := by rw [← this]; rfl
        _ ≤ dist (f' z).1 (F z) + dist (F z) (F z₀) := dist_triangle _ _ _
        _ ≤ _ := add_le_add (hdist z) le_rfl
    · have hc : ContinuousOn f' A'ᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((toThickening K).continuous.comp G.continuous).congr fun z => ?_
        exact (show f' z.1 = toThickening K (G ⟨z.1, z.2⟩) from dite_eq_right z.2).symm
      exact hc.continuousAt (hA'.isOpen_compl.mem_nhds h)
  exact ⟨N, hO 0, hAO 0, ⟨f', hcont⟩, fun a => hf'A _ a.2⟩

/-- The metric thickening of a complex with open faces is an absolute neighborhood extensor for
metrizable spaces. -/
theorem HasOpenFaces.isANE_complexThickening {K : AbstractSimplicialComplex X}
    (hK : HasOpenFaces K) : IsANE.{v} (ComplexThickening K) :=
  fun _ _ _ _ hA f => exists_continuous_extension_nhds hK hA f

/-- **Metric thickenings are absolute neighborhood retracts.** Let `K` be a simplicial complex on a
metric space such that every face lies in an open set all of whose nonempty finite subsets are
faces, for example the Vietoris complex of an open cover. Then the metric thickening of `K` is an
absolute neighborhood retract for metrizable spaces. -/
theorem HasOpenFaces.isANR_complexThickening {K : AbstractSimplicialComplex X}
    (hK : HasOpenFaces K) : IsANR.{v} (ComplexThickening K) :=
  hK.isANE_complexThickening.isANR

end TopComb
