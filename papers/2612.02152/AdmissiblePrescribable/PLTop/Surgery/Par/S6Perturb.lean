module

public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# A fibrewise injective map stays injective under a small shift `g • v`

`f` continuous on a compact `K`, injective on each fibre of `π`, `g` continuous on `K`. If `K` is
covered by open sets on each of which `κ |g x − g x'| ≤ ‖f x − f x'‖` (for `x`, `x'` in the same
fibre), then `f + g • v` is fibrewise injective on `K` for all small `v`.

Proof: a Lebesgue number `ε` for the cover. Pairs closer than `ε` lie in one set of the cover,
and there the margin forces `g x = g x'`, hence `f x = f x'`. Pairs at least `ε` apart have
`‖f x − f x'‖ ≥ c > 0` by compactness, while `‖(g x' − g x) • v‖ ≤ 2 B ‖v‖`.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

namespace S6

variable {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Fibrewise far pairs have images uniformly far apart. -/
theorem exists_pos_le_dist_fib {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ContinuousOn f K) {π : E → ℝ} (hπ : Continuous π)
    (hinj : ∀ x ∈ K, ∀ x' ∈ K, π x = π x' → f x = f x' → x = x') {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > 0, ∀ x ∈ K, ∀ x' ∈ K, π x = π x' → ρ ≤ dist x x' → c ≤ ‖f x - f x'‖ := by
  set P := (K ×ˢ K) ∩ ({p : E × E | π p.1 = π p.2} ∩ {p : E × E | ρ ≤ dist p.1 p.2})
  have hP : IsCompact P := (hK.prod hK).inter_right
    ((isClosed_eq (hπ.comp continuous_fst) (hπ.comp continuous_snd)).inter
      (isClosed_le continuous_const continuous_dist))
  rcases P.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx x' hx' hπx hd => absurd
      (show (x, x') ∈ P from ⟨⟨hx, hx'⟩, hπx, hd⟩) ?_⟩
    rw [he]; exact id
  have hcont : ContinuousOn (fun p : E × E => ‖f p.1 - f p.2‖) P :=
    ((hf.comp continuousOn_fst fun p (hp : p ∈ P) => hp.1.1).sub
      (hf.comp continuousOn_snd fun p (hp : p ∈ P) => hp.1.2)).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hP.exists_isMinOn hne hcont
  refine ⟨‖f p₀.1 - f p₀.2‖, ?_, fun x hx x' hx' hπx hd =>
    isMinOn_iff.1 hmin (x, x') ⟨⟨hx, hx'⟩, hπx, hd⟩⟩
  refine norm_pos_iff.2 fun h => ?_
  have h1 := hinj _ hp₀.1.1 _ hp₀.1.2 hp₀.2.1 (sub_eq_zero.1 h)
  have h2 : ρ ≤ dist p₀.1 p₀.2 := hp₀.2.2
  rw [h1, dist_self] at h2
  linarith

/-- **A fibrewise injective map stays fibrewise injective under a small shift `g • v`.** -/
theorem injOn_add_smul_of_cover {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ContinuousOn f K) {g : E → ℝ} (hg : ContinuousOn g K) {π : E → ℝ} (hπ : Continuous π)
    (hinj : ∀ x ∈ K, ∀ x' ∈ K, π x = π x' → f x = f x' → x = x')
    {ι : Type*} {O : ι → Set E} (hO : ∀ i, IsOpen (O i)) (hcov : K ⊆ ⋃ i, O i)
    {κ : ℝ} (hκ : 0 < κ)
    (hloc : ∀ i, ∀ x ∈ K, x ∈ O i → ∀ x' ∈ K, x' ∈ O i → π x = π x' →
      κ * |g x - g x'| ≤ ‖f x - f x'‖) :
    ∃ s > 0, ∀ v : F, ‖v‖ < s → ∀ x ∈ K, ∀ x' ∈ K, π x = π x' →
      f x + g x • v = f x' + g x' • v → x = x' := by
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hK hO hcov
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_dist_fib hK hf hπ hinj hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  set B' := max B 0 + 1 with hB'
  have hB'0 : 0 < B' := by positivity
  refine ⟨min κ (c / (2 * B')), lt_min hκ (by positivity), ?_⟩
  intro v hv x hx x' hx' hπx heq
  have hv1 : ‖v‖ < κ := hv.trans_le (min_le_left _ _)
  have hv2 : ‖v‖ < c / (2 * B') := hv.trans_le (min_le_right _ _)
  have hdiff : f x - f x' = (g x' - g x) • v := by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, heq, add_comm]
  have hnorm : ‖f x - f x'‖ = |g x - g x'| * ‖v‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  by_cases hd : dist x x' < ε
  · obtain ⟨i, hi⟩ := hleb x hx
    have hxi : x ∈ O i := hi (mem_ball_self hε)
    have hx'i : x' ∈ O i := hi (by rw [mem_ball, dist_comm]; exact hd)
    have h1 := hloc i x hx hxi x' hx' hx'i hπx
    rw [hnorm] at h1
    have hg0 : g x - g x' = 0 := by
      by_contra hne
      have hpos : 0 < |g x - g x'| := abs_pos.2 hne
      have : |g x - g x'| * ‖v‖ < κ * |g x - g x'| := by
        rw [mul_comm κ]; exact mul_lt_mul_of_pos_left hv1 hpos
      linarith
    refine hinj x hx x' hx' hπx ?_
    rw [← sub_eq_zero, ← norm_eq_zero, hnorm, hg0, abs_zero, zero_mul]
  · have h1 := hfar x hx x' hx' hπx (not_lt.1 hd)
    rw [hnorm] at h1
    have hg2 : |g x - g x'| ≤ 2 * B' := by
      have h3 := hB x hx
      have h4 := hB x' hx'
      rw [Real.norm_eq_abs] at h3 h4
      have := abs_sub (g x) (g x')
      have : B ≤ max B 0 := le_max_left _ _
      linarith
    have : |g x - g x'| * ‖v‖ < c := by
      calc |g x - g x'| * ‖v‖ ≤ 2 * B' * ‖v‖ := mul_le_mul_of_nonneg_right hg2 (norm_nonneg _)
        _ < 2 * B' * (c / (2 * B')) := mul_lt_mul_of_pos_left hv2 (by positivity)
        _ = c := by field_simp
    linarith

end S6

end AdmissiblePrescribable
