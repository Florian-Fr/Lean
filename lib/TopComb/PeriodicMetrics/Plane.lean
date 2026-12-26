module

public import TopComb.PeriodicMetrics.PeriodicMetric
import TopComb.MetricVolume.CubeFaces

/-!
# Periodic metrics on the plane

Let `V` be a real vector space of dimension two.

* `exists_chord`: let `c : [0, 1] → V` be a curve with `c 1 - c 0 = w`, and let `0 < a < 1`. Then
  there are parameters `s < t` such that `c t - c s` is `a • w` or `(1 - a) • w`. Hence the closed
  curve that is defined by `c` in a torus `V / L`, with `w = n • v` and `v ∈ L`, consists of two
  closed curves with the rotation vectors `v` and `(n - 1) • v`
  (`exists_chord_nsmul`).

For a periodic length metric on `V` it follows that:

* `translationLength_nsmul`: the translation length satisfies `ℓ (n • v) = n * ℓ v`;
* `stableNorm_eq_translationLength`: the stable norm of `v ∈ L` is `ℓ v`.

The proof of `exists_chord` uses two coordinates `x`, `y` on `V` with `x w = 1` and `y w = 0`.
Extend `c` to a curve with `c (t + 1) = c t + w`, and let `s₁` and `s₂` be parameters where `y ∘ c`
attains its maximum and its minimum. The function `(s, u) ↦ c (s + u) - c s` is `0` for `u = 0` and
`w` for `u = 1`; its coordinate `y` is at most `0` for `s = s₁` and at least `0` for `s = s₂`. By
the theorem of Poincaré and Miranda it takes the value `a • w`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5.2
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti
open scoped unitInterval

namespace TopComb.PeriodicMetrics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Chords of curves in the plane -/

/-- The theorem of Poincaré and Miranda for a rectangle with sides `[s₁, s₂]` and `[0, 1]`; the case
`s₂ < s₁` is allowed. -/
private theorem exists_eq_rectangle {f g : ℝ → ℝ → ℝ} {s₁ s₂ a : ℝ}
    (hf : Continuous fun q : ℝ × ℝ ↦ f q.1 q.2) (hg : Continuous fun q : ℝ × ℝ ↦ g q.1 q.2)
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, f s₁ u ≤ 0) (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f s₂ u)
    (h₃ : ∀ s, g s 0 ≤ a) (h₄ : ∀ s, a ≤ g s 1) :
    ∃ s ∈ uIcc s₁ s₂, ∃ u ∈ Icc (0 : ℝ) 1, f s u = 0 ∧ g s u = a := by
  let τ : (Fin 2 → I) → ℝ := fun z ↦ s₁ + z 0 * (s₂ - s₁)
  have hτ : Continuous τ := by fun_prop
  let F : (Fin 2 → I) → Fin 2 → ℝ := fun z ↦ ![f (τ z) (z 1), g (τ z) (z 1)]
  have hF : Continuous F := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hf.comp (hτ.prodMk (by fun_prop))
    · exact hg.comp (hτ.prodMk (by fun_prop))
  obtain ⟨z, hz⟩ := MetricVolume.exists_eq_of_le_on_faces hF (y := ![0, a])
    (fun i z hz ↦ by
      fin_cases i
      · have : τ z = s₁ := by simp only [τ]; rw [show z 0 = 0 from hz]; simp
        change f (τ z) (z 1) ≤ 0
        rw [this]
        exact h₁ _ (z 1).2
      · change g (τ z) (z 1) ≤ a
        rw [show z 1 = 0 from hz]
        exact h₃ _)
    (fun i z hz ↦ by
      fin_cases i
      · have : τ z = s₂ := by simp only [τ]; rw [show z 0 = 1 from hz]; simp
        change 0 ≤ f (τ z) (z 1)
        rw [this]
        exact h₂ _ (z 1).2
      · change a ≤ g (τ z) (z 1)
        rw [show z 1 = 1 from hz]
        exact h₄ _)
  refine ⟨τ z, ?_, z 1, (z 1).2, congrFun hz 0, congrFun hz 1⟩
  have h0 := (z 0).2.1
  have h1 := (z 0).2.2
  rcases le_total s₁ s₂ with h | h
  · rw [uIcc_of_le h]
    constructor <;> simp only [τ] <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> simp only [τ] <;> nlinarith

/-- **Chords of a curve in the plane.** Let `c : [0, 1] → V` be a curve in a real vector space of
dimension two with `c 1 = c 0 + w`, and let `0 < a < 1`. Then there are parameters `s < t` such that
`c t - c s` is `a • w` or `(1 - a) • w`. In the second case the parts of `c` on `[0, s]` and
`[t, 1]` have together the displacement `a • w`. -/
theorem exists_chord (hV : finrank ℝ V = 2) {c : ℝ → V} (hc : ContinuousOn c (Icc 0 1)) {w : V}
    (hw : w ≠ 0) (h : c 1 = c 0 + w) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧
      (c t = c s + a • w ∨ c t = c s + (1 - a) • w) := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  -- coordinates
  obtain ⟨w', hw'⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by omega) hw
  let b := basisOfLinearIndependentOfCardEqFinrank hw' (by simp [hV])
  have hb0 : b 0 = w := by simp [b]
  let x : V →L[ℝ] ℝ := (b.coord 0).toContinuousLinearMap
  let y : V →L[ℝ] ℝ := (b.coord 1).toContinuousLinearMap
  have hxw : x w = 1 := by simp [x, ← hb0]
  have hyw : y w = 0 := by simp [y, ← hb0]
  have hinj {v v' : V} (h1 : x v = x v') (h2 : y v = y v') : v = v' :=
    b.ext_elem fun i ↦ by fin_cases i; exacts [h1, h2]
  -- the curve on `[0, 2]` with `C (t + 1) = C t + w`
  let P : ℝ → ℝ := fun t ↦ projIcc 0 1 zero_le_one t
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hcP : Continuous fun t ↦ c (P t) := hc.comp_continuous hP fun t ↦ (projIcc 0 1 _ t).2
  let C : ℝ → V := fun t ↦ c (P t) + c (P (t - 1)) - c 0
  have hC : Continuous C := (hcP.add (hcP.comp (continuous_sub_right 1))).sub continuous_const
  have hP1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P t = t := by simp [P, projIcc_of_mem _ ht]
  have hC1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : C t = c t := by
    have : P (t - 1) = 0 := by simp [P, projIcc_of_le_left zero_le_one (sub_nonpos.2 ht.2)]
    simp [C, hP1 ht, this]
  have hC2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : C (t + 1) = c t + w := by
    have : P (t + 1) = 1 := by
      simp [P, projIcc_of_right_le zero_le_one (le_add_of_nonneg_left ht.1)]
    simp only [C, this, add_sub_cancel_right, hP1 ht, h]
    abel
  -- the maximum and the minimum of the second coordinate
  have hyc : ContinuousOn (fun t ↦ y (c t)) (Icc 0 1) := y.continuous.comp_continuousOn hc
  obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hyc
  obtain ⟨s₂, hs₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hyc
  have hCy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : ∃ t' ∈ Icc (0 : ℝ) 1, y (C t) = y (c t') := by
    rcases le_total t 1 with h1 | h1
    · exact ⟨t, ⟨ht.1, h1⟩, by rw [hC1 ⟨ht.1, h1⟩]⟩
    · have h2 : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨t - 1, h2, ?_⟩
      have := hC2 h2
      rw [sub_add_cancel] at this
      rw [this, map_add, hyw, add_zero]
  have hCs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : C (s + 1) = C s + w := by rw [hC2 hs, hC1 hs]
  obtain ⟨s, hs, u, hu, hy, hx⟩ := exists_eq_rectangle (s₁ := s₁) (s₂ := s₂) (a := a)
    (f := fun s u ↦ y (C (P s + u) - C (P s))) (g := fun s u ↦ x (C (P s + u) - C (P s)))
    (by fun_prop) (by fun_prop)
    (fun u hu ↦ by
      obtain ⟨t', ht', h'⟩ := hCy (t := s₁ + u)
        ⟨by linarith [hs₁.1, hu.1], by linarith [hs₁.2, hu.2]⟩
      rw [hP1 hs₁, map_sub, h', hC1 hs₁]
      exact sub_nonpos.2 (hmax ht'))
    (fun u hu ↦ by
      obtain ⟨t', ht', h'⟩ := hCy (t := s₂ + u)
        ⟨by linarith [hs₂.1, hu.1], by linarith [hs₂.2, hu.2]⟩
      rw [hP1 hs₂, map_sub, h', hC1 hs₂]
      exact sub_nonneg.2 (hmin ht'))
    (fun s ↦ by simpa using ha₀.le)
    (fun s ↦ by
      rw [hCs _ (projIcc 0 1 _ s).2, add_sub_cancel_left, hxw]
      exact ha₁.le)
  have hsI : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs₁ hs₂ hs
  rw [hP1 hsI] at hx hy
  have key : C (s + u) = c s + a • w := by
    have : C (s + u) - C s = a • w := hinj (by simpa [hxw] using hx) (by simpa [hyw] using hy)
    rw [← hC1 hsI, ← this]
    abel
  have haw : a • w ≠ 0 := smul_ne_zero ha₀.ne' hw
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ haw (by
    rw [← h0, add_zero, hC1 hsI] at key
    exact left_eq_add.1 key)
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 ↦ by
    rw [h1, hC2 hsI] at key
    have h2 := congrArg x (add_left_cancel key)
    rw [map_smul, hxw, smul_eq_mul, mul_one] at h2
    exact ha₁.ne h2.symm
  rcases le_total (s + u) 1 with h1 | h1
  · have h2 : s + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsI.1], h1⟩
    exact ⟨s, hsI, s + u, h2, by linarith, .inl (by rw [← hC1 h2, key])⟩
  · have h2 : s + u - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hsI.2]⟩
    refine ⟨s + u - 1, h2, s, hsI, by linarith, .inr ?_⟩
    have h3 := hC2 h2
    rw [sub_add_cancel, key] at h3
    rw [eq_sub_of_add_eq h3, sub_smul, one_smul]
    abel

/-- **Decomposition of loops in a torus** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 8.5.14). Let `c : [0, 1] → V` be a curve in a real vector space of dimension
two with `c 1 = c 0 + n • v`, where `v ≠ 0` and `n ≥ 2`. Then there are parameters `s < t` such that
`c t = c s + v` or `c t = c s + (n - 1) • v`. If `v` belongs to a lattice `L`, then the loop in
`V / L` defined by `c` is composed of the loop that is given by `c` on `[s, t]` and of the loop
that is given by `c` on `[t, 1]` and on `[0, s]`; the rotation vectors are `v` and `(n - 1) • v`, in
one of the two orders. -/
theorem exists_chord_nsmul (hV : finrank ℝ V = 2) {c : ℝ → V} (hc : ContinuousOn c (Icc 0 1))
    {v : V} (hv : v ≠ 0) {n : ℕ} (hn : 2 ≤ n) (h : c 1 = c 0 + n • v) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧
      (c t = c s + v ∨ c t = c s + (n - 1) • v) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ)⁻¹ • n • v = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn0.ne']
  have h2 : (1 - (n : ℝ)⁻¹) • n • v = (n - 1) • v := by
    rw [sub_smul, one_smul, h1, sub_nsmul _ (by omega), one_nsmul]
    exact sub_eq_add_neg _ _
  obtain ⟨s, hs, t, ht, hst, h'⟩ := exists_chord hV hc
    (by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_ne_zero hn0.ne' hv) h
    (inv_pos.2 hn0) (inv_lt_one_of_one_lt₀ hn1)
  rw [h1, h2] at h'
  exact ⟨s, hs, t, ht, hst, h'⟩

/-! ### Translation lengths in the plane -/

namespace PeriodicMetric

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] (d : PeriodicMetric L)
  [IsLengthSpace d.Space]

omit [IsZLattice ℝ L] [DiscreteTopology L] in
/-- The main step: `ℓ v + ℓ ((n - 1) • v) ≤ d (x, x + n • v)`. -/
private theorem translationLength_add_le (hV : finrank ℝ V = 2) {v : V} (hv : v ∈ L) (hv0 : v ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (x : V) :
    d.translationLength v + d.translationLength ((n - 1) • v) ≤ d.dist x (x + n • v) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ, hlt⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal
    (show Dist.dist (d.toSpace x) (d.toSpace (x + n • v)) < d.dist x (x + n • v) + ε by
      rw [dist_toSpace]; linarith)
  let c : ℝ → V := fun t ↦ d.toSpace.symm (γ t)
  have hc : ContinuousOn c (Icc 0 1) := d.toSpace.symm.continuous.comp_continuousOn hγ.continuousOn
  have h0 : c 0 = x := by simp [c, hγ.source]
  have h1 : c 1 = c 0 + n • v := by rw [h0]; simp [c, hγ.target]
  obtain ⟨s, hs, t, ht, hst, h⟩ := exists_chord_nsmul hV hc hv0 hn h1
  have hlen : d.dist (c 0) (c s) + d.dist (c s) (c t) + d.dist (c t) (c 1) ≤
      d.dist x (x + n • v) + ε := by
    have h2 : edist (γ 0) (γ s) + edist (γ s) (γ t) + edist (γ t) (γ 1) ≤
        eVariationOn γ (Icc 0 1) := by
      have e1 := eVariationOn.Icc_add_Icc γ hs.1 hs.2 (mem_univ s)
      have e2 := eVariationOn.Icc_add_Icc γ hst.le ht.2 (mem_univ t)
      simp only [univ_inter] at e1 e2
      rw [← e1, ← e2, add_assoc]
      exact add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1))
        (add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le))
          (eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)))
    have h3 := h2.trans hlt.le
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (d.dist_nonneg _ _) hε.le)] at h3
    exact h3
  have hmem (m : ℕ) : m • v ∈ L := L.nsmul_mem hv m
  have hsplit : (n - 1) • v + v = n • v := by
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  -- the pieces on `[t, 1]` and `[0, s]` form one curve from `c t` to `c s + n • v`
  have h2 : d.dist (c t) (c s + n • v) ≤ d.dist (c 0) (c s) + d.dist (c t) (c 1) := by
    have h3 := d.dist_triangle (c t) (c 1) (c s + n • v)
    rw [h1, d.dist_add_right (hmem n), ← h1] at h3
    linarith
  rcases h with h | h
  · have h4 : c s + n • v = c t + (n - 1) • v := by rw [h, ← hsplit]; abel
    rw [h4] at h2
    have h5 := d.translationLength_le (c t) ((n - 1) • v)
    have h6 := d.translationLength_le (c s) v
    rw [← h] at h6
    linarith
  · have h4 : c s + n • v = c t + v := by rw [h, ← hsplit]; abel
    rw [h4] at h2
    have h5 := d.translationLength_le (c t) v
    have h6 := d.translationLength_le (c s) ((n - 1) • v)
    rw [← h] at h6
    linarith

/-- **In the plane the translation length satisfies `ℓ (n • v) = n * ℓ v`.** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.10.) -/
theorem translationLength_nsmul (hV : finrank ℝ V = 2) {v : V} (hv : v ∈ L) (n : ℕ) :
    d.translationLength (n • v) = n * d.translationLength v := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  refine le_antisymm (d.translationLength_nsmul_le hv n) ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine le_ciInf fun x ↦ ?_
    have := d.translationLength_add_le hV hv hv0 (n := n + 1) (by omega) x
    rw [Nat.add_sub_cancel] at this
    push_cast
    linarith

/-- **In the plane the stable norm of `v ∈ L` is the translation length of `v`.** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 8.5.12.) -/
theorem stableNorm_eq_translationLength (hV : finrank ℝ V = 2) {v : V} (hv : v ∈ L) :
    letI : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
    d.stableNorm v = d.translationLength v := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  refine tendsto_nhds_unique (d.tendsto_translationLength_nsmul_div hv)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [d.translationLength_nsmul hV hv, mul_div_cancel_left₀ _ hn'.ne']

end PeriodicMetric

end TopComb.PeriodicMetrics
