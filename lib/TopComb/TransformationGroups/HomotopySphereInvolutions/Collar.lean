module

public import TopComb.Smooth.SphereCollar
public import TopComb.TransformationGroups.HomotopySphereInvolutions.Basic
import TopComb.Index.EquivHopf.ManifoldRetraction
import TauCeti.Geometry.Manifold.Immersion.Differential
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Collars of cylinders over compact manifolds from boundary defining functions

* `TopComb.exists_cylinderCollar`: a smooth function `w(x, s)` on `M × [0, 1]`, for a compact smooth
  manifold `M`, that vanishes for `s = 0` and is at least `c s` has a smooth collar function
  `S(x, τ)`, so that `w(x, S(x, τ))` depends only on `τ` near the boundary. For a function `w` that
  is invariant under an action, the map `(x, τ) ↦ (x, S(x, τ))` gives an invariant collar.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module TopComb.Whitney Manifold

open scoped Manifold ContDiff

namespace TopComb

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- **Collar functions.** Let `M` be compact, let `w` be smooth on `M × [0, 1]` with `w(x, 0) = 0`
and `c s ≤ w(x, s)` for some `c > 0`. For every `ε₀ > 0` there are a smooth function `S(x, τ)` on
`M × ℝ` and `ε, δ > 0` such that

* `S(x, τ) = 0` for `τ ≤ 0`, `S(x, τ) = τ` for `τ ≥ ε₀`, and `S(x, ·)` has a positive derivative
  for `τ > 0`;
* `S(x, τ) < δ` and `w(x, S(x, τ)) = exp(-1/τ)²` for `0 < τ < ε`;
* `w(x, s)` is injective in `s` for `0 < s < δ`. -/
theorem exists_cylinderCollar [Nonempty M] {w : M × ℝ → ℝ}
    (hw : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w (univ ×ˢ Icc 0 1))
    (h0 : ∀ x, w (x, 0) = 0) {c : ℝ} (hc : 0 < c) (hcw : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, c * s ≤ w (x, s))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (S : M × ℝ → ℝ) (ε δ : ℝ),
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ S ∧ 0 < ε ∧ ε < ε₀ ∧ 0 < δ ∧ δ < 1 ∧ ∀ x,
      (∀ t ≤ 0, S (x, t) = 0) ∧ (∀ t, ε₀ ≤ t → S (x, t) = t) ∧
      (∀ t, 0 < t → ∃ d, 0 < d ∧ HasDerivAt (fun t => S (x, t)) d t) ∧
      (∀ t, 0 < t → t < ε → S (x, t) < δ ∧ w (x, S (x, t)) = expNegInvGlue t ^ 2) ∧
      ∀ s s', 0 < s → s < δ → 0 < s' → s' < δ → w (x, s) = w (x, s') → s = s' := by
  obtain ⟨N, e, he', hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  have he : IsSmoothEmbedding (𝓡 n) (𝓡 N) ∞ e :=
    ⟨he'.isImmersion_of_injective_mfderiv (by simp) hinj, hemb.isEmbedding⟩
  obtain ⟨d₀, r, hr⟩ := EquivHopf.exists_smooth_nearest_retraction he
  obtain ⟨κ, hκ, hκe, hκI, hκs⟩ := exists_even_sq
  obtain ⟨χ, hχ₀, hχ₁, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 N)
    (s := (thickening (d₀ / 2) (range e))ᶜ) (t := range e) isOpen_thickening.isClosed_compl
    (isCompact_range he.contMDiff.continuous).isClosed (disjoint_compl_left_iff_subset.2
      (self_subset_thickening (half_pos hr.pos) _))
  let V : ℝ × Euc N → ℝ := fun p => χ p.2 * w (r p.2, κ p.1)
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.2 ∈ thickening d₀ (range e)
    · refine (χ.contMDiff.contDiff.comp contDiff_snd).contDiffAt.mul
        (contMDiffAt_iff_contDiffAt.1 ?_)
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Euc N) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × Euc N => (r p.2, κ p.1)) p :=
        ((hr.smooth.contMDiffAt (isOpen_thickening.mem_nhds hp)).comp p
          contDiff_snd.contMDiff.contMDiffAt).prodMk
            (hκ.comp contDiff_fst).contMDiff.contMDiffAt
      exact (hw _ ⟨mem_univ _, hκI _⟩).comp_of_eq (t := univ ×ˢ Icc 0 1) (s := univ) h1
        (fun q _ => ⟨mem_univ _, hκI _⟩) rfl |>.contMDiffAt univ_mem
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : p.2 ∈ (cthickening (d₀ / 2) (range e))ᶜ := fun h =>
        hp (cthickening_subset_thickening' hr.pos (by linarith [hr.pos]) _ h)
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_cthickening.isOpen_compl.mem_nhds h1)] with q hq
      have h2 : χ q.2 = 0 := hχ₀ fun h => hq (thickening_subset_cthickening _ _ h)
      simp only [V, h2, zero_mul]
  have hVe : IsEvenX V := fun r y => by simp only [V, hκe]
  have hκ0 : κ 0 = 0 := by rw [hκs 0 (by norm_num)]; norm_num
  have hV0 : ∀ y, V (0, y) = 0 := fun y => by simp only [V, hκ0, h0, mul_zero]
  have hχe : ∀ x, χ (e x) = 1 := fun x =>
    hχ₁ (mem_range_self x)
  have hVs : ∀ (x : M) (s : ℝ), V (s, e x) = w (x, κ s) := fun x s => by
    simp only [V]
    rw [hχe, hr.leftInverse x, one_mul]
  have hVq : ∀ y ∈ range e, 0 < evenQuot V (0, y) := by
    rintro _ ⟨x, rfl⟩
    refine hc.trans_le (ge_of_tendsto (x := 𝓝[≠] (0 : ℝ)) (f := fun r => evenQuot V (r, e x))
      (((contDiff_evenQuot hV).continuous.comp (Continuous.prodMk_left (e x))).tendsto 0
        |>.mono_left nhdsWithin_le_nhds) ?_)
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 < 1 / 2 :=
      (continuous_pow 2).continuousAt.eventually_lt_const (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with r hr hr'
    have h2 := evenQuot_spec hV hVe (r, e x)
    rw [hV0, zero_add, hVs x r, smul_eq_mul, hκs r hr'.le] at h2
    have h3 := hcw x (r ^ 2) ⟨sq_nonneg r, by linarith⟩
    rw [h2, mul_comm] at h3
    exact le_of_mul_le_mul_left h3 (sq_pos_of_ne_zero hr)
  obtain ⟨S, ε, δ, hε, hε', hδ, h⟩ := exists_collarFunction
    (isCompact_range he.contMDiff.continuous) hV hVe hV0 hVq hε₀
  -- Small values of the collar function.
  have hSc : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : M × ℝ => S (e p.1, p.2) := fun p =>
    ((h (e p.1) (mem_range_self _)).1 p.2).contMDiffAt.comp p
      (f := fun p : M × ℝ => (e p.1, p.2))
      ((he.contMDiff.contMDiffAt.comp p contMDiffAt_fst).prodMk_space contMDiffAt_snd)
  obtain ⟨U₁, U₂, -, hU₂, hU₁, h0U, hU⟩ := generalized_tube_lemma
    (isCompact_univ (X := M))
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_lt hSc.continuous
      (continuous_const (y := min δ (1 / 2)))) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      change S (e x, 0) < _
      rw [(h (e x) (mem_range_self x)).2.1 0 le_rfl]
      exact lt_min hδ (by norm_num))
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0U rfl)
  have hsmall : ∀ (x : M) (t : ℝ), 0 < t → t < ε₁ →
      S (e x, t) < min δ (1 / 2) := fun x t ht ht' => hU (a := (x, t)) ⟨hU₁ (mem_univ x), hε₁' (by
    rwa [mem_ball_zero_iff, Real.norm_of_nonneg ht.le])⟩
  have hsq : ∀ (x : M) (s : ℝ), 0 ≤ s → s ≤ 1 / 2 →
      V (√s, e x) = w (x, s) := fun x s hs hs' => by
    rw [hVs, hκs _ (by rwa [Real.sq_sqrt hs]), Real.sq_sqrt hs]
  refine ⟨_, min ε ε₁, min δ (1 / 2), hSc, lt_min hε hε₁, (min_le_left _ _).trans_lt hε',
    lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun x => ?_⟩
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := h (e x) (mem_range_self x)
  refine ⟨h1, h2, h3, fun t ht ht' => ?_, fun s s' hs hs' ht ht' he => ?_⟩
  · have ht₁ := lt_min_iff.1 ht'
    have h6 := hsmall x t ht ht₁.2
    refine ⟨h6, ?_⟩
    have h7 : 0 ≤ S (e x, t) := by
      have hm : MonotoneOn (fun t => S (e x, t)) (Ici 0) := monotoneOn_of_deriv_nonneg
        (convex_Ici 0) (hSc.continuous.comp (Continuous.prodMk_right x)).continuousOn
        (fun t ht => by
          rw [interior_Ici] at ht
          obtain ⟨d, -, hd⟩ := h3 t ht
          exact hd.differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Ici] at ht
          obtain ⟨d, hd, hd'⟩ := h3 t ht
          exact hd'.deriv ▸ hd.le
      exact (h1 0 le_rfl).symm.trans_le (hm self_mem_Ici (mem_Ici.2 ht.le) ht.le)
    rw [← hsq x _ h7 (h6.trans_le (min_le_right _ _)).le]
    exact (h4 t ht ht₁.1).2
  · have hs₁ := lt_min_iff.1 hs'
    have ht₁ := lt_min_iff.1 ht'
    exact h5 s s' hs hs₁.1 ht ht₁.1 (by rw [hsq x s hs.le hs₁.2.le, hsq x s' ht.le ht₁.2.le, he])

end TopComb
