module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Maps between vector spaces with finitely many zeros on a compact set

Let `f : E → W` be a continuous map between finite-dimensional vector spaces with `dim E ≤ dim W`.
It can be changed where its values are small so that it has only finitely many zeros in a given
compact set, and no zeros if `dim E < dim W`. The new map agrees near its zeros with a smooth map,
up to a constant which is a regular value.

* `TopComb.EquivariantZeros.exists_finite_zeros`: the change of a map `E → W`;
* `TopComb.EquivariantZeros.exists_finite_zeros_off`: the change of a map `E × [0, 1] → W`, for
  `dim E + 1 ≤ dim W`, which is zero near a closed set `Q` if the zeros of the map near `Q` lie
  in `Q`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric Filter Function
open scoped unitInterval ContDiff

namespace TopComb.EquivariantZeros

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Finitely many zeros on a compact set.** Let `f : E → W` be continuous, `dim E ≤ dim W`, and
let `S` be a compact subset of `E`. For `η > 0` there is a continuous map `f'` which agrees with `f`
at all points `x` with `‖f x‖ ≥ η` and has only finitely many zeros in `S`. If `dim E < dim W`, the
map `f'` has no zeros. -/
theorem exists_finite_zeros (hd : finrank ℝ E ≤ finrank ℝ W) (f : C(E, W)) {S : Set E}
    (hS : IsCompact S) {η : ℝ} (hη : 0 < η) :
    ∃ f' : C(E, W), (∀ x, η ≤ ‖f x‖ → f' x = f x) ∧ (S ∩ f' ⁻¹' {0}).Finite ∧
      (finrank ℝ E < finrank ℝ W → ∀ x, f' x ≠ 0) := by
  obtain ⟨g, hg, hgf, -⟩ := f.continuous.exists_contDiff_approx ⊤
    (continuous_const (y := η / 8)) fun _ => by positivity
  -- a small regular value
  have hint : interior (g '' (univ ∩ {x | ¬ Surjective (fderiv ℝ g x)})) = ∅ :=
    TauCeti.interior_image_criticalPoints_eq_empty (n := ∞) (fun x _ => hg.contDiffAt) (by simp)
  obtain ⟨w, hw, hwc⟩ := (interior_eq_empty_iff_dense_compl.1 hint).inter_open_nonempty
    (ball 0 (η / 8)) isOpen_ball (nonempty_ball.2 (by positivity))
  rw [mem_ball_zero_iff] at hw
  have hreg (x) (hx : g x = w) : Surjective (fderiv ℝ g x) := by
    by_contra h
    exact hwc ⟨x, ⟨mem_univ _, h⟩, hx⟩
  let χ (x : E) : ℝ := max 0 (min 1 (2 - 2 * ‖f x‖ / η))
  have hχc : Continuous χ := by fun_prop
  let f' : C(E, W) := ⟨fun x => f x + χ x • (g x - w - f x), by
    have := hg.continuous
    fun_prop⟩
  have hz (x) (hx : f' x = 0) : g x = w := by
    have h1 : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h0 : 0 ≤ χ x := le_max_left _ _
    have h2 : ‖g x - w - f x‖ < η / 4 := by
      have := hgf x
      rw [dist_eq_norm] at this
      calc ‖g x - w - f x‖ = ‖(g x - f x) - w‖ := by congr 1; abel
        _ ≤ ‖g x - f x‖ + ‖w‖ := norm_sub_le _ _
        _ < η / 4 := by linarith
    have h3 : ‖f x‖ < η / 4 := by
      have h4 : f x = -(χ x • (g x - w - f x)) := eq_neg_of_add_eq_zero_left hx
      rw [h4, norm_neg, norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt h2
    have h5 : χ x = 1 := by
      have : 2 * ‖f x‖ / η ≤ 1 := (div_le_one hη).2 (by linarith)
      simp only [χ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    change f x + χ x • (g x - w - f x) = 0 at hx
    rw [h5, one_smul, add_sub_cancel] at hx
    exact sub_eq_zero.1 hx
  have hinj (x) (hx : f' x = 0) : finrank ℝ E = finrank ℝ W ∧ Injective (fderiv ℝ g x) := by
    have h := hreg x (hz x hx)
    have h1 : finrank ℝ W ≤ finrank ℝ E :=
      LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ g x).toLinearMap) h
    have h2 := hd.antisymm h1
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2
      (f := (fderiv ℝ g x).toLinearMap)).2 h⟩
  refine ⟨f', fun x hx => ?_, ?_, fun h x hx => h.ne (hinj x hx).1⟩
  · have h : χ x = 0 := by
      have : 2 ≤ 2 * ‖f x‖ / η := (le_div_iff₀ hη).2 (by linarith)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    change f x + χ x • (g x - w - f x) = f x
    rw [h, zero_smul, add_zero]
  · refine (hS.inter_right (isClosed_singleton.preimage f'.continuous)).finite
      (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
    have h1 : ∀ᶠ y in 𝓝[≠] x, g y ≠ w := by
      have h2 := hg.differentiable (by simp) x
      obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz
        (f := (fderiv ℝ g x).toLinearMap)).1 (hinj x hx.2).2
      exact h2.hasFDerivAt.eventually_ne ⟨C, hC⟩
    rw [← disjoint_iff, Filter.disjoint_principal_right]
    filter_upwards [h1] with y hy h2
    exact hy (hz y h2.2)

/-- **Finitely many zeros away from a closed set.** Let `f : E × [0, 1] → W` be continuous,
`dim E + 1 ≤ dim W`, let `Q` be a closed set such that the zeros of `f` near `Q` lie in `Q`, and let
`S` be compact. There is a map `d` which is zero near `Q` such that `f + d` has only finitely many
zeros in `S` outside `Q`, and no such zeros if `dim E + 1 < dim W`. -/
theorem exists_finite_zeros_off (hd : finrank ℝ E + 1 ≤ finrank ℝ W) (f : C(E × I, W))
    {Q U S : Set (E × I)} (hQ : IsClosed Q) (hU : IsOpen U) (hQU : Q ⊆ U)
    (hz : ∀ p ∈ U, f p = 0 → p ∈ Q) (hS : IsCompact S) :
    ∃ d : C(E × I, W), (∀ p ∈ Q, ∀ᶠ q in 𝓝 p, d q = 0) ∧
      {p | p ∈ S ∧ p ∉ Q ∧ f p + d p = 0}.Finite ∧
      (finrank ℝ E + 1 < finrank ℝ W → ∀ p ∈ S, p ∉ Q → f p + d p ≠ 0) := by
  obtain ⟨O₁, hO₁, hQO₁, hO₁U⟩ := normal_exists_closure_subset hQ hU hQU
  obtain ⟨O₀, hO₀, hQO₀, hO₀₁⟩ := normal_exists_closure_subset hQ hO₁ hQO₁
  obtain ⟨l, hl0, hl1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hO₁.isClosed_compl (disjoint_compl_right_iff_subset.2 hO₀₁)
  -- a lower bound between the two open sets
  obtain ⟨η, hη, hηf⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ S ∩ (closure O₁ \ O₀), η ≤ ‖f p‖ := by
    have hc : IsCompact (S ∩ (closure O₁ \ O₀)) :=
      hS.inter_right (isClosed_closure.sdiff hO₀)
    rcases (S ∩ (closure O₁ \ O₀)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn h f.continuous.norm.continuousOn
      exact ⟨‖f x‖, norm_pos_iff.2 fun h0 => hx.2.2 (hQO₀ (hz x (hO₁U hx.2.1) h0)),
        fun y hy => hm hy⟩
  let i : E × I → E × ℝ := Prod.map id Subtype.val
  have hi : Continuous i := by fun_prop
  have hinj : Injective i := injective_id.prodMap Subtype.val_injective
  have hd' : finrank ℝ (E × ℝ) = finrank ℝ E + 1 := by
    rw [Module.finrank_prod, finrank_self]
  obtain ⟨f', hf', hfin, hne⟩ := exists_finite_zeros (hd'.trans_le hd)
    (⟨fun p => f (p.1, projIcc 0 1 zero_le_one p.2), by fun_prop⟩ : C(E × ℝ, W))
    (hS.image hi) hη
  have hf'' (p : E × I) (hp : η ≤ ‖f p‖) : f' (i p) = f p := by
    have h : f (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ)) = f p := by rw [projIcc_val]
    refine (hf' (i p) ?_).trans h
    change η ≤ ‖f (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ))‖
    rwa [h]
  let d : C(E × I, W) := ⟨fun p => l p • (f' (i p) - f p), by fun_prop⟩
  have key (p) (hpS : p ∈ S) (hpQ : p ∉ Q) (hp : f p + d p = 0) : f' (i p) = 0 := by
    have h0 (p) (hpS : p ∈ S) (hpQ : p ∉ Q) (h : p ∈ closure O₁) : f p ≠ 0 := fun h' =>
      hpQ (hz p (hO₁U h) h')
    by_cases h1 : p ∈ O₁
    · refine (h0 p hpS hpQ (subset_closure h1) ?_).elim
      suffices d p = 0 by rwa [this, add_zero] at hp
      change l p • (f' (i p) - f p) = 0
      by_cases h2 : p ∈ O₀
      · rw [hl0 (subset_closure h2)]
        exact zero_smul _ _
      · rw [hf'' p (hηf p ⟨hpS, subset_closure h1, h2⟩), sub_self, smul_zero]
    · change f p + l p • (f' (i p) - f p) = 0 at hp
      rwa [hl1 h1, Pi.one_apply, one_smul, add_sub_cancel] at hp
  refine ⟨d, fun p hp => ?_, ?_, fun h p hpS hpQ hp => hne (hd'.trans_lt h) _ (key p hpS hpQ hp)⟩
  · filter_upwards [hO₀.mem_nhds (hQO₀ hp)] with q hq
    change l q • (f' (i q) - f q) = 0
    rw [hl0 (subset_closure hq)]
    exact zero_smul _ _
  · refine (hfin.preimage hinj.injOn).subset ?_
    rintro p ⟨hpS, hpQ, hp⟩
    exact ⟨⟨p, hpS, rfl⟩, key p hpS hpQ hp⟩

end TopComb.EquivariantZeros
