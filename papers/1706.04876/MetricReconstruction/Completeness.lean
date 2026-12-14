module

public import MetricReconstruction.Basic
public import MetricReconstruction.Nerve
public import MetricReconstruction.Crushing
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TopComb.MetricThickening.Mass
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Vietoris–Rips thickenings are usually not complete: Theorems D.1, D.2 of arXiv:1706.04876

The skeleta `S_k(K^m)` of a metric thickening, the laws with at most `k` support points, are
closed (`isClosed_skeleton`): a law with more than `k` support points keeps that many support
points under small perturbations, since each of its atoms attracts some mass of every nearby law
(`TopComb.FiniteProbability.exists_mem_support_dist_lt`). They cover `K^m`. If every law can be
approximated by laws with arbitrarily many support points, each skeleton has empty interior, and
by Baire's theorem `K^m` is not complete (`not_completeSpace_of_forall_exists`).

A law `μ` with an atom `x₀` is perturbed by spreading the mass of `x₀` uniformly over points
`y₀, …, y_{m−1}` near `x₀` (`exists_spread`). For Theorem D.1 the points are taken near `x₀` in a
space without isolated points; for Theorem D.2 they are taken on a segment from `x₀` in the convex
set `C`, towards another support point when there is one, which keeps the support diameter at most
`r`.
-/

noncomputable section

open Topology Filter TopComb Metric

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

/-- The skeleton `S_k(K^m)`: the laws of `K^m` with at most `k` support points. -/
def skeleton {S : Type*} [SetLike S (Finset X)] (K : S) (k : ℕ) : Set (ComplexThickening K) :=
  {μ | μ.1.weights.support.card ≤ k}

theorem isClosed_skeleton {S : Type*} [SetLike S (Finset X)] (K : S) (k : ℕ) :
    IsClosed (skeleton K k) := by
  have h := (FiniteProbability.isOpen_lt_card_support (X := X) k).preimage
    (continuous_subtype_val (p := fun μ : FiniteProbability X => μ.weights.support ∈ K))
  rw [← isOpen_compl_iff]
  convert h using 1
  ext μ
  simp [skeleton]

/-- If every law of a nonempty thickening is a limit of laws with arbitrarily many support
points, the thickening is not complete (Baire's theorem for the skeleta). -/
theorem not_completeSpace_of_forall_exists {S : Type*} [SetLike S (Finset X)] {K : S}
    [Nonempty (ComplexThickening K)]
    (h : ∀ μ : ComplexThickening K, ∀ k : ℕ, ∀ ε > 0,
      ∃ ν : ComplexThickening K, dist ν μ < ε ∧ k < ν.1.weights.support.card) :
    ¬ CompleteSpace (ComplexThickening K) := by
  intro _
  have hcover : ⋃ k, skeleton K k = Set.univ :=
    Set.eq_univ_of_forall fun μ => Set.mem_iUnion.mpr
      ⟨μ.1.weights.support.card, (le_rfl : μ.1.weights.support.card ≤ _)⟩
  obtain ⟨k, μ, hμ⟩ := nonempty_interior_of_iUnion_of_closed (isClosed_skeleton K) hcover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior μ hμ
  obtain ⟨ν, hν, hk⟩ := h μ k ε hε
  exact absurd (interior_subset (hball hν)) (not_le.mpr hk)

/-- Spreading the mass of an atom `x₀` of `μ` uniformly over the distinct points `y₀, …, y_{m−1}`
within distance `δ` of `x₀` gives a law within distance `δ` of `μ`, whose support contains the
`yⱼ` and is contained in the union of the support of `μ` and the `yⱼ`. -/
theorem exists_spread (μ : FiniteProbability X) {x₀ : X} (hx₀ : x₀ ∈ μ.weights.support) {m : ℕ}
    (hm : 0 < m) (y : Fin m → X) {δ : ℝ} (hy : ∀ j, dist (y j) x₀ ≤ δ) :
    ∃ μ' : FiniteProbability X, dist μ' μ ≤ δ ∧ (∀ j, y j ∈ μ'.weights.support) ∧
      ∀ z ∈ μ'.weights.support, z ∈ μ.weights.support ∨ ∃ j, z = y j := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let u := faceBarycenter (Finset.univ : Finset (Fin m)) hne
  let π := FiniteProbability.Coupling.prod μ u
  let ρ : FiniteProbability (X × Fin m) :=
    ⟨⟨π.weights, fun p => π.nonneg p, π.total⟩⟩
  let T : X × Fin m → X := fun p => if p.1 = x₀ then y p.2 else p.1
  have hρμ : FiniteProbability.map Prod.fst ρ = μ := by
    apply FiniteProbability.ext
    rw [FiniteProbability.weights_map]
    exact π.fst_eq
  have hu (j : Fin m) : 0 < u.weights j := weights_faceBarycenter_pos hne (Finset.mem_univ j)
  have hρ (p : X × Fin m) : ρ.weights p = μ.weights p.1 * u.weights p.2 :=
    FiniteProbability.Coupling.weights_prod μ u p
  refine ⟨FiniteProbability.map T ρ, ?_, fun j => ?_, fun z hz => ?_⟩
  · calc dist (FiniteProbability.map T ρ) μ =
          dist (FiniteProbability.map T ρ) (FiniteProbability.map Prod.fst ρ) := by rw [hρμ]
      _ ≤ _ := FiniteProbability.dist_map_map_le T Prod.fst ρ
      _ ≤ δ := ?_
    calc ρ.linearExt (fun p => dist (T p) p.1) ≤ ρ.linearExt fun _ => δ :=
          FiniteProbability.linearExt_mono _ fun p _ => by
            simp only [T]
            split_ifs with h
            · rw [h]; exact hy p.2
            · rw [dist_self]; exact (dist_nonneg).trans (hy p.2)
      _ = δ := FiniteProbability.linearExt_const _ _
  · rw [FiniteProbability.support_map]
    refine Finset.mem_image.mpr ⟨(x₀, j), Finsupp.mem_support_iff.mpr ?_, by simp [T]⟩
    rw [hρ]
    exact (mul_pos (lt_of_le_of_ne (μ.nonneg x₀) (Ne.symm (Finsupp.mem_support_iff.mp hx₀)))
      (hu j)).ne'
  · rw [FiniteProbability.support_map] at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simp only [T]
    split_ifs with h
    · exact Or.inr ⟨p.2, rfl⟩
    · left
      have hp' := Finsupp.mem_support_iff.mp hp
      rw [hρ] at hp'
      exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp')

omit [MetricSpace X] in
/-- The spread law has more than `k` support points when `m = k + 1` and the `yⱼ` are distinct. -/
theorem lt_card_support_of_injective {μ' : FiniteProbability X} {k : ℕ} {y : Fin (k + 1) → X}
    (hy : Function.Injective y) (hmem : ∀ j, y j ∈ μ'.weights.support) :
    k < μ'.weights.support.card := by
  have h := Finset.card_le_card_of_injOn y (s := Finset.univ) (fun j _ => hmem j)
    (hy.injOn)
  simpa using h

/-- **Theorem D.1** of arXiv:1706.04876: if `X` is a nonempty metric space without isolated points,
then `VR^m_<(X; r)` is not complete for every `r > 0`. -/
theorem theorem_D_1 [Nonempty X] (hX : ∀ x : X, (𝓝[≠] x).NeBot) {r : ℝ} (hr : 0 < r) :
    ¬ CompleteSpace (ComplexThickening (vietorisRipsLt X r)) := by
  classical
  have : Nonempty (ComplexThickening (vietorisRipsLt X r)) :=
    ⟨ComplexThickening.dirac (singleton_mem_vietorisRipsLt hr (Classical.arbitrary X))⟩
  refine not_completeSpace_of_forall_exists fun μ k ε hε => ?_
  obtain ⟨ρ, hρr, hρ⟩ := exists_lt_forall_dist_le μ.1.support_nonempty μ.2.2
  obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (hρ x₀ hx₀ x₀ hx₀)
  set δ := min (ε / 2) ((r - ρ) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hρr))
  have hinf : (Metric.ball x₀ δ).Infinite :=
    infinite_of_mem_nhds (hx := hX x₀) x₀ (Metric.ball_mem_nhds x₀ hδ)
  let e := hinf.natEmbedding
  let y : Fin (k + 1) → X := fun j => (e j).1
  have hyinj : Function.Injective y := fun i j h =>
    Fin.ext (e.injective (Subtype.ext h))
  have hyx (j : Fin (k + 1)) : dist (y j) x₀ < δ := (e j).2
  obtain ⟨μ', hd, hmem, hsupp⟩ :=
    exists_spread μ.1 hx₀ (Nat.succ_pos k) y (δ := δ) fun j => (hyx j).le
  have hface : μ'.weights.support ∈ vietorisRipsLt X r := by
    refine ⟨μ'.support_nonempty, fun a ha b hb => ?_⟩
    have hδr : 2 * δ ≤ r - ρ := by
      have := min_le_right (ε / 2) ((r - ρ) / 2); linarith
    rcases hsupp a ha with ha | ⟨i, rfl⟩ <;> rcases hsupp b hb with hb | ⟨j, rfl⟩
    · exact (hρ a ha b hb).trans_lt hρr
    · have := dist_triangle a x₀ (y j)
      have := hρ a ha x₀ hx₀
      have := hyx j
      rw [dist_comm x₀] at *
      linarith
    · have := dist_triangle (y i) x₀ b
      have := hρ x₀ hx₀ b hb
      have := hyx i
      linarith
    · have := dist_triangle (y i) x₀ (y j)
      have := hyx i
      have := hyx j
      rw [dist_comm x₀] at *
      linarith
  refine ⟨⟨μ', hface⟩, hd.trans_lt ?_, lt_card_support_of_injective hyinj hmem⟩
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

section ConvexSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of a segment `[x₀, x₁]` is no farther from `z` than the farther endpoint. -/
theorem dist_lineMap_le {x₀ x₁ z : E} {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : dist x₀ z ≤ r) (h1 : dist x₁ z ≤ r) : dist (x₀ + t • (x₁ - x₀)) z ≤ r := by
  rw [dist_eq_norm] at *
  have h : x₀ + t • (x₁ - x₀) - z = (1 - t) • (x₀ - z) + t • (x₁ - z) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  nlinarith

/-- **Theorem D.2** of arXiv:1706.04876: if `C` is an infinite convex subset of a real normed space
(such as `ℝⁿ`), then `VR^m_≤(C; r)` is not complete for every `r > 0`. -/
theorem theorem_D_2 {C : Set E} (hC : Convex ℝ C) (hinf : C.Infinite) {r : ℝ} (hr : 0 < r) :
    ¬ CompleteSpace (ComplexThickening (vietorisRipsLe C r)) := by
  classical
  have : Nonempty C := hinf.nonempty.to_subtype
  have : Nonempty (ComplexThickening (vietorisRipsLe C r)) :=
    ⟨ComplexThickening.dirac (singleton_mem_vietorisRipsLe hr.le (Classical.arbitrary C))⟩
  refine not_completeSpace_of_forall_exists fun μ k ε hε => ?_
  set s := μ.1.weights.support
  obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
  -- a second point `x₁ ≠ x₀` of `C` within distance `r` of the support
  obtain ⟨x₁, hx₁ne, hx₁⟩ : ∃ x₁ : C, x₁ ≠ x₀ ∧ ∀ z ∈ s, dist x₁ z ≤ r := by
    by_cases h : ∃ x₁ ∈ s, x₁ ≠ x₀
    · obtain ⟨x₁, hx₁s, hne⟩ := h
      exact ⟨x₁, hne, fun z hz => μ.2.2 x₁ hx₁s z hz⟩
    · push Not at h
      obtain ⟨w, hw, hwne⟩ := (hinf.sdiff (Set.finite_singleton (x₀ : E))).nonempty
      replace hwne : w ≠ (x₀ : E) := hwne
      set D := ‖w - (x₀ : E)‖
      have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
      set a := min 1 (r / D)
      have ha0 : 0 < a := lt_min one_pos (div_pos hr hD)
      have ha1 : a ≤ 1 := min_le_left _ _
      have hmem : (x₀ : E) + a • (w - x₀) ∈ C := by
        have := hC.add_smul_sub_mem x₀.2 hw ⟨ha0.le, ha1⟩
        exact this
      refine ⟨⟨_, hmem⟩, fun h' => ?_, fun z hz => ?_⟩
      · have h'' := congrArg Subtype.val h'
        simp only [add_eq_left, smul_eq_zero, ha0.ne', false_or, sub_eq_zero] at h''
        exact hwne h''
      · rw [h z hz, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ha0.le]
        calc a * D ≤ r / D * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
          _ = r := div_mul_cancel₀ r hD.ne'
  set D := dist x₁ x₀
  have hD : 0 < D := dist_pos.mpr hx₁ne
  have hDr : D ≤ r := hx₁ x₀ hx₀
  set τ := min 1 (ε / 2 / D)
  have hτ0 : 0 < τ := lt_min one_pos (div_pos (half_pos hε) hD)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτD : τ * D ≤ ε / 2 := by
    calc τ * D ≤ ε / 2 / D * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = ε / 2 := div_mul_cancel₀ _ hD.ne'
  let t : Fin (k + 1) → ℝ := fun j => τ * ((j : ℝ) + 1) / ((k : ℝ) + 1)
  have ht0 (j : Fin (k + 1)) : 0 ≤ t j := by positivity
  have ht1 (j : Fin (k + 1)) : t j ≤ τ := by
    have hj : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have := j.2; have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp this
      linarith
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hj hτ0.le
  have hmemC (j : Fin (k + 1)) : (x₀ : E) + t j • ((x₁ : E) - x₀) ∈ C :=
    hC.add_smul_sub_mem x₀.2 x₁.2 ⟨ht0 j, (ht1 j).trans hτ1⟩
  let y : Fin (k + 1) → C := fun j => ⟨_, hmemC j⟩
  have hyx (j : Fin (k + 1)) : dist (y j) x₀ = t j * D := by
    rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (ht0 j), ← dist_eq_norm, ← Subtype.dist_eq]
  have hyinj : Function.Injective y := by
    intro i j h
    have h' := congrArg (fun z : C => dist z x₀) h
    simp only [hyx] at h'
    have : t i = t j := mul_right_cancel₀ hD.ne' h'
    simp only [t] at this
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp at this
    have : (i : ℝ) = j := by nlinarith
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨μ', hd, hmem, hsupp⟩ := exists_spread μ.1 hx₀ (Nat.succ_pos k) y (δ := τ * D)
    fun j => by rw [hyx]; exact mul_le_mul_of_nonneg_right (ht1 j) hD.le
  have hyz (j : Fin (k + 1)) (z : C) (hz : z ∈ s) : dist (y j) z ≤ r := by
    rw [Subtype.dist_eq]
    exact dist_lineMap_le (ht0 j) ((ht1 j).trans hτ1) (μ.2.2 x₀ hx₀ z hz) (hx₁ z hz)
  have hface : μ'.weights.support ∈ vietorisRipsLe C r := by
    refine ⟨μ'.support_nonempty, fun a ha b hb => ?_⟩
    rcases hsupp a ha with ha | ⟨i, rfl⟩ <;> rcases hsupp b hb with hb | ⟨j, rfl⟩
    · exact μ.2.2 a ha b hb
    · rw [dist_comm]; exact hyz j a ha
    · exact hyz i b hb
    · rw [Subtype.dist_eq, dist_eq_norm,
        show (x₀ : E) + t i • ((x₁ : E) - x₀) - ((x₀ : E) + t j • ((x₁ : E) - x₀)) =
          (t i - t j) • ((x₁ : E) - x₀) by rw [sub_smul]; abel, norm_smul]
      have hD' : ‖(x₁ : E) - x₀‖ = D := by rw [← dist_eq_norm, ← Subtype.dist_eq]
      rw [hD']
      calc ‖t i - t j‖ * D ≤ 1 * D := by
            refine mul_le_mul_of_nonneg_right ?_ hD.le
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [ht0 i, ht0 j, ht1 i, ht1 j]
        _ ≤ r := by rw [one_mul]; exact hDr
  refine ⟨⟨μ', hface⟩, hd.trans_lt ?_, lt_card_support_of_injective hyinj hmem⟩
  linarith

end ConvexSets

end MetricReconstruction
