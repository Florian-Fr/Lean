module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Limits of convex combinations of small sets

Let `f : X → E` be a continuous map from a compact metric space to a finite-dimensional real
normed space. If for every `r > r₀` some set of pairwise distances at most `r` has the origin in
the convex hull of its image, then so does some finite set of pairwise distances at most `r₀`
(`TopComb.exists_finset_zero_mem_convexHull_of_forall_lt`). By Carathéodory's theorem the sets
can be taken of at most `dim E + 1` points (`TopComb.exists_weights_of_zero_mem_convexHull`);
the tuples of points and their weights then range over a compact space
(`TopComb.exists_weights_of_forall_pos`).

This is the compactness step of the proofs of Theorems 1–3 of arXiv:1907.06276 (H. Adams,
J. Bush, F. Frick).
-/

noncomputable section

open Set Finset

namespace TopComb

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex weights on `Fin N`: nonnegative with sum one. -/
def IsConvexWeights {N : ℕ} (w : Fin N → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

theorem isClosed_setOf_isConvexWeights (N : ℕ) : IsClosed {w : Fin N → ℝ | IsConvexWeights w} := by
  simp only [IsConvexWeights, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem IsConvexWeights.le_one {N : ℕ} {w : Fin N → ℝ} (hw : IsConvexWeights w) (i : Fin N) :
    w i ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

/-- **Compactness for convex combinations.** If for every `ε > 0` some `N` points of pairwise
distance at most `r₀ + ε` carry convex weights with `∑ wᵢ f(xᵢ) = 0`, then so do some `N` points
of pairwise distance at most `r₀`. -/
theorem exists_weights_of_forall_pos [CompactSpace X] {f : X → E} (hf : Continuous f) {N : ℕ}
    {r₀ : ℝ}
    (h : ∀ ε > 0, ∃ (x : Fin N → X) (w : Fin N → ℝ), IsConvexWeights w ∧
      ∑ i, w i • f (x i) = 0 ∧ ∀ i j, dist (x i) (x j) ≤ r₀ + ε) :
    ∃ (x : Fin N → X) (w : Fin N → ℝ), IsConvexWeights w ∧
      ∑ i, w i • f (x i) = 0 ∧ ∀ i j, dist (x i) (x j) ≤ r₀ := by
  let t : ℕ → Set ((Fin N → X) × (Fin N → ℝ)) := fun n =>
    {p | IsConvexWeights p.2 ∧ ∑ i, p.2 i • f (p.1 i) = 0 ∧
      ∀ i j, dist (p.1 i) (p.1 j) ≤ r₀ + 1 / ((n : ℝ) + 1)}
  have hcl : ∀ n, IsClosed (t n) := by
    intro n
    have h₁ : IsClosed {p : (Fin N → X) × (Fin N → ℝ) | IsConvexWeights p.2} :=
      (isClosed_setOf_isConvexWeights N).preimage continuous_snd
    have h₂ : IsClosed {p : (Fin N → X) × (Fin N → ℝ) | ∑ i, p.2 i • f (p.1 i) = 0} :=
      isClosed_eq (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_snd).smul
          (hf.comp ((continuous_apply i).comp continuous_fst))) continuous_const
    have h₃ : IsClosed {p : (Fin N → X) × (Fin N → ℝ) |
        ∀ i j, dist (p.1 i) (p.1 j) ≤ r₀ + 1 / ((n : ℝ) + 1)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (((continuous_apply i).comp continuous_fst).dist
          ((continuous_apply j).comp continuous_fst)) continuous_const
    exact h₁.inter (h₂.inter h₃)
  have hsub : t 0 ⊆ Set.univ ×ˢ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
    fun p hp => ⟨trivial, fun i _ => ⟨hp.1.1 i, hp.1.le_one i⟩⟩
  have hcpt : IsCompact (t 0) :=
    (isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset
      (hcl 0) hsub
  have hdec : ∀ n, t (n + 1) ⊆ t n := by
    intro n p hp
    refine ⟨hp.1, hp.2.1, fun i j => (hp.2.2 i j).trans ?_⟩
    have : 1 / ((((n + 1 : ℕ) : ℝ)) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have hne : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨x, w, hw, hs, hd⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, w), hw, hs, hd⟩
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne hcpt hcl
  rw [Set.mem_iInter] at hp
  refine ⟨p.1, p.2, (hp 0).1, (hp 0).2.1, fun i j => ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ((hp n).2.2 i j).trans_lt (by linarith)

omit [MetricSpace X] in
/-- **Carathéodory's theorem with points of the source.** If the origin lies in the convex hull of
`f '' A`, then it is a convex combination of the values of `f` at `dim E + 1` points of `A`
(repetitions allowed). -/
theorem exists_weights_of_zero_mem_convexHull [FiniteDimensional ℝ E] {f : X → E} {A : Set X}
    (h : (0 : E) ∈ convexHull ℝ (f '' A)) :
    ∃ (x : Fin (Module.finrank ℝ E + 1) → X) (w : Fin (Module.finrank ℝ E + 1) → ℝ),
      IsConvexWeights w ∧ ∑ i, w i • f (x i) = 0 ∧ ∀ i, x i ∈ A := by
  classical
  obtain ⟨ι, _, z, w, hz, hai, hw, hsum, hzero⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose a ha hfa using fun i => hz (mem_range_self i)
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (Module.finrank ℝ E + 1)) := by
    rw [Fintype.card_fin]
    exact hai.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hsum
  obtain ⟨i₀⟩ := hι
  let W : Fin (Module.finrank ℝ E + 1) → ℝ := Function.extend e w 0
  let x : Fin (Module.finrank ℝ E + 1) → X := Function.extend e a fun _ => a i₀
  have hWe : ∀ i, W (e i) = w i := fun i => e.injective.extend_apply _ _ i
  have hxe : ∀ i, x (e i) = a i := fun i => e.injective.extend_apply _ _ i
  have hW0 : ∀ j, j ∉ Finset.univ.map e → W j = 0 := by
    intro j hj
    have : ¬ ∃ i, e i = j := fun ⟨i, hi⟩ => hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [W, Function.extend_apply' _ _ _ this]
  have hsumW (g : Fin (Module.finrank ℝ E + 1) → E)
      (hg : ∀ j, W j = 0 → g j = 0) : ∑ j, g j = ∑ i, g (e i) := by
    rw [← Finset.sum_map Finset.univ e g]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j (hW0 j hj)).symm
  have hsumR : ∑ j, W j = ∑ i, W (e i) := by
    rw [← Finset.sum_map Finset.univ e W]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hW0 j hj).symm
  refine ⟨x, W, ⟨fun j => ?_, ?_⟩, ?_, fun j => ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hWe]
      exact (hw i).le
    · simp [W, Function.extend_apply' _ _ _ hj]
  · rw [hsumR]
    simpa [hWe] using hsum
  · rw [hsumW (fun j => W j • f (x j)) (fun j hj => by simp [hj])]
    simpa [hWe, hxe, hfa] using hzero
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hxe]
      exact ha i
    · simpa [x, Function.extend_apply' _ _ _ hj] using ha i₀

/-- **Compactness for convex combinations of small sets.** Let `f : X → E` be continuous on a
compact metric space, with `E` finite-dimensional. If for every `r > r₀` some set of pairwise
distances at most `r` has the origin in the convex hull of its image under `f`, then some finite
set of pairwise distances at most `r₀` has the same property. -/
theorem exists_finset_zero_mem_convexHull_of_forall_lt [CompactSpace X] [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) {r₀ : ℝ}
    (h : ∀ r, r₀ < r → ∃ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ r) ∧
      (0 : E) ∈ convexHull ℝ (f '' A)) :
    ∃ A : Finset X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ r₀) ∧ (0 : E) ∈ convexHull ℝ (f '' A) := by
  classical
  obtain ⟨x, w, hw, hzero, hd⟩ := exists_weights_of_forall_pos hf (r₀ := r₀)
    (N := Module.finrank ℝ E + 1) fun ε hε => by
      obtain ⟨A, hA, h0⟩ := h (r₀ + ε) (by linarith)
      obtain ⟨x, w, hw, hzero, hx⟩ := exists_weights_of_zero_mem_convexHull h0
      exact ⟨x, w, hw, hzero, fun i j => hA _ (hx i) _ (hx j)⟩
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd i j
  · rw [← hzero]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => ?_
    exact subset_convexHull ℝ _ ⟨x i, by simp, rfl⟩

/-- The diameter form of `exists_finset_zero_mem_convexHull_of_forall_lt`. -/
theorem exists_finset_diam_le_of_forall_lt [CompactSpace X] [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (h : ∀ r, r₀ < r → ∃ A : Set X, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ r) ∧
      (0 : E) ∈ convexHull ℝ (f '' A)) :
    ∃ A : Finset X, Metric.diam (A : Set X) ≤ r₀ ∧ (0 : E) ∈ convexHull ℝ (f '' A) := by
  obtain ⟨A, hA, h0⟩ := exists_finset_zero_mem_convexHull_of_forall_lt hf h
  exact ⟨A, Metric.diam_le_of_forall_dist_le hr₀ fun a ha b hb => hA a ha b hb, h0⟩

end TopComb
