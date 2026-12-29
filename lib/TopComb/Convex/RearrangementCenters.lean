module

public import TopComb.Convex.LevySteinitz
public import TopComb.Convex.SubsetSumsHull
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sums of rearrangements as centers of symmetry

For a sequence `x` of vectors in a finite-dimensional real normed space, let `Σ` be the set
`finiteSubsums x` of all sums of finitely many terms, and let `K` be the closed convex hull of
`2 • Σ`. This file contains the description of convergent rearrangements by the set `Σ` that
E. Steinitz gave in 1913.

* The series has a convergent rearrangement if and only if the terms tend to zero and `Σ` is
  bounded in a direction exactly if it is bounded in the opposite direction. The sums of the
  convergent rearrangements are then the centers of symmetry of `K`. They form an affine subspace
  whose dimension is the codimension of the space of functionals that are bounded on `Σ`.
* All rearrangements converge if and only if `Σ` is bounded. They then have the same sum, and it is
  the only center of symmetry of `K`.
* Every nonempty affine subspace is the set of the sums of the convergent rearrangements of some
  sequence.

## Main definitions

* `rearrangementSums`: the set of the sums of the convergent rearrangements.
* `SymmetricallyUnbounded`: the condition on opposite directions.
* `extensionClass`: the codimension of the space of functionals that are bounded above on a set.
* `IsSymmetryCenter`: centers of symmetry of a set.

## References

* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175, §§ 6, 13, 14, 16.
-/

@[expose] public section

open Filter Finset Module Topology
open scoped Pointwise

namespace TopComb

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sums of the convergent rearrangements of the series with terms `x n`. -/
def rearrangementSums (x : ℕ → E) : Set E :=
  {s | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)}

/-- A set is bounded in a direction exactly if it is bounded in the opposite direction: every linear
functional that is bounded above on `Z` is bounded below on `Z`. For a Euclidean space the
functionals are the inner products with a vector. -/
def SymmetricallyUnbounded (Z : Set E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, BddAbove (f '' Z) → BddBelow (f '' Z)

/-- The codimension of the space of linear functionals that are bounded above on `Z`. It is `0` for
bounded sets and `finrank ℝ E` for sets that are unbounded in every direction. -/
noncomputable def extensionClass (Z : Set E) : ℕ :=
  finrank ℝ E - finrank ℝ (Submodule.span ℝ {f : E →L[ℝ] ℝ | BddAbove (f '' Z)})

/-- The point `c` is a center of symmetry of `K`: for every `v`, the points `c + v` and `c - v` both
belong to `K` or both do not. -/
def IsSymmetryCenter (c : E) (K : Set E) : Prop := ∀ v, c + v ∈ K ↔ c - v ∈ K

omit [NormedSpace ℝ E] in
theorem isSymmetryCenter_iff_forall_mem {c : E} {K : Set E} :
    IsSymmetryCenter c K ↔ ∀ y ∈ K, (c + c) - y ∈ K := by
  constructor
  · intro h y hy
    have := (h (y - c)).1 (by rwa [add_sub_cancel])
    rwa [show c + c - y = c - (y - c) by abel]
  · intro h v
    constructor
    · intro hv
      have := h _ hv
      rwa [show c + c - (c + v) = c - v by abel] at this
    · intro hv
      have := h _ hv
      rwa [show c + c - (c - v) = c + v by abel] at this

/-- A center of symmetry of a nonempty convex set belongs to the set. -/
theorem IsSymmetryCenter.mem {c : E} {K : Set E} (hc : IsSymmetryCenter c K) (hK : Convex ℝ K)
    (hne : K.Nonempty) : c ∈ K := by
  obtain ⟨y, hy⟩ := hne
  have h1 := hK hy (isSymmetryCenter_iff_forall_mem.1 hc y hy) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  convert h1 using 1
  module

/-- The centers of symmetry of `2 • K` are the doubles of those of `K`. -/
theorem isSymmetryCenter_two_smul_iff {c : E} {K : Set E} :
    IsSymmetryCenter ((2 : ℝ) • c) ((2 : ℝ) • K) ↔ IsSymmetryCenter c K := by
  have key : ∀ y, (2 : ℝ) • y ∈ (2 : ℝ) • K ↔ y ∈ K := fun y =>
    Set.smul_mem_smul_set_iff₀ two_ne_zero K y
  constructor
  · intro h v
    have := h ((2 : ℝ) • v)
    rwa [← smul_add, ← smul_sub, key, key] at this
  · intro h v
    have := h ((2 : ℝ)⁻¹ • v)
    rwa [← key, ← key (c - _), smul_add, smul_sub, smul_inv_smul₀ two_ne_zero] at this

/-- The closed convex hull is an intersection of closed half-spaces. -/
theorem mem_closure_convexHull_iff_forall_dual {Z : Set E} {y : E} :
    y ∈ closure (convexHull ℝ Z) ↔
      ∀ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ z ∈ Z, f z ≤ c) → f y ≤ c := by
  constructor
  · intro hy f c hf
    have h1 : closure (convexHull ℝ Z) ⊆ {z | f z ≤ c} :=
      closure_minimal (convexHull_min hf (convex_halfSpace_le f.isLinear c))
        (isClosed_le f.continuous continuous_const)
    exact h1 hy
  · intro h
    by_contra hnot
    obtain ⟨f, u, hu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ Z).closure
      isClosed_closure hnot
    exact lt_irrefl _ (huv.trans_le (h f u fun z hz =>
      (hu z (subset_closure (subset_convexHull ℝ Z hz))).le))

/-- The closed convex hull of the doubled finite subset sums, in terms of half-spaces. -/
theorem mem_closure_convexHull_two_smul_iff {ι : Type*} {x : ι → E} {y : E} :
    y ∈ closure (convexHull ℝ ((2 : ℝ) • finiteSubsums x)) ↔
      ∀ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ F : Finset ι, 2 * ∑ i ∈ F, f (x i) ≤ c) → f y ≤ c := by
  rw [mem_closure_convexHull_iff_forall_dual]
  refine forall₂_congr fun f c => imp_congr_left ?_
  simp [finiteSubsums, Set.mem_smul_set]

theorem bddAbove_image_finiteSubsums_iff {ι : Type*} {x : ι → E} {f : E →L[ℝ] ℝ} :
    BddAbove (f '' finiteSubsums x) ↔ ∃ c, ∀ F : Finset ι, ∑ i ∈ F, f (x i) ≤ c := by
  simp [finiteSubsums, BddAbove, upperBounds, Set.Nonempty]

theorem bddBelow_image_finiteSubsums_iff {ι : Type*} {x : ι → E} {f : E →L[ℝ] ℝ} :
    BddBelow (f '' finiteSubsums x) ↔ ∃ c, ∀ F : Finset ι, c ≤ ∑ i ∈ F, f (x i) := by
  simp [finiteSubsums, BddBelow, lowerBounds, Set.Nonempty]

/-- **Sums are centers of symmetry**: the sum of every convergent rearrangement is a center of
symmetry of the closed convex hull of the doubled finite subset sums. -/
theorem isSymmetryCenter_of_mem_rearrangementSums {x : ℕ → E} {s : E}
    (hs : s ∈ rearrangementSums x) :
    IsSymmetryCenter s (closure (convexHull ℝ ((2 : ℝ) • finiteSubsums x))) := by
  classical
  obtain ⟨σ, hσ⟩ := hs
  refine isSymmetryCenter_iff_forall_mem.2 fun y hy => ?_
  rw [mem_closure_convexHull_two_smul_iff] at hy ⊢
  intro f c hc
  have h1 : (-f) y ≤ c - 2 * f s := by
    refine hy (-f) _ fun F => ?_
    -- the sum over the complement of `F` is a limit of finite sums
    have h2 : Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 (f s)) := by
      simpa only [Function.comp_def, map_sum] using (f.continuous.tendsto s).comp hσ
    have h3 : f s ≤ c / 2 + ∑ i ∈ F, f (x i) := by
      refine le_of_tendsto h2 ?_
      obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ F, σ.symm i < M := ⟨F.sup σ.symm + 1, fun i hi =>
        Nat.lt_succ_of_le (Finset.le_sup (f := σ.symm) hi)⟩
      filter_upwards [eventually_ge_atTop M] with n hn
      have h4 : ∑ i ∈ range n, f (x (σ i)) = ∑ i ∈ (range n).map σ.toEmbedding, f (x i) := by
        rw [Finset.sum_map]
        rfl
      have h5 : F ⊆ (range n).map σ.toEmbedding := fun i hi => Finset.mem_map.2
        ⟨σ.symm i, Finset.mem_range.2 ((hM i hi).trans_le hn), by simp⟩
      rw [h4, ← Finset.sum_sdiff h5]
      linarith [hc ((range n).map σ.toEmbedding \ F)]
    simp only [neg_apply, Finset.sum_neg_distrib]
    linarith
  rw [neg_apply] at h1
  rw [map_sub, map_add]
  linarith

/-- Two centers of symmetry of a set that contains `0` differ by a vector on which every functional
vanishes that is bounded above on the set. -/
theorem apply_eq_of_isSymmetryCenter {K : Set E} (h0 : (0 : E) ∈ K) {c s : E}
    (hc : IsSymmetryCenter c K) (hs : IsSymmetryCenter s K) {f : E →L[ℝ] ℝ}
    (hf : BddAbove (f '' K)) : f c = f s := by
  rw [isSymmetryCenter_iff_forall_mem] at hc hs
  obtain ⟨B, hB⟩ := hf
  have hB' : ∀ y ∈ K, f y ≤ B := fun y hy => hB ⟨y, hy, rfl⟩
  have key : ∀ {c s : E}, (∀ y ∈ K, (c + c) - y ∈ K) → (∀ y ∈ K, (s + s) - y ∈ K) →
      f c ≤ f s := by
    intro c s hc hs
    have h1 : ∀ k : ℕ, k • ((c + c) - (s + s)) ∈ K := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have := hc _ (hs _ ih)
        rwa [show c + c - (s + s - k • (c + c - (s + s))) = (k + 1) • (c + c - (s + s)) by
          rw [succ_nsmul]; abel] at this
    by_contra! hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (B / (f c - f s))
    rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk
    have h2 := hB' _ (h1 k)
    rw [map_nsmul, map_sub, map_add, map_add, nsmul_eq_mul] at h2
    have h3 : (0 : ℝ) ≤ k * (f c - f s) := mul_nonneg (Nat.cast_nonneg k) (sub_pos.2 hlt).le
    linarith
  exact le_antisymm (key hc hs) (key hs hc)

/-- A set that is bounded and contains `0` has at most one center of symmetry. -/
theorem IsSymmetryCenter.eq_of_isBounded {K : Set E} (h0 : (0 : E) ∈ K)
    (hK : Bornology.IsBounded K) {c s : E} (hc : IsSymmetryCenter c K)
    (hs : IsSymmetryCenter s K) : c = s :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun f =>
    apply_eq_of_isSymmetryCenter h0 hc hs (f.lipschitzWith.isBounded_image hK).bddAbove

end Definitions

section Real

/-- A real series whose finite subset sums are bounded above and below converges absolutely. -/
theorem summable_of_finset_sum_bounded {a : ℕ → ℝ} {c b : ℝ} (hc : ∀ F : Finset ℕ, ∑ i ∈ F, a i ≤ c)
    (hb : ∀ F : Finset ℕ, b ≤ ∑ i ∈ F, a i) : Summable a := by
  classical
  have key : ∀ {a : ℕ → ℝ} {c : ℝ}, (∀ F : Finset ℕ, ∑ i ∈ F, a i ≤ c) →
      Summable fun n => (a n)⁺ := by
    intro a c hc
    refine summable_of_sum_le (c := c) (fun n => posPart_nonneg _) fun u => ?_
    have h2 : ∑ i ∈ u, (a i)⁺ = ∑ i ∈ u.filter fun i => 0 < a i, a i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact posPart_of_nonneg h.le
      · exact posPart_eq_zero.2 (not_lt.1 h)
    rw [h2]
    exact hc _
  have h1 := key hc
  have h2 : Summable fun n => (a n)⁻ := by
    refine (key (a := fun n => -a n) (c := -b) fun F => ?_).congr fun n => posPart_neg _
    rw [Finset.sum_neg_distrib]
    exact neg_le_neg (hb F)
  exact (h1.sub h2).congr fun n => posPart_sub_negPart (a n)

/-- The finite subset sums of an absolutely convergent real series are bounded. -/
theorem abs_finset_sum_le_tsum {a : ℕ → ℝ} (ha : Summable a) (F : Finset ℕ) :
    |∑ i ∈ F, a i| ≤ ∑' i, |a i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (ha.abs.sum_le_tsum F fun _ _ => abs_nonneg _)

/-- **Riemann's theorem for null sequences**: if the terms of a real series tend to zero and the
finite subset sums are unbounded above and below, every real number is the sum of a rearrangement.
-/
theorem exists_perm_tendsto_real_of_unbounded {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h1 : ∀ c, ∃ F : Finset ℕ, c < ∑ i ∈ F, a i) (h2 : ∀ c, ∃ F : Finset ℕ, ∑ i ∈ F, a i < c)
    (s : ℝ) : ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 s) := by
  classical
  refine exists_perm_tendsto_of_approx ha fun N ε hε => ?_
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 ha) (ε / 2) (by positivity)
  set A := max N M
  set v := s - ∑ i ∈ range A, a i with hv
  set B := ∑ i ∈ range A, |a i|
  -- removing the indices below `A` changes a sum by at most `B`
  have h3 : ∀ F : Finset ℕ, |∑ i ∈ F, a i - ∑ i ∈ F \ range A, a i| ≤ B := by
    intro F
    rw [← Finset.sum_inter_add_sum_sdiff F (range A), add_sub_cancel_right]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right fun _ _ _ => abs_nonneg _)
  obtain ⟨F₁, hF₁⟩ := h1 (v + B)
  obtain ⟨F₂, hF₂⟩ := h2 (v - B)
  set p := ∑ i ∈ F₁ \ range A, a i with hp
  set q := ∑ i ∈ F₂ \ range A, a i with hq
  have hpv : v < p := by linarith [(abs_le.1 (h3 F₁)).2]
  have hqv : q < v := by linarith [(abs_le.1 (h3 F₂)).1]
  set t := (v - q) / (p - q) with ht
  have hpq : 0 < p - q := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpq.le
  have ht1 : t ≤ 1 := (div_le_one hpq).2 (by linarith)
  have htv : t * p + (1 - t) * q = v := by
    have : t * (p - q) = v - q := div_mul_cancel₀ _ hpq.ne'
    linarith
  set G := (F₁ ∪ F₂) \ range A with hG
  obtain ⟨F', hF', h4⟩ := exists_subset_norm_sum_sub_le G a (r := ε / 2) (by positivity)
    (fun i hi => by
      have h5 : A ≤ i := by simpa using (Finset.mem_sdiff.1 hi).2
      simpa using (hM i ((le_max_right N M).trans h5)).le)
    (fun i => t * (if i ∈ F₁ then 1 else 0) + (1 - t) * (if i ∈ F₂ then 1 else 0)) (by
      intro i _
      constructor
      · have := sub_nonneg.2 ht1
        positivity
      · split_ifs <;> linarith)
  have h6 : ∑ i ∈ G, (t * (if i ∈ F₁ then 1 else 0) + (1 - t) * (if i ∈ F₂ then 1 else 0)) • a i
      = v := by
    have h7 : ∀ F ⊆ F₁ ∪ F₂, ∑ i ∈ G, (if i ∈ F then a i else 0) = ∑ i ∈ F \ range A, a i := by
      intro F hF
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hG, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hF h.1, h.2⟩, h.1⟩⟩
    rw [← htv, hp, hq, ← h7 F₁ Finset.subset_union_left, ← h7 F₂ Finset.subset_union_right,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul]
    split_ifs <;> ring
  have hdis : Disjoint (range A) F' := Finset.disjoint_left.2 fun i hi hi' =>
    (Finset.mem_sdiff.1 (hF' hi')).2 hi
  refine ⟨range A ∪ F', (Finset.range_subset_range.2 (le_max_left N M)).trans
    Finset.subset_union_left, ?_⟩
  rw [h6, finrank_self, Nat.cast_one, one_mul] at h4
  rw [Finset.sum_union hdis]
  calc ‖∑ i ∈ range A, a i + ∑ i ∈ F', a i - s‖ = ‖∑ i ∈ F', a i - v‖ := by
        congr 1
        rw [hv]
        ring
    _ < ε := by linarith

end Real

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional whose values on the terms are absolutely summable is bounded on the finite subset
sums. -/
theorem bddAbove_and_bddBelow_of_summable {x : ℕ → E} {f : E →L[ℝ] ℝ}
    (hf : Summable fun n => f (x n)) :
    BddAbove (f '' finiteSubsums x) ∧ BddBelow (f '' finiteSubsums x) :=
  ⟨bddAbove_image_finiteSubsums_iff.2 ⟨_, fun F => (abs_le.1 (abs_finset_sum_le_tsum hf F)).2⟩,
    bddBelow_image_finiteSubsums_iff.2 ⟨_, fun F => (abs_le.1 (abs_finset_sum_le_tsum hf F)).1⟩⟩

theorem summable_of_bddAbove_of_bddBelow {x : ℕ → E} {f : E →L[ℝ] ℝ}
    (h1 : BddAbove (f '' finiteSubsums x)) (h2 : BddBelow (f '' finiteSubsums x)) :
    Summable fun n => f (x n) := by
  obtain ⟨c, hc⟩ := bddAbove_image_finiteSubsums_iff.1 h1
  obtain ⟨b, hb⟩ := bddBelow_image_finiteSubsums_iff.1 h2
  exact summable_of_finset_sum_bounded hc hb

/-- If the finite subset sums are bounded in a direction exactly if they are bounded in the opposite
direction, the functionals that are bounded above on them are those with absolutely summable
values on the terms. -/
theorem SymmetricallyUnbounded.bddAbove_iff {x : ℕ → E}
    (h : SymmetricallyUnbounded (finiteSubsums x)) {f : E →L[ℝ] ℝ} :
    BddAbove (f '' finiteSubsums x) ↔ f ∈ absolutelySummableFunctionals x :=
  ⟨fun hf => summable_of_bddAbove_of_bddBelow hf (h f hf),
    fun hf => (bddAbove_and_bddBelow_of_summable hf).1⟩

variable [FiniteDimensional ℝ E]

/-- Bounded sets have class `0`. -/
theorem extensionClass_eq_zero {Z : Set E}
    (hZ : Bornology.IsBounded Z) : extensionClass Z = 0 := by
  have h1 : {f : E →L[ℝ] ℝ | BddAbove (f '' Z)} = Set.univ :=
    Set.eq_univ_of_forall fun f => (f.lipschitzWith.isBounded_image hZ).bddAbove
  have h2 : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
    (LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap
      (𝕜 := ℝ) (E := E) (F' := ℝ))).symm.trans Subspace.dual_finrank_eq
  rw [extensionClass, h1, Submodule.span_univ, finrank_top, h2, Nat.sub_self]

omit [FiniteDimensional ℝ E] in
/-- Sets that are unbounded in every direction have the largest possible class. -/
theorem extensionClass_eq_finrank {Z : Set E}
    (hZ : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ¬ BddAbove (f '' Z)) : extensionClass Z = finrank ℝ E := by
  have h1 : {f : E →L[ℝ] ℝ | BddAbove (f '' Z)} ⊆ {0} := fun f hf =>
    not_not.1 fun h0 => hZ f h0 hf
  rw [extensionClass, Submodule.span_eq_bot.2 fun f hf => h1 hf, finrank_bot, Nat.sub_zero]

/-- **Criterion for convergent rearrangements** (E. Steinitz, J. Reine Angew. Math. 143 (1913),
§ 14, Satz A, first part): a series in a finite-dimensional real normed space has a convergent
rearrangement if and only if its terms tend to zero and the set of its finite subset sums is
bounded in a direction exactly if it is bounded in the opposite direction. -/
theorem rearrangementSums_nonempty_iff {x : ℕ → E} : (rearrangementSums x).Nonempty ↔
    Tendsto x atTop (𝓝 0) ∧ SymmetricallyUnbounded (finiteSubsums x) := by
  constructor
  · rintro ⟨s, σ, hσ⟩
    refine ⟨tendsto_zero_of_rearrangement σ hσ, fun f hf => ?_⟩
    obtain ⟨c, hc⟩ := bddAbove_image_finiteSubsums_iff.1 hf
    have h1 : Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 (f s)) := by
      simpa only [Function.comp_def, map_sum] using (f.continuous.tendsto s).comp hσ
    exact (bddAbove_and_bddBelow_of_summable
      (summable_of_forall_finset_sum_le (N := 0) σ h1 fun F _ => hc F)).2
  · rintro ⟨hx, h⟩
    have h1 : ∃ (σ : Equiv.Perm ℕ) (s : E),
        Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s) := by
      refine exists_perm_tendsto_iff_forall_dual.2 fun f => ?_
      by_cases hf : BddAbove (f '' finiteSubsums x)
      · exact ⟨Equiv.refl ℕ, _, (h.bddAbove_iff.1 hf).hasSum.tendsto_sum_nat⟩
      · have hf' : ¬ BddBelow (f '' finiteSubsums x) := fun h2 => hf (by
          have h3 : BddAbove ((-f) '' finiteSubsums x) := by
            obtain ⟨b, hb⟩ := bddBelow_image_finiteSubsums_iff.1 h2
            exact bddAbove_image_finiteSubsums_iff.2 ⟨-b, fun F => by
              simpa using neg_le_neg (hb F)⟩
          obtain ⟨b, hb⟩ := bddBelow_image_finiteSubsums_iff.1 (h (-f) h3)
          exact bddAbove_image_finiteSubsums_iff.2 ⟨-b, fun F => by
            have := hb F
            simp only [neg_apply, Finset.sum_neg_distrib] at this
            linarith⟩)
        rw [bddAbove_image_finiteSubsums_iff] at hf
        rw [bddBelow_image_finiteSubsums_iff] at hf'
        push Not at hf hf'
        obtain ⟨σ, hσ⟩ := exists_perm_tendsto_real_of_unbounded (a := fun n => f (x n)) (by
          simpa [Function.comp_def] using (f.continuous.tendsto 0).comp hx) hf hf' 0
        exact ⟨σ, 0, hσ⟩
    obtain ⟨σ, s, hσ⟩ := h1
    exact ⟨s, σ, hσ⟩

/-- **The sums of the rearrangements are the centers of symmetry** (E. Steinitz, J. Reine Angew.
Math. 143 (1913), § 14, Satz A, second part): if a series in a finite-dimensional real normed space
has a convergent rearrangement, the sums of its convergent rearrangements are the centers of
symmetry of the closed convex hull of the doubled finite subset sums. -/
theorem rearrangementSums_eq_symmetryCenters {x : ℕ → E} (hx : (rearrangementSums x).Nonempty) :
    rearrangementSums x =
      {c | IsSymmetryCenter c (closure (convexHull ℝ ((2 : ℝ) • finiteSubsums x)))} := by
  refine Set.Subset.antisymm (fun s hs => isSymmetryCenter_of_mem_rearrangementSums hs)
    fun c hc => ?_
  obtain ⟨s, hs⟩ := hx
  have hs' := isSymmetryCenter_of_mem_rearrangementSums hs
  obtain ⟨σ, hσ⟩ := hs
  refine (exists_perm_tendsto_iff (exists_perm_tendsto_iff_forall_dual.1 ⟨σ, s, hσ⟩)).2
    fun f hf => ?_
  rw [← apply_eq_tsum_of_rearrangement σ hσ hf]
  have h0 : (0 : E) ∈ (2 : ℝ) • finiteSubsums x :=
    Set.mem_smul_set.2 ⟨0, zero_mem_finiteSubsums x, smul_zero _⟩
  refine apply_eq_of_isSymmetryCenter (subset_closure (subset_convexHull ℝ _ h0)) hc hs'
    ⟨2 * ∑' i, |f (x i)|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mem_closure_convexHull_two_smul_iff.1 hy f _ fun F =>
    mul_le_mul_of_nonneg_left (abs_le.1 (abs_finset_sum_le_tsum hf F)).2 zero_le_two

/-- The centers of symmetry of the closed convex hull of the finite subset sums are the halves of
the sums of the convergent rearrangements. -/
theorem isSymmetryCenter_iff_two_smul_mem_rearrangementSums {x : ℕ → E}
    (hx : (rearrangementSums x).Nonempty) {c : E} :
    IsSymmetryCenter c (closure (convexHull ℝ (finiteSubsums x))) ↔
      (2 : ℝ) • c ∈ rearrangementSums x := by
  rw [rearrangementSums_eq_symmetryCenters hx, Set.mem_ofPred_eq, convexHull_smul,
    closure_smul₀, isSymmetryCenter_two_smul_iff]

/-- The sum of the dimensions of the space of functionals with absolutely summable values and of the
direction of the affine subspace of the Lévy–Steinitz theorem is the dimension of the space. -/
theorem finrank_rearrangementDirection_add (x : ℕ → E) :
    finrank ℝ (rearrangementDirection x) + finrank ℝ (absolutelySummableFunctionals x) =
      finrank ℝ E := by
  let e : (E →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm
  let Φ : Submodule ℝ (Module.Dual ℝ E) := (absolutelySummableFunctionals x).map e.toLinearMap
  have h1 : rearrangementDirection x = Φ.dualCoannihilator := by
    ext v
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · rintro h _ ⟨f, hf, rfl⟩
      exact h f hf
    · intro h f hf
      exact h _ ⟨f, hf, rfl⟩
  have h2 : finrank ℝ Φ = finrank ℝ (absolutelySummableFunctionals x) :=
    LinearEquiv.finrank_map_eq e _
  rw [h1, ← h2, add_comm]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq Φ

/-- If the finite subset sums are bounded in a direction exactly if they are bounded in the opposite
direction, their class is the dimension of the direction of the affine subspace of the
Lévy–Steinitz theorem. -/
theorem extensionClass_finiteSubsums {x : ℕ → E} (h : SymmetricallyUnbounded (finiteSubsums x)) :
    extensionClass (finiteSubsums x) = finrank ℝ (rearrangementDirection x) := by
  have h1 : {f : E →L[ℝ] ℝ | BddAbove (f '' finiteSubsums x)} =
      absolutelySummableFunctionals x := Set.ext fun f => h.bddAbove_iff
  rw [extensionClass, h1, Submodule.span_eq, ← finrank_rearrangementDirection_add x,
    Nat.add_sub_cancel]

/-- **Steinitz' theorem on rearrangements** (E. Steinitz, J. Reine Angew. Math. 143 (1913), § 14,
Satz A): let `x` be a null sequence in a finite-dimensional real normed space whose set `Σ` of
finite subset sums is bounded in a direction exactly if it is bounded in the opposite direction. The
centers of symmetry of the closed convex hull of `2 • Σ` form a nonempty affine subspace whose
dimension is the class of `Σ`, and this subspace is the set of the sums of the convergent
rearrangements. -/
theorem exists_affineSubspace_eq_rearrangementSums {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    (h : SymmetricallyUnbounded (finiteSubsums x)) :
    ∃ A : AffineSubspace ℝ E, (A : Set E).Nonempty ∧
      finrank ℝ A.direction = extensionClass (finiteSubsums x) ∧
      (A : Set E) = {c | IsSymmetryCenter c
        (closure (convexHull ℝ ((2 : ℝ) • finiteSubsums x)))} ∧
      (A : Set E) = rearrangementSums x := by
  have hne := rearrangementSums_nonempty_iff.2 ⟨hx, h⟩
  obtain ⟨S, σ, hσ⟩ := hne
  have hsum : ∀ f : E →L[ℝ] ℝ, (Summable fun n => f (x (σ n))) ↔ Summable fun n => f (x n) :=
    fun f => σ.summable_iff (f := fun n => f (x n))
  have hdir : rearrangementDirection (fun n => x (σ n)) = rearrangementDirection x := by
    ext v
    simp only [mem_rearrangementDirection, hsum]
  have h1 : (AffineSubspace.mk' S (rearrangementDirection x) : Set E) = rearrangementSums x := by
    rw [← hdir, ← levy_steinitz (x := fun n => x (σ n)) hσ]
    ext s
    constructor
    · rintro ⟨τ, hτ⟩
      exact ⟨τ.trans σ, hτ⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨τ.trans σ.symm, by simpa using hτ⟩
  refine ⟨AffineSubspace.mk' S (rearrangementDirection x), ⟨S, AffineSubspace.self_mem_mk' _ _⟩,
    ?_, ?_, h1⟩
  · rw [AffineSubspace.direction_mk', extensionClass_finiteSubsums h]
  · rw [h1, rearrangementSums_eq_symmetryCenters ⟨S, σ, hσ⟩]

/-- **Null sequences that are unbounded in every direction** (E. Steinitz, J. Reine Angew. Math. 143
(1913), § 14, Behauptung B): if the terms tend to zero and no nonzero linear functional is bounded
above on the set of the finite subset sums, every vector is the sum of a rearrangement. -/
theorem rearrangementSums_eq_univ {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ¬ BddAbove (f '' finiteSubsums x)) :
    rearrangementSums x = Set.univ := by
  have h1 : SymmetricallyUnbounded (finiteSubsums x) := fun f hf => by
    by_cases h0 : f = 0
    · exact ⟨0, by rintro _ ⟨y, -, rfl⟩; simp [h0]⟩
    · exact absurd hf (h f h0)
  obtain ⟨s, σ, hσ⟩ := rearrangementSums_nonempty_iff.2 ⟨hx, h1⟩
  refine Set.eq_univ_of_forall fun c => ?_
  refine (exists_perm_tendsto_iff (exists_perm_tendsto_iff_forall_dual.1 ⟨σ, s, hσ⟩)).2
    fun f hf => ?_
  by_cases h0 : f = 0
  · simp [h0]
  · exact absurd (bddAbove_and_bddBelow_of_summable hf).1 (h f h0)

/-- A real series whose finite subset sums are unbounded above has a rearrangement whose partial
sums are unbounded above. -/
theorem exists_perm_partialSums_unbounded {a : ℕ → ℝ} (h : ∀ c, ∃ F : Finset ℕ, c < ∑ i ∈ F, a i) :
    ∃ σ : Equiv.Perm ℕ, ∀ k : ℕ, ∃ n, (k : ℝ) < ∑ i ∈ range n, a (σ i) := by
  classical
  have hstep : ∀ (k : ℕ) (L : {L : List ℕ // L.Nodup ∧ ∀ i < k, i ∈ L}),
      ∃ L' : {L : List ℕ // L.Nodup ∧ ∀ i < k + 1, i ∈ L}, L.1 <+: L'.1 ∧
        ∃ n ≤ L'.1.length, (k : ℝ) < ((L'.1.take n).map a).sum := by
    rintro k ⟨L, hL, hk⟩
    obtain ⟨F, hF⟩ := h (k - (L.map a).sum + ∑ i ∈ L.toFinset, |a i|)
    set G := F \ L.toFinset with hG
    have h1 : k < (L.map a).sum + ∑ i ∈ G, a i := by
      have h2 := Finset.sum_inter_add_sum_sdiff F L.toFinset a
      have h3 : ∑ i ∈ F ∩ L.toFinset, a i ≤ ∑ i ∈ L.toFinset, |a i| :=
        (Finset.sum_le_sum fun i _ => le_abs_self (a i)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => abs_nonneg _)
      rw [← hG] at h2
      linarith
    have hnd : (L ++ G.toList).Nodup := List.nodup_append.2 ⟨hL, G.nodup_toList, by
      rintro i hi j hj rfl
      exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 hj)).2 (List.mem_toFinset.2 hi)⟩
    have hsum : ((L ++ G.toList).map a).sum = (L.map a).sum + ∑ i ∈ G, a i := by
      rw [List.map_append, List.sum_append, Finset.sum_map_toList]
    by_cases hkL : k ∈ L ++ G.toList
    · refine ⟨⟨L ++ G.toList, hnd, fun i hi => ?_⟩, List.prefix_append _ _, _, le_rfl, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [List.mem_append_left _ (hk i hi), hkL]
      · rwa [List.take_length, hsum]
    · refine ⟨⟨(L ++ G.toList) ++ [k], ?_, fun i hi => ?_⟩,
        (List.prefix_append _ _).trans (List.prefix_append _ _), (L ++ G.toList).length, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton k, ?_⟩
        rintro i hi j hj rfl
        exact hkL (List.mem_singleton.1 hj ▸ hi)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [List.mem_append_left _ (List.mem_append_left _ (hk i hi)),
          List.mem_append_right _ (List.mem_singleton_self i)]
      · simp
      · rwa [List.take_left, hsum]
  choose next hnext1 hnext2 using hstep
  let L : ∀ k, {L : List ℕ // L.Nodup ∧ ∀ i < k, i ∈ L} := fun k =>
    Nat.rec ⟨[], List.nodup_nil, by simp⟩ next k
  obtain ⟨σ, hσ⟩ := exists_perm_of_prefix (fun k => (L k).1) (fun k => hnext1 k (L k))
    (fun k => (L k).2.1) fun k => (L k).2.2
  refine ⟨σ, fun k => ?_⟩
  obtain ⟨n, hn, h1⟩ := hnext2 k (L k)
  refine ⟨n, h1.trans_eq ?_⟩
  have h2 : (List.range n).map σ = (next k (L k)).1.take n := hσ (k + 1) n hn
  rw [← h2, List.map_map, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- A series in a finite-dimensional real normed space converges absolutely if the set of its finite
subset sums is bounded. -/
theorem summable_of_isBounded_finiteSubsums {x : ℕ → E}
    (h : Bornology.IsBounded (finiteSubsums x)) : Summable x := by
  let φ := (Module.finBasis ℝ E).equivFunL
  have h1 : Summable fun n => φ (x n) := Pi.summable.2 fun i => by
    let f : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp φ.toContinuousLinearMap
    have h2 := f.lipschitzWith.isBounded_image h
    exact summable_of_bddAbove_of_bddBelow (f := f) h2.bddAbove h2.bddBelow
  exact (h1.map φ.symm φ.symm.continuous).congr fun n => by simp

/-- **Convergence of all rearrangements** (E. Steinitz, J. Reine Angew. Math. 143 (1913), § 13,
theorem): all rearrangements of a series in a finite-dimensional real normed space converge if and
only if the set of the finite subset sums is bounded. -/
theorem forall_perm_exists_tendsto_iff_isBounded {x : ℕ → E} :
    (∀ σ : Equiv.Perm ℕ, ∃ s, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)) ↔
      Bornology.IsBounded (finiteSubsums x) := by
  constructor
  · intro h
    have h1 : ∀ f : E →L[ℝ] ℝ, Summable fun n => f (x n) := by
      intro f
      have hf : BddAbove (f '' finiteSubsums x) := by
        by_contra hnot
        rw [bddAbove_image_finiteSubsums_iff] at hnot
        push Not at hnot
        obtain ⟨σ, hσ⟩ := exists_perm_partialSums_unbounded hnot
        obtain ⟨s, hs⟩ := h σ
        have h2 : Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 (f s)) := by
          simpa only [Function.comp_def, map_sum] using (f.continuous.tendsto s).comp hs
        obtain ⟨B, hB⟩ := h2.bddAbove_range
        obtain ⟨k, hk⟩ := exists_nat_gt B
        obtain ⟨n, hn⟩ := hσ k
        exact (hk.trans hn).not_ge (hB ⟨n, rfl⟩)
      obtain ⟨s, hs⟩ := h (Equiv.refl ℕ)
      exact summable_of_bddAbove_of_bddBelow hf
        ((rearrangementSums_nonempty_iff.1 ⟨s, _, hs⟩).2 f hf)
    let φ := (Module.finBasis ℝ E).equivFunL
    have h2 : Summable fun n => φ (x n) := Pi.summable.2 fun i =>
      h1 ((ContinuousLinearMap.proj i).comp φ.toContinuousLinearMap)
    have h3 : Summable x := (h2.map φ.symm φ.symm.continuous).congr fun n => by simp
    refine isBounded_iff_forall_norm_le.2 ⟨∑' i, ‖x i‖, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact (norm_sum_le _ _).trans (h3.norm.sum_le_tsum F fun _ _ => norm_nonneg _)
  · intro h σ
    exact ⟨_, (σ.summable_iff.2 (summable_of_isBounded_finiteSubsums h)).hasSum.tendsto_sum_nat⟩

/-- **The sum as a center of symmetry** (E. Steinitz, J. Reine Angew. Math. 143 (1913), § 13,
theorem): if the set of the finite subset sums is bounded, all rearrangements have the same sum
`s`, and `s` is the only center of symmetry of the closed convex hull of the doubled finite subset
sums. -/
theorem exists_unique_symmetryCenter_of_isBounded {x : ℕ → E}
    (h : Bornology.IsBounded (finiteSubsums x)) :
    ∃ s, (∀ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)) ∧
      rearrangementSums x = {s} ∧
      ∀ c, IsSymmetryCenter c (closure (convexHull ℝ ((2 : ℝ) • finiteSubsums x))) ↔ c = s := by
  have h1 := summable_of_isBounded_finiteSubsums h
  have h2 : ∀ σ : Equiv.Perm ℕ,
      Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 (∑' i, x i)) := fun σ => by
    have := (σ.summable_iff.2 h1).hasSum.tendsto_sum_nat
    simpa only [Function.comp_def, σ.tsum_eq x] using this
  have h3 : rearrangementSums x = {∑' i, x i} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨Equiv.refl ℕ, h2 _⟩, ?_⟩
    rintro s ⟨σ, hσ⟩
    exact tendsto_nhds_unique hσ (h2 σ)
  refine ⟨_, h2, h3, fun c => ?_⟩
  have h4 := Set.ext_iff.1 (rearrangementSums_eq_symmetryCenters (x := x) (h3 ▸ ⟨_, rfl⟩)) c
  rw [h3] at h4
  exact h4.symm

/-- **The sum of an absolutely convergent real series** (E. Steinitz, J. Reine Angew. Math. 143
(1913), § 13): if the finite subset sums of a real series are bounded, the sum of the series, in
every order, is the supremum plus the infimum of the finite subset sums. -/
theorem tendsto_sSup_add_sInf_of_isBounded {a : ℕ → ℝ}
    (h : Bornology.IsBounded (finiteSubsums a)) (σ : Equiv.Perm ℕ) :
    Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop
      (𝓝 (sSup (finiteSubsums a) + sInf (finiteSubsums a))) := by
  obtain ⟨s, hs, -, hc⟩ := exists_unique_symmetryCenter_of_isBounded h
  have hne : (finiteSubsums a).Nonempty := ⟨0, zero_mem_finiteSubsums a⟩
  have h1 := isSymmetryCenter_iff_forall_mem.1 ((hc s).2 rfl)
  have h2 : ∀ F : Finset ℕ, s + s - 2 * ∑ i ∈ F, a i ∈
      closure (convexHull ℝ ((2 : ℝ) • finiteSubsums a)) := fun F =>
    h1 _ (subset_closure (subset_convexHull ℝ _ ⟨_, ⟨F, rfl⟩, rfl⟩))
  have h3 : ∀ F : Finset ℕ, s - ∑ i ∈ F, a i ≤ sSup (finiteSubsums a) := fun F => by
    have := mem_closure_convexHull_two_smul_iff.1 (h2 F) (ContinuousLinearMap.id ℝ ℝ)
      (2 * sSup (finiteSubsums a)) fun G =>
        mul_le_mul_of_nonneg_left (le_csSup h.bddAbove ⟨G, rfl⟩) zero_le_two
    rw [ContinuousLinearMap.id_apply] at this
    linarith
  have h4 : ∀ F : Finset ℕ, sInf (finiteSubsums a) ≤ s - ∑ i ∈ F, a i := fun F => by
    have := mem_closure_convexHull_two_smul_iff.1 (h2 F) (-ContinuousLinearMap.id ℝ ℝ)
      (-(2 * sInf (finiteSubsums a))) fun G => by
        have := csInf_le h.bddBelow ⟨G, rfl⟩
        simp only [neg_apply, ContinuousLinearMap.id_apply, Finset.sum_neg_distrib]
        linarith
    rw [neg_apply, ContinuousLinearMap.id_apply] at this
    linarith
  have h5 : sSup (finiteSubsums a) ≤ s - sInf (finiteSubsums a) := csSup_le hne (by
    rintro _ ⟨F, rfl⟩
    linarith [h4 F])
  have h6 : s - sSup (finiteSubsums a) ≤ sInf (finiteSubsums a) := le_csInf hne (by
    rintro _ ⟨F, rfl⟩
    linarith [h3 F])
  rw [show sSup (finiteSubsums a) + sInf (finiteSubsums a) = s by linarith]
  exact hs σ

/-- **Every affine subspace is a set of sums** (E. Steinitz, J. Reine Angew. Math. 143 (1913), § 16,
end): for every nonempty affine subspace `A` of a finite-dimensional real normed space there is a
sequence such that `A` is the set of the sums of its convergent rearrangements. -/
theorem exists_rearrangementSums_eq_affineSubspace (A : AffineSubspace ℝ E)
    (hA : (A : Set E).Nonempty) : ∃ x : ℕ → E, rearrangementSums x = A := by
  classical
  obtain ⟨S, hS⟩ := hA
  set W := A.direction with hW
  let r := finrank ℝ W
  let b := Module.finBasis ℝ W
  let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / ((k : ℝ) + 1))
  -- the alternating harmonic series in each direction of a basis
  let y : ℕ → E := fun n => if h : n % r < r then a (n / r) • (b ⟨n % r, h⟩ : E) else 0
  let x : ℕ → E := fun n => Nat.casesOn n S y
  have hy : ∀ n, y n ∈ W := fun n => by
    simp only [y]
    split_ifs with h
    · exact W.smul_mem _ (b _).2
    · exact W.zero_mem
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => ?_
    simp only [a, Function.comp_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (abs_of_nonneg (by positivity)).symm
  -- the functionals that are bounded above
  have hbdd : ∀ f : E →L[ℝ] ℝ, BddAbove (f '' finiteSubsums x) → ∀ w ∈ W, f w = 0 := by
    intro f hf
    obtain ⟨c, hc⟩ := bddAbove_image_finiteSubsums_iff.1 hf
    have key : ∀ i : Fin r, f (b i) = 0 := by
      intro i
      by_contra hne
      have hr : 0 < r := i.pos
      let e : ℕ ↪ ℕ := ⟨fun k => k * r + i + 1, fun k l hkl => by
        have : k * r = l * r := by
          simp only at hkl
          omega
        exact Nat.eq_of_mul_eq_mul_right hr this⟩
      have he : ∀ k, x (e k) = a k • (b i : E) := by
        intro k
        have h1 : (k * r + i) % r = i := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
        have h2 : (k * r + i) / r = k := by
          rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]
        change y (k * r + i) = _
        simp only [y]
        rw [dite_eq_left (by rw [h1]; exact i.2), h2]
        congr 3
        exact Fin.ext h1
      have h3 : ∀ F : Finset ℕ, ∑ k ∈ F, a k * f (b i) ≤ c := by
        intro F
        have := hc (F.map e)
        rw [Finset.sum_map] at this
        simpa [he] using this
      have h4 : Tendsto (fun n => ∑ k ∈ range n, a k) atTop
          (𝓝 (Classical.choose (Antitone.tendsto_alternating_series_of_tendsto_zero
            (f := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k l hkl => one_div_le_one_div_of_le
              (by positivity) (by simpa using hkl)) tendsto_one_div_add_atTop_nhds_zero_nat))) :=
        Classical.choose_spec (Antitone.tendsto_alternating_series_of_tendsto_zero
            (f := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k l hkl => one_div_le_one_div_of_le
              (by positivity) (by simpa using hkl)) tendsto_one_div_add_atTop_nhds_zero_nat)
      have h5 : Summable fun k => a k * f (b i) :=
        summable_of_forall_finset_sum_le (N := 0) (Equiv.refl ℕ)
          (by simpa only [Equiv.refl_apply, Finset.sum_mul] using h4.mul_const (f (b i)))
          fun F _ => h3 F
      have h6 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := by
        refine ((summable_mul_right_iff hne).1 h5).abs.congr fun k => ?_
        simp only [a, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (by positivity)
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h6))
    intro w hw
    have h7 : (f.toLinearMap.comp W.subtype) = 0 := b.ext fun i => key i
    exact LinearMap.congr_fun h7 ⟨w, hw⟩
  have hsum : ∀ f : E →L[ℝ] ℝ, (∀ w ∈ W, f w = 0) → HasSum (fun n => f (x n)) (f S) := by
    intro f hf
    refine hasSum_single 0 fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact hf _ (hy m)
  have hx : Tendsto x atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    change Tendsto y atTop (𝓝 0)
    rcases Nat.eq_zero_or_pos r with hr | hr
    · refine tendsto_const_nhds.congr fun n => ?_
      simp [y, hr]
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n => |a (n / r)| * ∑ i, ‖(b i : E)‖)
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · simp only [y]
        rw [dite_eq_left (Nat.mod_lt n hr), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖(b i : E)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (abs_nonneg _)
      · have h1 : Tendsto (fun n => a (n / r)) atTop (𝓝 0) :=
          ha0.comp (Nat.tendsto_div_const_atTop hr.ne')
        simpa using h1.abs.mul_const (∑ i, ‖(b i : E)‖)
  have hsymm : SymmetricallyUnbounded (finiteSubsums x) := fun f hf =>
    (bddAbove_and_bddBelow_of_summable (hsum f (hbdd f hf)).summable).2
  refine ⟨x, ?_⟩
  obtain ⟨s, σ, hσ⟩ := rearrangementSums_nonempty_iff.2 ⟨hx, hsymm⟩
  have hiff := fun c => exists_perm_tendsto_iff (s := c)
    (exists_perm_tendsto_iff_forall_dual.1 ⟨σ, s, hσ⟩)
  ext c
  refine (hiff c).trans ?_
  have h8 : c ∈ (A : Set E) ↔ c - S ∈ W := by
    rw [SetLike.mem_coe, hW, ← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem hS]
  rw [h8]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨g, hg1, hg2⟩ := W.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let f : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
    have hf : ∀ w ∈ W, f w = 0 := fun w hw => by
      have : g w ∈ W.map g := ⟨w, hw, rfl⟩
      rw [hg2] at this
      exact (Submodule.mem_bot ℝ).1 this
    have h9 := h f (hsum f hf).summable
    rw [(hsum f hf).tsum_eq] at h9
    refine hg1 ?_
    change f (c - S) = 0
    rw [map_sub, h9, sub_self]
  · intro h f hf
    have h9 := hbdd f (bddAbove_and_bddBelow_of_summable hf).1
    rw [(hsum f h9).tsum_eq, ← sub_eq_zero, ← map_sub]
    exact h9 _ h

end Finite

end TopComb
