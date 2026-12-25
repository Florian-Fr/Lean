module

public import TopComb.Convex.SteinitzConfinement
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rearrangements of conditionally convergent series

Let `∑ x n` be a convergent series with sum `S` in a finite-dimensional real normed space `E`. The
theorem of Lévy and Steinitz describes the sums of its convergent rearrangements: they form the
affine subspace through `S` whose direction consists of the vectors on which all functionals `f`
with `∑ |f (x n)| < ∞` vanish.

## Main results

* `absolutelySummableFunctionals`, `rearrangementDirection`: these functionals and the direction.
* `exists_perm_tendsto_iff_forall_dual`: a series has a convergent rearrangement if and only if all
  linear functionals give series with convergent rearrangements.
* `exists_perm_tendsto_iff`: the sums of the rearrangements in this case.
* `levy_steinitz`: the set of the sums of convergent rearrangements.
* `exists_affineSubspace_rearrangement`: for every sequence this set is empty or an affine subspace.
* `exists_perm_tendsto_of_forall_not_summable`: if no nonzero functional gives an absolutely
  convergent series, every vector is the sum of a rearrangement.
* `exists_perm_tendsto_real`: Riemann's theorem for real series.

The proof approximates a possible sum by a convex combination of finite partial sums
(separation of convex sets), rounds the weights, and orders the blocks by Steinitz' lemma.

## References

* P. Lévy, *Sur les séries semi-convergentes*, Nouv. Ann. Math. (4) 5 (1905), 506–511.
* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175.
-/

@[expose] public section

open Filter Finset Module Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear functionals `f` for which the series `∑ f (x n)` converges absolutely. -/
def absolutelySummableFunctionals (x : ℕ → E) : Submodule ℝ (E →L[ℝ] ℝ) where
  carrier := {f | Summable fun n => f (x n)}
  add_mem' hf hg := by simpa using hf.add hg
  zero_mem' := by simp
  smul_mem' c f hf := by simpa using hf.mul_left c

@[simp]
theorem mem_absolutelySummableFunctionals {x : ℕ → E} {f : E →L[ℝ] ℝ} :
    f ∈ absolutelySummableFunctionals x ↔ Summable fun n => f (x n) := Iff.rfl

/-- The vectors on which all functionals `f` with `∑ |f (x n)| < ∞` vanish. -/
def rearrangementDirection (x : ℕ → E) : Submodule ℝ E where
  carrier := {v | ∀ f ∈ absolutelySummableFunctionals x, f v = 0}
  add_mem' hv hw f hf := by rw [map_add, hv f hf, hw f hf, add_zero]
  zero_mem' f _ := map_zero f
  smul_mem' c v hv f hf := by rw [map_smul, hv f hf, smul_zero]

@[simp]
theorem mem_rearrangementDirection {x : ℕ → E} {v : E} :
    v ∈ rearrangementDirection x ↔ ∀ f : E →L[ℝ] ℝ, (Summable fun n => f (x n)) → f v = 0 := Iff.rfl

/-- If the sums of `a` over the finite sets of late indices are bounded above and a rearrangement of
the series `∑ a n` converges, the series converges absolutely. -/
theorem summable_of_forall_finset_sum_le {a : ℕ → ℝ} {L c : ℝ} {N : ℕ} (σ : Equiv.Perm ℕ)
    (ha : Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 L))
    (hc : ∀ F : Finset ℕ, (∀ i ∈ F, N ≤ i) → ∑ i ∈ F, a i ≤ c) : Summable a := by
  have h1 : Summable fun n => (a (n + N))⁺ := by
    refine summable_of_sum_le (c := c) (fun n => posPart_nonneg _) fun u => ?_
    have h2 : ∑ i ∈ u, (a (i + N))⁺ = ∑ i ∈ (u.filter fun i => 0 < a (i + N)).map
        (addRightEmbedding N), a i := by
      rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact posPart_of_nonneg h.le
      · exact posPart_eq_zero.2 (not_lt.1 h)
    rw [h2]
    refine hc _ fun i hi => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact Nat.le_add_left _ _
  have h2 : Summable fun n => (a n)⁺ := (summable_nat_add_iff N).1 h1
  have h3 : Summable fun n => (a (σ n))⁺ := (σ.summable_iff (f := fun n => (a n)⁺)).2 h2
  have h4 : Summable fun n => (a (σ n))⁻ := by
    have h5 : Tendsto (fun n => ∑ i ∈ range n, (a (σ i))⁻) atTop (𝓝 (∑' n, (a (σ n))⁺ - L)) := by
      refine (h3.hasSum.tendsto_sum_nat.sub ha).congr fun n => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linarith [posPart_sub_negPart (a (σ i))]
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun n => negPart_nonneg _) _).2 h5).summable
  exact (h2.sub ((σ.summable_iff (f := fun n => (a n)⁻)).1 h4)).congr fun n =>
    posPart_sub_negPart (a n)

/-- The terms of a series with a convergent rearrangement tend to zero. -/
theorem tendsto_zero_of_rearrangement {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] {a : ℕ → F} {L : F} (σ : Equiv.Perm ℕ)
    (ha : Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 L)) : Tendsto a atTop (𝓝 0) := by
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 ha).sub ha
  rw [sub_self] at h1
  have h2 : Tendsto (fun n => a (σ n)) atTop (𝓝 0) :=
    h1.congr fun n => by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have h3 : Tendsto σ.symm atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact σ.symm.injective.tendsto_cofinite
  exact (h2.comp h3).congr fun n => by simp

/-- The value at the sum of a convergent rearrangement of a functional `f` with `∑ |f (x n)| < ∞`.
-/
theorem apply_eq_tsum_of_rearrangement {x : ℕ → E} {s : E} (σ : Equiv.Perm ℕ)
    (hs : Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)) {f : E →L[ℝ] ℝ}
    (hf : Summable fun n => f (x n)) : f s = ∑' n, f (x n) := by
  have h3 := (σ.summable_iff (f := fun n => f (x n))).2 hf
  rw [← σ.tsum_eq (fun n => f (x n))]
  refine tendsto_nhds_unique ?_ h3.hasSum.tendsto_sum_nat
  simpa only [Function.comp_def, map_sum] using (f.continuous.tendsto s).comp hs

variable [FiniteDimensional ℝ E]

/-- If every linear functional gives a series with a convergent rearrangement, the terms of the
series tend to zero. -/
theorem tendsto_zero_of_forall_dual {x : ℕ → E} (hx : ∀ f : E →L[ℝ] ℝ, ∃ (σ : Equiv.Perm ℕ) (L : ℝ),
    Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 L)) : Tendsto x atTop (𝓝 0) := by
  let φ := (Module.finBasis ℝ E).equivFunL
  have h1 : Tendsto (fun n => φ (x n)) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    obtain ⟨σ, L, h⟩ := hx ((ContinuousLinearMap.proj i).comp φ.toContinuousLinearMap)
    exact tendsto_zero_of_rearrangement σ h
  have h2 := (φ.symm.continuous.tendsto 0).comp h1
  rw [map_zero] at h2
  exact h2.congr fun n => by simp

/-- **Approximation by partial sums**: suppose that every linear functional gives a series with a
convergent rearrangement, and that `f s = ∑ f (x n)` if this series converges absolutely. Then `s`
is approximated by the sums of the terms over finite sets that contain any given number of indices.
-/
theorem exists_finset_norm_sum_sub_lt {x : ℕ → E}
    (hx : ∀ f : E →L[ℝ] ℝ, ∃ (σ : Equiv.Perm ℕ) (L : ℝ),
      Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 L)) {s : E}
    (hs : ∀ f ∈ absolutelySummableFunctionals x, f s = ∑' n, f (x n)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, range N ⊆ F ∧ ‖∑ i ∈ F, x i - s‖ < ε := by
  classical
  have hx0 := tendsto_zero_of_forall_dual hx
  set r : ℝ := ε / 2 / (finrank ℝ E + 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hx0) r hr0
  set A := max N M
  set v := s - ∑ i ∈ range A, x i with hv
  let Z : Set E := {z | ∃ F : Finset ℕ, (∀ i ∈ F, A ≤ i) ∧ z = ∑ i ∈ F, x i}
  -- combinations with weights in the unit interval
  have hconv : convexHull ℝ Z ⊆ {z | ∃ (F : Finset ℕ) (t : ℕ → ℝ), (∀ i ∈ F, A ≤ i) ∧
      (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ z = ∑ i ∈ F, t i • x i} := by
    refine convexHull_min ?_ ?_
    · rintro z ⟨F, hF, rfl⟩
      exact ⟨F, 1, hF, fun i => ⟨zero_le_one, le_rfl⟩, by simp⟩
    · rintro z ⟨F, t, hF, ht, rfl⟩ w ⟨G, u, hG, hu, rfl⟩ a b ha hb hab
      refine ⟨F ∪ G, fun i => a * (if i ∈ F then t i else 0) + b * (if i ∈ G then u i else 0),
        fun i hi => (Finset.mem_union.1 hi).elim (hF i) (hG i), fun i => ?_, ?_⟩
      · have h1 : 0 ≤ (if i ∈ F then t i else 0) ∧ (if i ∈ F then t i else 0) ≤ 1 := by
          split_ifs
          exacts [ht i, ⟨le_rfl, zero_le_one⟩]
        have h2 : 0 ≤ (if i ∈ G then u i else 0) ∧ (if i ∈ G then u i else 0) ≤ 1 := by
          split_ifs
          exacts [hu i, ⟨le_rfl, zero_le_one⟩]
        refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
        calc _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1.2 ha)
              (mul_le_mul_of_nonneg_left h2.2 hb)
          _ = 1 := by rw [mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
          zero_smul]
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]
  -- separation
  have hmem : v ∈ closure (convexHull ℝ Z) := by
    by_contra hnot
    obtain ⟨f, u, hu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ Z).closure
      isClosed_closure hnot
    have hZ : ∀ F : Finset ℕ, (∀ i ∈ F, A ≤ i) → ∑ i ∈ F, f (x i) ≤ u := fun F hF => by
      rw [← map_sum]
      exact (hu _ (subset_closure (subset_convexHull ℝ Z ⟨F, hF, rfl⟩))).le
    obtain ⟨σ, L, hσ⟩ := hx f
    have hfs : Summable fun n => f (x n) := summable_of_forall_finset_sum_le σ hσ hZ
    refine lt_irrefl u (huv.trans_le ?_)
    rw [hv, map_sub, hs f hfs, map_sum, ← hfs.sum_add_tsum_nat_add A, add_sub_cancel_left]
    refine ((summable_nat_add_iff A).2 hfs).tsum_le_of_sum_le fun F => ?_
    have h1 := hZ (F.map (addRightEmbedding A)) fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Nat.le_add_left _ _
    rwa [Finset.sum_map] at h1
  obtain ⟨z, hz, hzv⟩ := Metric.mem_closure_iff.1 hmem (ε / 2) (by positivity)
  obtain ⟨F, t, hF, ht, rfl⟩ := hconv hz
  obtain ⟨F', hF', h3⟩ := exists_subset_norm_sum_sub_le F x hr0.le (fun i hi => by
    simpa using (hM i ((le_max_right N M).trans (hF i hi))).le) t fun i _ => ht i
  have hdis : Disjoint (range A) F' := Finset.disjoint_left.2 fun i hi hi' =>
    absurd (Finset.mem_range.1 hi) (not_lt.2 (hF i (hF' hi')))
  refine ⟨range A ∪ F', (Finset.range_subset_range.2 (le_max_left N M)).trans
    Finset.subset_union_left, ?_⟩
  have h4 : (finrank ℝ E : ℝ) * r ≤ ε / 2 := by
    rw [hr, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [dist_eq_norm, norm_sub_rev] at hzv
  calc ‖∑ i ∈ range A ∪ F', x i - s‖ = ‖∑ i ∈ F', x i - v‖ := by
        rw [Finset.sum_union hdis, hv]
        congr 1
        abel
    _ ≤ ‖∑ i ∈ F', x i - ∑ i ∈ F, t i • x i‖ + ‖∑ i ∈ F, t i • x i - v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

/-- One step of the rearrangement: a finite list of indices is continued to a longer one. -/
theorem exists_list_extension {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0)) {s : E}
    (hs : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ F : Finset ℕ, range N ⊆ F ∧ ‖∑ i ∈ F, x i - s‖ < ε)
    (L : List ℕ) (hL : L.Nodup) {r : ℝ} (hLr : ∀ i, i ∉ L → ‖x i‖ ≤ r)
    (hLs : ‖(L.map x).sum - s‖ ≤ r) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ L' : List ℕ, L <+: L' ∧ L'.Nodup ∧ (∀ i < N, i ∈ L') ∧ (∀ i, i ∉ L' → ‖x i‖ ≤ ε) ∧
      ‖(L'.map x).sum - s‖ ≤ ε ∧
      ∀ j, L.length ≤ j → ‖((L'.take j).map x).sum - s‖ ≤ (2 * finrank ℝ E + 3) * r := by
  classical
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.1 hx) ε hε
  obtain ⟨M₃, hM₃⟩ : ∃ M, ∀ i ∈ L, i < M := ⟨L.toFinset.sup id + 1, fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.2 hi))⟩
  set A := max N (max M₁ M₃) with hA
  have hAN : N ≤ A := le_max_left _ _
  have hA1 : M₁ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : M₃ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨F, hF, hFs⟩ := hs A ε hε
  -- the new block
  let G : Finset ℕ := F \ L.toFinset
  have hLsub : L.toFinset ⊆ F := fun i hi =>
    hF (Finset.mem_range.2 ((hM₃ i (List.mem_toFinset.1 hi)).trans_le hA3))
  have hsum : (L.map x).sum + ∑ i ∈ G, x i = ∑ i ∈ F, x i := by
    rw [← List.sum_toFinset x hL, add_comm, Finset.sum_sdiff hLsub]
  have hnear : ‖(L.map x).sum + ∑ i ∈ G, x i - s‖ ≤ ε := by
    rw [hsum]
    exact hFs.le
  have hr0 : 0 ≤ r := hε.le.trans hεr
  obtain ⟨l, hl, hlG, hlj⟩ := exists_list_norm_sum_take_le_add G x hr0 fun i hi =>
    hLr i fun h => (Finset.mem_sdiff.1 hi).2 (List.mem_toFinset.2 h)
  have hlsum : (l.map x).sum = ∑ i ∈ G, x i := by
    rw [← List.sum_toFinset x hl]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    rw [List.mem_toFinset, hlG]
  have hmem : ∀ i, i ∈ L ++ l ↔ i ∈ F := fun i => by
    rw [List.mem_append, hlG, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro (h | h)
      exacts [hLsub (List.mem_toFinset.2 h), h.1]
    · intro h
      by_cases h' : i ∈ L
      exacts [Or.inl h', Or.inr ⟨h, h'⟩]
  refine ⟨L ++ l, List.prefix_append _ _, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun j hj => ?_⟩
  · rw [List.nodup_append]
    exact ⟨hL, hl, fun a ha b hb hab => (Finset.mem_sdiff.1 ((hlG b).1 hb)).2
      (List.mem_toFinset.2 (hab ▸ ha))⟩
  · exact (hmem i).2 (hF (Finset.mem_range.2 (hi.trans_le hAN)))
  · have h1 : A ≤ i := by
      by_contra h
      exact hi ((hmem i).2 (hF (Finset.mem_range.2 (not_le.1 h))))
    simpa using (hM₁ i (hA1.trans h1)).le
  · rw [List.map_append, List.sum_append, hlsum]
    exact hnear
  · rw [List.take_append, List.take_of_length_le hj, List.map_append, List.sum_append]
    have h1 := hlj (j - L.length)
    have h2 : ‖∑ i ∈ G, x i‖ ≤ ε + r := by
      calc ‖∑ i ∈ G, x i‖ = ‖((L.map x).sum + ∑ i ∈ G, x i - s) - ((L.map x).sum - s)‖ := by
            congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hnear hLs)
    calc ‖(L.map x).sum + ((l.take (j - L.length)).map x).sum - s‖
        = ‖((L.map x).sum - s) + ((l.take (j - L.length)).map x).sum‖ := by congr 1; abel
      _ ≤ r + (2 * finrank ℝ E * r + (ε + r)) :=
          (norm_add_le _ _).trans (add_le_add hLs (h1.trans (by linarith)))
      _ ≤ _ := by linarith

/-- An increasing sequence of lists without repetition that exhausts `ℕ` defines a permutation. -/
theorem exists_perm_of_prefix (L : ℕ → List ℕ) (hL : ∀ k, L k <+: L (k + 1))
    (hnd : ∀ k, (L k).Nodup) (hmem : ∀ k, ∀ i < k, i ∈ L k) :
    ∃ σ : Equiv.Perm ℕ, ∀ k n, n ≤ (L k).length → (List.range n).map σ = (L k).take n := by
  have hmono : ∀ {j k}, j ≤ k → L j <+: L k := fun {j k} hjk => by
    induction k, hjk using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ k _ ih => exact ih.trans (hL k)
  have hlen : ∀ k, k ≤ (L k).length := fun k => by
    classical
    calc k = (range k).card := (Finset.card_range k).symm
      _ ≤ (L k).toFinset.card := Finset.card_le_card fun i hi =>
          List.mem_toFinset.2 (hmem k i (Finset.mem_range.1 hi))
      _ ≤ _ := List.toFinset_card_le _
  let f : ℕ → ℕ := fun n => (L (n + 1))[n]'(hlen (n + 1))
  have hf : ∀ k n (h : n < (L k).length), f n = (L k)[n] := fun k n h => by
    rcases le_total (n + 1) k with h1 | h1
    · exact (hmono h1).getElem (hlen (n + 1))
    · exact ((hmono h1).getElem h).symm
  have hinj : Function.Injective f := fun m n hmn => by
    have h1 : m < (L (m + n + 1)).length := lt_of_lt_of_le (by omega) (hlen _)
    have h2 : n < (L (m + n + 1)).length := lt_of_lt_of_le (by omega) (hlen _)
    rw [hf _ m h1, hf _ n h2] at hmn
    exact (hnd _).getElem_inj_iff.1 hmn
  have hsurj : Function.Surjective f := fun m => by
    obtain ⟨n, hn, h1⟩ := List.getElem_of_mem (hmem (m + 1) m m.lt_succ_self)
    exact ⟨n, (hf _ n hn).trans h1⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun k n hn => ?_⟩
  refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_take]
  exact hf k i _

/-- If the terms tend to zero and `s` is approximated by sums over finite sets that contain any
given number of indices, `s` is the sum of a rearrangement. -/
theorem exists_perm_tendsto_of_approx {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0)) {s : E}
    (hs : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ F : Finset ℕ, range N ⊆ F ∧ ‖∑ i ∈ F, x i - s‖ < ε) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s) := by
  -- a bound for the first list
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, ‖x i‖ ≤ B := by
    obtain ⟨B, hB⟩ := hx.norm.bddAbove_range
    exact ⟨B, fun i => hB ⟨i, rfl⟩⟩
  let R : ℝ := max 1 (max B ‖s‖)
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let e : ℕ → ℝ := fun k => R / (k + 1)
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hee : ∀ k, e (k + 1) ≤ e k := fun k =>
    div_le_div_of_nonneg_left hR.le (by positivity) (by push_cast; linarith)
  let P : ℕ → List ℕ → Prop := fun k L => L.Nodup ∧ (∀ i < k, i ∈ L) ∧
    (∀ i, i ∉ L → ‖x i‖ ≤ e k) ∧ ‖(L.map x).sum - s‖ ≤ e k
  have hstep : ∀ k (L : {L // P k L}), ∃ L' : {L // P (k + 1) L}, L.1 <+: L'.1 ∧
      ∀ j, L.1.length ≤ j → ‖((L'.1.take j).map x).sum - s‖ ≤ (2 * finrank ℝ E + 3) * e k := by
    rintro k ⟨L, h1, -, h3, h4⟩
    obtain ⟨L', h5, h6, h7, h8, h9, h10⟩ :=
      exists_list_extension hx hs L h1 h3 h4 (k + 1) (he (k + 1)) (hee k)
    exact ⟨⟨L', h6, h7, h8, h9⟩, h5, h10⟩
  choose next hnext1 hnext2 using hstep
  have h0 : P 0 [] := by
    have h1 : e 0 = R := by simp [e]
    refine ⟨List.nodup_nil, by simp, fun i _ => ?_, ?_⟩
    · rw [h1]
      exact (hB i).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [h1, List.map_nil, List.sum_nil, zero_sub, norm_neg]
      exact (le_max_right _ _).trans (le_max_right _ _)
  let L : ∀ k, {L // P k L} := fun k => Nat.rec ⟨[], h0⟩ next k
  have hLs : ∀ k, L (k + 1) = next k (L k) := fun _ => rfl
  have hpre : ∀ k, (L k).1 <+: (L (k + 1)).1 := fun k => hnext1 k (L k)
  obtain ⟨σ, hσ⟩ := exists_perm_of_prefix (fun k => (L k).1) hpre (fun k => (L k).2.1)
    fun k => (L k).2.2.1
  have hlen : ∀ k, k ≤ (L k).1.length := fun k => by
    have h1 := List.toFinset_card_le (L k).1
    refine le_trans ?_ h1
    calc k = (range k).card := (Finset.card_range k).symm
      _ ≤ _ := Finset.card_le_card fun i hi =>
          List.mem_toFinset.2 ((L k).2.2.1 i (Finset.mem_range.1 hi))
  have hpart : ∀ k n, n ≤ (L k).1.length →
      ∑ i ∈ range n, x (σ i) = (((L k).1.take n).map x).sum := fun k n hn => by
    rw [← hσ k n hn, List.map_map, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  have hmono : Antitone e := antitone_nat_of_succ_le hee
  have hbound : ∀ k n, (L k).1.length ≤ n →
      ‖∑ i ∈ range n, x (σ i) - s‖ ≤ (2 * finrank ℝ E + 3) * e k := by
    have key : ∀ m k n, (L k).1.length ≤ n → n ≤ (L (k + m)).1.length →
        ‖∑ i ∈ range n, x (σ i) - s‖ ≤ (2 * finrank ℝ E + 3) * e k := by
      intro m
      induction m with
      | zero =>
        intro k n h1 h2
        rw [hpart (k + 1) n (h2.trans (hpre k).length_le), hLs]
        exact hnext2 k (L k) n h1
      | succ m ih =>
        intro k n h1 h2
        rcases le_or_gt n (L (k + 1)).1.length with h3 | h3
        · rw [hpart (k + 1) n h3, hLs]
          exact hnext2 k (L k) n h1
        · refine (ih (k + 1) n h3.le (by rwa [add_right_comm, add_assoc])).trans ?_
          exact mul_le_mul_of_nonneg_left (hee k) (by positivity)
    intro k n h1
    exact key n k n h1 ((Nat.le_add_left n k).trans (hlen _))
  refine ⟨σ, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  have he0 : Tendsto (fun k => (2 * finrank ℝ E + 3) * e k) atTop (𝓝 0) := by
    have h1 : Tendsto e atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat R |>.comp
      (tendsto_add_atTop_nat 1) |>.congr fun k => by simp [e]
    simpa using h1.const_mul (2 * finrank ℝ E + 3 : ℝ)
  obtain ⟨k, hk⟩ := (he0.eventually (gt_mem_nhds hε)).exists
  exact ⟨(L k).1.length, fun n hn => by
    rw [dist_eq_norm]
    exact (hbound k n hn).trans_lt hk⟩

/-- **Sums of rearrangements**: suppose that every linear functional gives a series with a
convergent rearrangement. Then `s` is the sum of a rearrangement of `∑ x n` if and only if `f s = ∑
f (x n)` for all linear functionals `f` for which this series converges absolutely. -/
theorem exists_perm_tendsto_iff {x : ℕ → E} (hx : ∀ f : E →L[ℝ] ℝ, ∃ (σ : Equiv.Perm ℕ) (L : ℝ),
    Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 L)) {s : E} :
    (∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)) ↔
      ∀ f ∈ absolutelySummableFunctionals x, f s = ∑' n, f (x n) :=
  ⟨fun ⟨σ, hσ⟩ _ hf => apply_eq_tsum_of_rearrangement σ hσ hf, fun hs =>
    exists_perm_tendsto_of_approx (tendsto_zero_of_forall_dual hx) fun N _ hε =>
      exists_finset_norm_sum_sub_lt hx hs N hε⟩

/-- **Existence of convergent rearrangements** (Lévy–Steinitz): a series in a finite-dimensional
real normed space has a convergent rearrangement if and only if for every linear functional `f` the
series `∑ f (x n)` has a convergent rearrangement. -/
theorem exists_perm_tendsto_iff_forall_dual {x : ℕ → E} :
    (∃ (σ : Equiv.Perm ℕ) (s : E), Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)) ↔
      ∀ f : E →L[ℝ] ℝ, ∃ (σ : Equiv.Perm ℕ) (L : ℝ),
        Tendsto (fun n => ∑ i ∈ range n, f (x (σ i))) atTop (𝓝 L) := by
  constructor
  · rintro ⟨σ, s, h⟩ f
    exact ⟨σ, f s, by
      simpa only [Function.comp_def, map_sum] using (f.continuous.tendsto s).comp h⟩
  · intro hx
    -- the sums of the absolutely convergent series define a linear functional on the dual space
    let T : absolutelySummableFunctionals x →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∑' n, f.1 (x n)
        map_add' := fun f g => by
          simpa using Summable.tsum_add f.2 g.2
        map_smul' := fun c f => by
          simpa using tsum_mul_left (a := c) (f := fun n => f.1 (x n)) }
    obtain ⟨T', hT'⟩ := T.exists_extend
    let U : Module.Dual ℝ (Module.Dual ℝ E) :=
      T'.comp (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap
    obtain ⟨s, hs⟩ := (Module.evalEquiv ℝ E).surjective U
    obtain ⟨σ, hσ⟩ := (exists_perm_tendsto_iff hx (s := s)).2 fun f hf => by
      have h1 : U f.toLinearMap = f s := by
        rw [← hs]
        rfl
      have h2 : U f.toLinearMap = T' f := by
        simp only [U, LinearMap.comp_apply]
        congr 1
      rw [← h1, h2]
      exact LinearMap.congr_fun hT' ⟨f, hf⟩
    exact ⟨σ, s, hσ⟩

/-- **The Lévy–Steinitz theorem** (E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*,
J. Reine Angew. Math. 143 (1913)): let `∑ x n` converge to `S` in a finite-dimensional real normed
space. The sums of the convergent rearrangements are the vectors `S + v`, where `v` is a vector on
which all linear functionals `f` with `∑ |f (x n)| < ∞` vanish. -/
theorem levy_steinitz {x : ℕ → E} {S : E}
    (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) :
    {s | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)} =
      AffineSubspace.mk' S (rearrangementDirection x) := by
  have hx := exists_perm_tendsto_iff_forall_dual.1 ⟨Equiv.refl ℕ, S, hS⟩
  ext s
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_ofPred_eq,
    exists_perm_tendsto_iff hx, mem_rearrangementDirection]
  refine forall₂_congr fun f hf => ?_
  rw [map_sub, sub_eq_zero, apply_eq_tsum_of_rearrangement (Equiv.refl ℕ) hS hf]

/-- For every sequence of vectors in a finite-dimensional real normed space the set of the sums of
its convergent rearrangements is empty or an affine subspace. -/
theorem exists_affineSubspace_rearrangement (x : ℕ → E) :
    ∃ A : AffineSubspace ℝ E, (A : Set E) =
      {s | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)} := by
  rcases Set.eq_empty_or_nonempty
    {s | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s)} with h | h
  · exact ⟨⊥, by rw [h, AffineSubspace.bot_coe]⟩
  · obtain ⟨S, σ, hσ⟩ := h
    refine ⟨AffineSubspace.mk' S (rearrangementDirection fun n => x (σ n)), ?_⟩
    rw [← levy_steinitz (x := fun n => x (σ n)) hσ]
    ext s
    constructor
    · rintro ⟨τ, hτ⟩
      exact ⟨τ.trans σ, hτ⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨τ.trans σ.symm, by simpa using hτ⟩

/-- If the series `∑ f (x n)` is not absolutely convergent for any nonzero linear functional `f`,
every vector is the sum of a rearrangement of the convergent series `∑ x n`. -/
theorem exists_perm_tendsto_of_forall_not_summable {x : ℕ → E} {S : E}
    (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S))
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ¬ Summable fun n => f (x n)) (s : E) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s) :=
  (exists_perm_tendsto_iff (exists_perm_tendsto_iff_forall_dual.1 ⟨Equiv.refl ℕ, S, hS⟩)).2
    fun f hf => by
      by_cases h0 : f = 0
      · simp [h0]
      · exact absurd hf (h f h0)

/-- **Riemann's rearrangement theorem**: every real number is the sum of a rearrangement of a
conditionally convergent real series. -/
theorem exists_perm_tendsto_real {x : ℕ → ℝ} {S : ℝ}
    (hS : Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) (h : ¬ Summable x) (s : ℝ) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 s) :=
  exists_perm_tendsto_of_forall_not_summable hS (fun f hf hs => h (by
    have h1 : f 1 ≠ 0 := fun h1 => hf (ContinuousLinearMap.ext_ring h1)
    refine (hs.mul_left (f 1)⁻¹).congr fun n => ?_
    rw [← mul_one (x n), ← smul_eq_mul (x n), map_smul, smul_eq_mul, smul_eq_mul]
    field_simp)) s

end TopComb
