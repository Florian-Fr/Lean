module

public import TopComb.Combinatorics.Colorful
public import TopComb.Por.Main
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The affine AP-conjecture ([paper, Thm. 9.2 = Thm. 1.8])

* `theorem_9_2`: for `⌊d/2⌋ ≤ dᵢ ≤ d` with `∑ dᵢ = (r-1)d`, every long enough sequence of points
  has pairwise disjoint subsets of sizes `dᵢ + 1` whose convex hulls share a point (via
  `exists_colorful` and the limiting argument `isClosed_occurs`).
* `theorem_9_2_admissible`: every admissible tuple is affinely prescribable (lower the tuple to sum
  `(r-1)d` first, keeping `⌊d/2⌋ ≤ dᵢ`).
* `theorem_1_8`: the affine AP-conjecture holds, given Pór's theorem (`PorStatement`; proved:
  `exists_dense_occurs_of_colorful`, `TopComb/Por/Main.lean` of the library).
* `theorem_9_2'`, `theorem_9_2_admissible'`, `theorem_1_8'`: the same without hypotheses.

The limiting argument (`isClosed_occurs`, `mem_convexHull_image_iff`, `porInput_one`) is in the
library (`TopComb/Por/Occurs.lean`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d : ℕ}

/-- **Theorem 9.2**: let `r ≥ 2` and `⌊d/2⌋ ≤ dᵢ ≤ d` with `∑ dᵢ = (r-1)d`. Given Pór's theorem,
every sequence of `M` points of `ℝ^d` (for some `M`) has pairwise disjoint index sets `Xᵢ` with
`|Xᵢ| = dᵢ + 1` and `conv(p(X₁)) ∩ ⋯ ∩ conv(p(X_r)) ≠ ∅`.

Superseded by `Final.theorem_9_2` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2 (hr : 2 ≤ r) (por : PorStatement r d) {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ M : ℕ, ∀ p : Fin M → Fin d → ℝ, ∃ X : Fin r → Finset (Fin M),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = dd i + 1) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin M)))).Nonempty := by
  obtain ⟨c, hc, hcard⟩ := exists_colorful hr hdd hsum
  obtain ⟨M, hM⟩ := por c hc
  have huniv : {x : Fin M → Fin d → ℝ | Occurs c x} = Set.univ := by
    rw [← (isClosed_occurs c M d).closure_eq, hM.closure_eq]
  refine ⟨M, fun p => ?_⟩
  have hp : p ∈ {x : Fin M → Fin d → ℝ | Occurs c x} := huniv ▸ Set.mem_univ p
  obtain ⟨e, y, hy⟩ := hp
  refine ⟨fun i => Finset.map e.toEmbedding {k | c k = i}, fun i j hij => ?_, fun i => ?_,
    ⟨y, Set.mem_iInter.2 fun i => ?_⟩⟩
  · rw [Finset.disjoint_map]
    exact Finset.disjoint_filter.2 fun k _ h1 h2 => hij (h1.symm.trans h2)
  · rw [Finset.card_map, hcard i]
  · convert hy i using 2
    ext v
    simp

/-- `r ⌊d/2⌋ ≤ (r - 1) d` for `r ≥ 2`. -/
theorem mul_half_le (hr : 2 ≤ r) (d : ℕ) : r * (d / 2) ≤ (r - 1) * d := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have h1 : d / 2 ≤ d := Nat.div_le_self _ _
  have h2 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
  have h3 : s * (d / 2) ≤ s * d := Nat.mul_le_mul_left _ h1
  have e1 : (s + 2) * (d / 2) = s * (d / 2) + 2 * (d / 2) := by ring
  have e2 : (s + 2 - 1) * d = s * d + d := by
    rw [show s + 2 - 1 = s + 1 by omega]
    ring
  omega

/-- **Theorem 9.2** for admissible tuples: every admissible tuple is affinely Tverberg
prescribable, given Pór's theorem.

Superseded by `Final.theorem_9_2_admissible` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2_admissible (hr : 2 ≤ r) (por : PorStatement r d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) : AffPrescribable r d dd := by
  obtain ⟨-, hdd, hsum⟩ := hadm
  obtain ⟨dd', hL, hU, hsum'⟩ := exists_le_le_sum_eq (L := fun _ => d / 2) (U := dd)
    (fun i => (hdd i).1) (T := (r - 1) * d)
    (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using mul_half_le hr d) hsum
  have hdd' : ∀ i, d / 2 ≤ dd' i ∧ dd' i ≤ d := fun i => ⟨hL i, (hU i).trans (hdd i).2⟩
  obtain ⟨M, hM⟩ := theorem_9_2 hr por hdd' hsum'
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    obtain ⟨X, -, hX, -⟩ := hM 0
    have h0 : 0 < #(X ⟨0, by omega⟩) := by
      rw [hX]
      omega
    obtain ⟨v, -⟩ := Finset.card_pos.1 h0
    exact ⟨M - 1, by have := v.2; omega⟩
  refine ⟨N, fun p => ?_⟩
  obtain ⟨X, hdisj, hX, y, hy⟩ := hM p
  rw [Set.mem_iInter] at hy
  refine ⟨X, ⟨fun i => ⟨?_, ?_⟩, hdisj⟩, y, fun i => ?_⟩
  · rw [← Finset.card_pos, hX]
    omega
  · rw [hX i]
    have : dd' i ≤ dd i := hU i
    omega
  · obtain ⟨w, hw0, hwA, hw1, hwy⟩ := (mem_convexHull_image_iff p _ y).1 (hy i)
    refine ⟨w, ⟨⟨hw0, hw1⟩, fun v hv => ?_⟩, hwy⟩
    by_contra h
    exact mem_supp.1 hv (hwA v h)

/-- **Theorem 1.8**: the affine AP-conjecture holds, given Pór's theorem.

Superseded by `Final.theorem_1_8` (`Results/Final.lean`), the final form. -/
theorem theorem_1_8 (por : ∀ r d, PorStatement r d) : AffAPConjecture := by
  intro r d dd hr _ hadm
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    refine ⟨0, fun p => ⟨fun _ => {0}, ⟨fun i => ⟨Finset.singleton_nonempty _, by simp⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩, p 0, fun i => ⟨fun _ => 1, ⟨⟨fun _ =>
        zero_le_one, by simp⟩, fun v _ => by simp [Fin.ext_iff (a := v)]⟩, by simp [affMap]⟩⟩⟩
  · exact theorem_9_2_admissible h (por r d) hadm

/-- **Theorem 9.2**, unconditionally.

Superseded by `Final.theorem_9_2` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2' {r d : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ M : ℕ, ∀ p : Fin M → Fin d → ℝ, ∃ X : Fin r → Finset (Fin M),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = dd i + 1) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin M)))).Nonempty :=
  theorem_9_2 hr (exists_dense_occurs_of_colorful r d) hdd hsum

/-- **Theorem 9.2** for admissible tuples, unconditionally.

Superseded by `Final.theorem_9_2_admissible` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2_admissible' {r d : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) : AffPrescribable r d dd :=
  theorem_9_2_admissible hr (exists_dense_occurs_of_colorful r d) hadm

/-- **Theorem 1.8**: the affine AP-conjecture holds.

Superseded by `Final.theorem_1_8` (`Results/Final.lean`), the final form. -/
theorem theorem_1_8' : AffAPConjecture :=
  theorem_1_8 exists_dense_occurs_of_colorful

end AdmissiblePrescribable

end
