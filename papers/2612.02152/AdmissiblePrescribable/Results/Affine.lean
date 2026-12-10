module

public import AdmissiblePrescribable.Combinatorics.Colorful
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The affine AP-conjecture ([paper, Thm. 9.2 = Thm. 1.8])

* `isClosed_occurs`: the set of sequences in which a partition occurs is closed. With the density
  from Pór's theorem (`PorInput`), a colorful partition occurs in **every** sequence of length `M`
  (the paper's "standard limiting argument"), including sequences with repeated points.
* `theorem_9_2`: for `⌊d/2⌋ ≤ dᵢ ≤ d` with `∑ dᵢ = (r-1)d`, every long enough sequence of points
  has pairwise disjoint subsets of sizes `dᵢ + 1` whose convex hulls share a point (via
  `exists_colorful`).
* `theorem_9_2_admissible`: every admissible tuple is affinely prescribable (lower the tuple to sum
  `(r-1)d` first, keeping `⌊d/2⌋ ≤ dᵢ`).
* `theorem_1_8`: the affine AP-conjecture holds, given Pór's theorem (`PorInput`; proved:
  `porInput`, `Por/Main.lean`).
* `porInput_one`: sanity check, Pór's input holds trivially for `r = 1`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d : ℕ}

/-- Weights for a point of the convex hull of an indexed finite family: `y ∈ conv (z '' A)` iff
`y` is a convex combination of the `z k` with weights supported on `A`. (The family `z` need not
be injective.) -/
theorem mem_convexHull_image_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (z : ι → E) (A : Set ι) (y : E) :
    y ∈ convexHull ℝ (z '' A) ↔ ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ A → w k = 0) ∧
      ∑ k, w k = 1 ∧ ∑ k, w k • z k = y := by
  classical
  constructor
  · intro hy
    suffices H : convexHull ℝ (z '' A) ⊆ {y' | ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧
        (∀ k, k ∉ A → w k = 0) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • z k = y'} from H hy
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨Pi.single k 1, fun i => ?_, fun i hi => ?_, by simp, by simp [Pi.single_apply]⟩
      · by_cases h : i = k
        · subst h
          simp
        · simp [h]
      · have : i ≠ k := by
          rintro rfl
          exact hi hk
        simp [this]
    · rintro _ ⟨w₁, h0₁, hA₁, h1₁, rfl⟩ _ ⟨w₂, h0₂, hA₂, h1₂, rfl⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (h0₁ k)) (mul_nonneg hb (h0₂ k))
      · simp [hA₁ k hk, hA₂ k hk]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, hab]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨w, h0, hA, h1, rfl⟩
    have e1 : ∑ k ∈ univ.filter (· ∈ A), w k = ∑ k, w k :=
      Finset.sum_filter_of_ne fun k _ hk => by
        by_contra h
        exact hk (hA k h)
    have e2 : ∑ k ∈ univ.filter (· ∈ A), w k • z k = ∑ k, w k • z k :=
      Finset.sum_filter_of_ne fun k _ hk => by
        by_contra h
        exact hk (by rw [hA k h, zero_smul])
    rw [← e2]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) (by rw [e1, h1])
      fun k hk => subset_convexHull ℝ _ ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩

/-- The weight systems for `r` classes of `c`: for each class `j` a probability vector supported
on `c⁻¹(j)`. They form a compact set. -/
theorem isCompact_weights {n : ℕ} (c : Fin n → Fin r) :
    IsCompact {W : Fin r → Fin n → ℝ | (∀ j k, 0 ≤ W j k) ∧ (∀ j k, c k ≠ j → W j k = 0) ∧
      ∀ j, ∑ k, W j k = 1} := by
  have h1 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j k, 0 ≤ W j k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j k, c k ≠ j → W j k = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j, ∑ k, W j k = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (0 : Fin r → Fin n → ℝ)) (b := 1)).of_isClosed_subset
    (h1.inter (h2.inter h3)) fun W hW => ⟨fun j k => hW.1 j k, fun j k => ?_⟩
  have := Finset.single_le_sum (f := W j) (fun i _ => hW.1 j i) (Finset.mem_univ k)
  rw [hW.2.2 j] at this
  exact this

/-- The set of point families `z` of `ℝ^d` such that the convex hulls of the classes of `c` share
a point is closed. -/
theorem isClosed_occursAt {n : ℕ} (c : Fin n → Fin r) (d : ℕ) :
    IsClosed {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} := by
  set K := {W : Fin r → Fin n → ℝ | (∀ j k, 0 ≤ W j k) ∧ (∀ j k, c k ≠ j → W j k = 0) ∧
      ∀ j, ∑ k, W j k = 1}
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_weights c)
  set S := {p : (Fin n → Fin d → ℝ) × K | ∀ j j',
      ∑ k, (p.2 : Fin r → Fin n → ℝ) j k • p.1 k = ∑ k, (p.2 : Fin r → Fin n → ℝ) j' k • p.1 k}
    with hS
  have hcont : ∀ j, Continuous fun p : (Fin n → Fin d → ℝ) × K =>
      ∑ k, (p.2 : Fin r → Fin n → ℝ) j k • p.1 k := fun j =>
    continuous_finsetSum _ fun k _ =>
      Continuous.smul (f := fun p : (Fin n → Fin d → ℝ) × K => (p.2 : Fin r → Fin n → ℝ) j k)
        (g := fun p => p.1 k)
        ((continuous_apply k).comp ((continuous_apply j).comp
          (continuous_subtype_val.comp continuous_snd)))
        ((continuous_apply k).comp continuous_fst)
  have hSc : IsClosed S := by
    simp only [hS, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun j' => isClosed_eq (hcont j) (hcont j')
  have hT : {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} =
      Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      have : ∀ j, ∃ w : Fin n → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ {k | c k = j} → w k = 0) ∧
          ∑ k, w k = 1 ∧ ∑ k, w k • z k = y := fun j => (mem_convexHull_image_iff _ _ _).1 (hy j)
      choose W hW0 hWA hW1 hWy using this
      refine ⟨(z, ⟨W, hW0, fun j k hk => hWA j k hk, hW1⟩), fun j j' => ?_, rfl⟩
      simp only
      rw [hWy j, hWy j']
    · rintro ⟨⟨z', ⟨W, hW0, hWA, hW1⟩⟩, hSz, rfl⟩
      rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j0⟩⟩
      · exact ⟨0, fun j => isEmptyElim j⟩
      · exact ⟨∑ k, W j0 k • z' k, fun j => (mem_convexHull_image_iff _ _ _).2
          ⟨W j, hW0 j, fun k hk => hWA j k hk, hW1 j, hSz j j0⟩⟩
  rw [hT]
  exact isClosedMap_fst_of_compactSpace _ hSc

/-- The set of sequences of length `M` in which the partition `c` occurs as a Tverberg partition
is closed. -/
theorem isClosed_occurs {n : ℕ} (c : Fin n → Fin r) (M d : ℕ) :
    IsClosed {x : Fin M → Fin d → ℝ | Occurs c x} := by
  have : {x : Fin M → Fin d → ℝ | Occurs c x} = ⋃ e : Fin n ↪o Fin M,
      (fun x : Fin M → Fin d → ℝ => x ∘ e) ⁻¹'
        {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} := by
    ext x
    simp only [Occurs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [this]
  have : Finite (Fin n ↪o Fin M) :=
    Finite.of_injective (fun e : Fin n ↪o Fin M => (e : Fin n → Fin M)) DFunLike.coe_injective
  exact isClosed_iUnion_of_finite fun e =>
    (isClosed_occursAt c d).preimage (continuous_pi fun k => continuous_apply (e k))

/-- Sanity check of `PorInput`: for `r = 1` there is a single class, which occurs in every
sequence of length `1`. -/
theorem porInput_one (d : ℕ) : PorInput 1 d := by
  intro c _
  refine ⟨1, ?_⟩
  have h : (1 - 1) * (d + 1) + 1 = 1 := by simp
  have : {x : Fin 1 → Fin d → ℝ | Occurs c x} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact ⟨(Fin.castOrderIso h).toOrderEmbedding, x 0, fun j =>
      subset_convexHull ℝ _ ⟨⟨0, by omega⟩, Subsingleton.elim _ _, rfl⟩⟩
  rw [this]
  exact dense_univ

/-- **Theorem 9.2**: let `r ≥ 2` and `⌊d/2⌋ ≤ dᵢ ≤ d` with `∑ dᵢ = (r-1)d`. Given Pór's theorem,
every sequence of `M` points of `ℝ^d` (for some `M`) has pairwise disjoint index sets `Xᵢ` with
`|Xᵢ| = dᵢ + 1` and `conv(p(X₁)) ∩ ⋯ ∩ conv(p(X_r)) ≠ ∅`.

Superseded by `Final.theorem_9_2` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2 (hr : 2 ≤ r) (por : PorInput r d) {dd : Fin r → ℕ}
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
theorem theorem_9_2_admissible (hr : 2 ≤ r) (por : PorInput r d) {dd : Fin r → ℕ}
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
theorem theorem_1_8 (por : ∀ r d, PorInput r d) : AffAPConjecture := by
  intro r d dd hr _ hadm
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    refine ⟨0, fun p => ⟨fun _ => {0}, ⟨fun i => ⟨Finset.singleton_nonempty _, by simp⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩, p 0, fun i => ⟨fun _ => 1, ⟨⟨fun _ =>
        zero_le_one, by simp⟩, fun v _ => by simp [Fin.ext_iff (a := v)]⟩, by simp [affMap]⟩⟩⟩
  · exact theorem_9_2_admissible h (por r d) hadm

end AdmissiblePrescribable

end
