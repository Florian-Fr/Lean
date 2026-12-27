module

public import TopComb.ManyMeasures.CommonEquipartition
public import TopComb.ManyMeasures.Pigeonhole

/-!
# Convex partitions in which every part is positive for many measures

Let `μ j` be `m` finite measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`, and let `c ≥ d`. The
theorems of this file give partitions of `ℝ^d` into `n` convex parts such that every part has
positive measure for at least `c` of the `m` measures, and that divide some measures equally. They
are the results of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part from
many measures*, arXiv:1710.05118, with the following numbers.

* `exists_isConvexPartition_card_pos`: for every `n ≥ 1` and `m ≥ n (c - d) + d`, at most `d - 1` of
  the measures, chosen in advance, are divided equally;
  `exists_isConvexPartition_card_pos_first` is **Theorem 1.6**, for the first `d - 1` measures;
* `exists_isConvexPartition_card_pos_of_measure_univ_eq`: **Corollary 1.7**: if the other measures
  have equal total, then their sum and the sum of all measures are divided equally, too;
* `exists_isConvexPartition_card_pos_one`: for every `n ≥ 1` and `m ≥ n (c - d) + d`, one of the
  measures, chosen in advance, is divided equally;
  `exists_isConvexPartition_card_pos_one_of_prime_pow` is **Theorem 1.4**, for a prime power
  `n = p^k` and `m ≥ n (c - d) + d n / p - n / p + 1`;
* `exists_isConvexPartition_card_pos_sum`: for every `n ≥ 1` and `m ≥ n (c - d + 1) + d - 1`, the
  sum of all measures is divided equally; `exists_isConvexPartition_card_pos_sum_of_prime_pow` is
  **Theorem 1.5**, for a prime power `n = p^k` and the two conditions of the paper on `m`.

For every `n` the subtraction `c - d` is the one of natural numbers. The hypothesis `c ≥ d` is only
needed where the bound is stated in rational numbers: for `c < d` the bound `n (c - d) + d` is `d`.

All proofs use a common equipartition of `d` measures (`exists_isConvexPartition_blocks`), as in the
second proof of Theorem 1.6 in the paper: disjoint blocks of the given measures are replaced by the
sums of the measures `μ j / μ j (ℝ^d)`. If a block has at least `n (r - 1) + 1` measures, then every
part has a value greater than `r - 1` for the sum. Every measure contributes at most `1`, so at
least `r` measures of the block are positive on the part. For Theorems 1.4 and 1.5 this replaces the
equivariant topology of Sections 2 and 3 of the paper and gives the statements for every `n`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace TopComb.ManyMeasures

variable {J K S : Type*} {d n c m : ℕ}

/-! ### Blocks of measures -/

/-- The sum of the measures `μ j / μ j (ℝ^d)` over a finite set of indices. -/
noncomputable def normalizedSum (μ : J → Measure (EuclideanSpace ℝ (Fin d))) (s : Finset J) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ j ∈ s, (μ j Set.univ)⁻¹ • μ j

theorem normalizedSum_apply (μ : J → Measure (EuclideanSpace ℝ (Fin d))) (s : Finset J)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedSum μ s A = ∑ j ∈ s, (μ j Set.univ)⁻¹ * μ j A := by
  simp [normalizedSum, sum_apply]

/-- The value `∑ j ∈ s, μ j A / μ j (ℝ^d)` as a real number. -/
theorem toReal_normalizedSum_apply (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (h₀ : ∀ j, 0 < μ j Set.univ) (s : Finset J)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (normalizedSum μ s A).toReal = ∑ j ∈ s, (μ j).real A / (μ j).real Set.univ := by
  rw [normalizedSum_apply, ENNReal.toReal_sum fun j _ =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (h₀ j).ne') (measure_ne_top _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_inv_mul]

theorem measureReal_univ_pos {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h₀ : 0 < μ Set.univ) : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos h₀.ne' (measure_ne_top _ _)

/-- **Equipartitions of blocks**: let `I k` be sets of indices of the measures `μ j`, and let `σ s`
be further measures, at most `d` sets and measures in total. There is a convex partition into `n`
parts that divides every `σ s` equally and for which the fractions `μ j (C i) / μ j (ℝ^d)`, for `j`
in `I k`, have the sum `#(I k) / n`. -/
theorem exists_isConvexPartition_blocks [Fintype K] [Fintype S] (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hKS : Fintype.card K + Fintype.card S ≤ d) (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ)
    (I : K → Finset J) (σ : S → Measure (EuclideanSpace ℝ (Fin d))) [∀ s, IsFiniteMeasure (σ s)]
    (hσ : ∀ s, σ s ≪ volume) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i s, σ s (C i) = σ s Set.univ / n) ∧
      ∀ i k, ∑ j ∈ I k, (μ j).real (C i) / (μ j).real Set.univ = #(I k) / n := by
  let ν : K ⊕ S → Measure (EuclideanSpace ℝ (Fin d)) := Sum.elim (fun k => normalizedSum μ (I k)) σ
  have h₁ (k) (A : Set (EuclideanSpace ℝ (Fin d))) : normalizedSum μ (I k) A ≠ ∞ := by
    rw [normalizedSum_apply]
    exact ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (h₀ j).ne') (measure_ne_top _ _)
  have hν (x) : IsFiniteMeasure (ν x) := by
    rcases x with k | s
    · exact ⟨(h₁ k _).lt_top⟩
    · exact inferInstanceAs (IsFiniteMeasure (σ s))
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_forall_measure_eq hd hn
    (by simpa using hKS) ν fun x => by
      rcases x with k | s
      · intro A hA
        change normalizedSum μ (I k) A = 0
        rw [normalizedSum_apply]
        exact sum_eq_zero fun j _ => by rw [hμ j hA, mul_zero]
      · exact hσ s
  refine ⟨C, hC, fun i s => h i (.inr s), fun i k => ?_⟩
  have h₂ : normalizedSum μ (I k) (C i) = normalizedSum μ (I k) Set.univ / n := h i (.inl k)
  rw [← toReal_normalizedSum_apply μ h₀, h₂, ENNReal.toReal_div, toReal_normalizedSum_apply μ h₀,
    ENNReal.toReal_natCast, sum_congr rfl fun j _ => div_self (measureReal_univ_pos (h₀ j)).ne']
  simp

/-- If a block has at least `n (r - 1) + 1` measures and its fractions have the sum `#s / n` on a
set `A`, then at least `r` measures of the block are positive on `A`. -/
theorem le_card_filter_measure_pos (hn : 1 ≤ n) (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] {s : Finset J} {A : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∑ j ∈ s, (μ j).real A / (μ j).real Set.univ = #s / n) {r : ℕ} (hr : n * r + 1 ≤ #s) :
    r + 1 ≤ #{j ∈ s | 0 < μ j A} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (le_card_filter_pos_of_lt_sum (s := s) (r := r + 1)
    (x := fun j => (μ j).real A / (μ j).real Set.univ) (fun j _ =>
      div_le_one_of_le₀ (measureReal_mono (Set.subset_univ A)) measureReal_nonneg) ?_).trans
    (card_le_card (monotone_filter_right _ fun j _ hj => ?_))
  · rw [h, lt_div_iff₀ hn']
    have : (n : ℝ) * r + 1 ≤ #s := by exact_mod_cast hr
    push_cast
    linarith
  · refine pos_of_ne_zero fun h' => ?_
    simp [measureReal_def, h'] at hj

/-! ### Equipartitions of `d - 1` of the measures -/

/-- The measures with indices in a set `S` of `d - 1` indices are divided equally, the fractions of
the other measures have equal sums, and every part is positive for `c` measures. -/
theorem exists_isConvexPartition_card_pos_aux [Fintype J] [DecidableEq J] (hn : 1 ≤ n)
    (hm : n * (c - d) + d ≤ Fintype.card J) (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ)
    {S : Finset J} (hS : #S + 1 = d) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, ∀ j ∈ S, μ j (C i) = μ j Set.univ / n) ∧
      (∀ i, ∑ j ∈ Sᶜ, (μ j).real (C i) / (μ j).real Set.univ = #Sᶜ / n) ∧
      ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  obtain ⟨C, hC, h₁, h₂⟩ := exists_isConvexPartition_blocks (K := Unit) (S := S) (by lia) hn
    (by simp; lia) μ hμ h₀ (fun _ => Sᶜ) (fun s => μ s) fun s => hμ s
  refine ⟨C, hC, fun i j hj => h₁ i ⟨j, hj⟩, fun i => h₂ i (), fun i => ?_⟩
  have hSc : #Sᶜ = Fintype.card J - #S := card_compl S
  have h₃ := le_card_filter_measure_pos hn μ (h₂ i ()) (r := c - d) (by lia)
  have h₄ : #{j ∈ S | 0 < μ j (C i)} = #S := by
    rw [filter_true_of_mem fun j hj => ?_]
    rw [h₁ i ⟨j, hj⟩]
    exact ENNReal.div_pos (h₀ j).ne' (ENNReal.natCast_ne_top _)
  have h₅ : #{j ∈ S | 0 < μ j (C i)} + #{j ∈ Sᶜ | 0 < μ j (C i)} ≤ #{j | 0 < μ j (C i)} := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono (filter_subset _ _)
      (filter_subset _ _)), ← filter_union, union_compl]
  lia

/-- **Every part is positive for `c` of the measures, and at most `d - 1` measures are divided
equally**: Theorem 1.6 of arXiv:1710.05118 with a set `S` of fewer than `d` indices chosen in
advance. Let `n ≥ 1`, and let `μ j` be at least `n (c - d) + d` finite measures on `ℝ^d`
with densities and `μ j (ℝ^d) > 0`. There is a partition of `ℝ^d` into `n` convex parts that divides
the measures with indices in `S` equally and in which every part has positive measure for at least
`c` of the measures. -/
theorem exists_isConvexPartition_card_pos [Fintype J] (hn : 1 ≤ n)
    (hm : n * (c - d) + d ≤ Fintype.card J) (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ)
    {S : Finset J} (hS : #S < d) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, ∀ j ∈ S, μ j (C i) = μ j Set.univ / n) ∧ ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  classical
  obtain ⟨T, hST, hT⟩ := exists_superset_card_eq (s := S) (n := d - 1) (by lia) (by lia)
  obtain ⟨C, hC, h₁, -, h₂⟩ := exists_isConvexPartition_card_pos_aux hn hm μ hμ h₀ (S := T)
    (by lia)
  exact ⟨C, hC, fun i j hj => h₁ i j (hST hj), h₂⟩

/-- **Theorem 1.6** of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures* (arXiv:1710.05118). Let `d ≥ 1`, `n ≥ 1` and `m = n (c - d) + d`, and let
`μ j` be `m` finite measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`. There is a partition of
`ℝ^d` into `n` convex parts that divides the first `d - 1` measures equally and in which every part
has positive measure for at least `c` of the measures. (The paper has
`c ≥ d ≥ 2` and `n ≥ 2`.) -/
theorem exists_isConvexPartition_card_pos_first (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hm : m = n * (c - d) + d) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, ∀ j : Fin m, (j : ℕ) < d - 1 → μ j (C i) = μ j Set.univ / n) ∧
      ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  obtain ⟨C, hC, h₁, h₂⟩ := exists_isConvexPartition_card_pos hn (by simpa using hm.ge) μ hμ h₀
    (S := {j | (j : ℕ) < d - 1}) (by rw [Fin.card_filter_val_lt]; lia)
  exact ⟨C, hC, fun i j hj => h₁ i j (by simpa using hj), h₂⟩

/-- **Corollary 1.7** of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures* (arXiv:1710.05118). Let `d ≥ 1`, `n ≥ 1` and `m = n (c - d) + d`, and let
`μ j` be `m` finite measures on `ℝ^d` with densities and `μ j (ℝ^d) > 0`. The measures with the
numbers `d, …, m` have equal total. Then there is a partition of `ℝ^d` into `n` convex parts that
divides equally the first `d - 1` measures, the sum of the other measures, and the sum of all
measures, and in which every part has positive measure for at least `c` of the measures. The indices
in `Fin m` begin with `0`, so the numbers `d, …, m` have the indices `j ≥ d - 1`. -/
theorem exists_isConvexPartition_card_pos_of_measure_univ_eq (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hm : m = n * (c - d) + d) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ)
    (hT : ∀ j j' : Fin m, d - 1 ≤ (j : ℕ) → d - 1 ≤ (j' : ℕ) → μ j Set.univ = μ j' Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, ∀ j : Fin m, (j : ℕ) < d - 1 → μ j (C i) = μ j Set.univ / n) ∧
      (∀ i, (∑ j ∈ {j : Fin m | d - 1 ≤ (j : ℕ)}, μ j) (C i) =
        (∑ j ∈ {j : Fin m | d - 1 ≤ (j : ℕ)}, μ j) Set.univ / n) ∧
      (∀ i, (∑ j, μ j) (C i) = (∑ j, μ j) Set.univ / n) ∧
      ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  have hSc : ({j : Fin m | (j : ℕ) < d - 1} : Finset (Fin m))ᶜ =
      ({j : Fin m | d - 1 ≤ (j : ℕ)} : Finset (Fin m)) := by
    ext j
    simp
  obtain ⟨C, hC, h₁, h₂, h₃⟩ := exists_isConvexPartition_card_pos_aux hn
    (by simpa using hm.ge) μ hμ h₀ (S := {j | (j : ℕ) < d - 1})
    (by rw [Fin.card_filter_val_lt]; lia)
  have h₄ (i) : (∑ j ∈ {j : Fin m | d - 1 ≤ (j : ℕ)}, μ j) (C i) =
      (∑ j ∈ {j : Fin m | d - 1 ≤ (j : ℕ)}, μ j) Set.univ / n := by
    let l : Fin m := ⟨d - 1, by lia⟩
    have hl := measureReal_univ_pos (h₀ l)
    have h := h₂ i
    rw [hSc] at h
    have hT' (j : Fin m) (hj : j ∈ ({j : Fin m | d - 1 ≤ (j : ℕ)} : Finset (Fin m))) :
        μ j Set.univ = μ l Set.univ := hT j l (mem_filter.1 hj).2 le_rfl
    rw [sum_congr rfl fun j hj => by rw [measureReal_def (μ j) Set.univ, hT' j hj,
      ← measureReal_def], ← sum_div, div_eq_iff hl.ne'] at h
    rw [sum_apply, sum_apply, ← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _)
      (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _)
        (by simpa using (Nat.one_le_iff_ne_zero.1 hn))), ENNReal.toReal_div,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, sum_congr rfl hT', sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp only [← measureReal_def]
    rw [h]
    ring
  have h₁' (i) (j : Fin m) (hj : (j : ℕ) < d - 1) : μ j (C i) = μ j Set.univ / n :=
    h₁ i j (by simpa using hj)
  refine ⟨C, hC, h₁', h₄, fun i => ?_, h₃⟩
  have h := h₄ i
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin m => d - 1 ≤ (j : ℕ)), add_apply,
    add_apply, h, ENNReal.add_div]
  congr 1
  rw [sum_apply, sum_apply, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun j hj => by rw [h₁' i j (not_le.1 (mem_filter.1 hj).2), div_eq_mul_inv]

/-! ### Equipartitions of one of the measures -/

/-- **Every part is positive for `c` of the measures, and one measure is divided equally**, for
every number `n ≥ 1` of parts and at least `n (c - d) + d` measures. The measure `μ j₀` is chosen in
advance. For prime powers `n` this contains Theorem 1.4 of arXiv:1710.05118. -/
theorem exists_isConvexPartition_card_pos_one [Fintype J] (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hm : n * (c - d) + d ≤ Fintype.card J) (μ : J → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) (j₀ : J) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, μ j₀ (C i) = μ j₀ Set.univ / n) ∧ ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  obtain ⟨C, hC, h₁, h₂⟩ := exists_isConvexPartition_card_pos hn hm μ hμ h₀ (S := {j₀})
    (by rw [card_singleton]; lia)
  exact ⟨C, hC, fun i => h₁ i j₀ (mem_singleton_self j₀), h₂⟩

/-- **Theorem 1.4** of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures* (arXiv:1710.05118). Let `d ≥ 2` and `c ≥ d`, let `n = p^k` be a prime power, and
let `μ j` be `m ≥ n (c - d) + d n / p - n / p + 1` finite measures on `ℝ^d` with densities and
`μ j (ℝ^d) > 0`. There is a partition of `ℝ^d` into `n` convex parts that divides the measure `μ j₀`
equally and in which every part has positive measure for at least `c` of the measures. The paper
states this for the last measure `μ_m`; here `j₀` is any index. The bound is at least
`n (c - d) + d`, so `exists_isConvexPartition_card_pos_one` applies. -/
theorem exists_isConvexPartition_card_pos_one_of_prime_pow {p k : ℕ} (hd : 2 ≤ d) (hc : d ≤ c)
    (hp : p.Prime) (hk : k ≠ 0) (hn : n = p ^ k)
    (hm : (n * (c - d) + d * n / p - n / p + 1 : ℚ) ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) (j₀ : Fin m) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, μ j₀ (C i) = μ j₀ Set.univ / n) ∧ ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  have hn₁ : 1 ≤ n := hn ▸ Nat.one_le_pow _ _ hp.pos
  refine exists_isConvexPartition_card_pos_one hd hn₁ ?_ μ hμ h₀ j₀
  obtain ⟨q, rfl⟩ : ∃ q, n = p * q := hn ▸ dvd_pow_self p hk
  have hp₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_mul_pos_left hn₁
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have e₁ : (d * (p * q : ℕ) / p : ℚ) = d * q := by push_cast; field_simp
  have e₂ : ((p * q : ℕ) / p : ℚ) = q := by push_cast; field_simp
  rw [e₁, e₂] at hm
  rw [Fintype.card_fin, ← Nat.cast_le (α := ℚ)]
  push_cast [Nat.cast_sub hc] at hm ⊢
  nlinarith

/-! ### Equipartitions of the sum of the measures -/

/-- **Every part is positive for `c` of the measures, and the sum of the measures is divided
equally**, for every number `n ≥ 1` of parts and at least `n (c - d + 1) + d - 1` measures. For
prime powers `n` this contains Theorem 1.5 of arXiv:1710.05118. -/
theorem exists_isConvexPartition_card_pos_sum [Fintype J] (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hm : n * (c - d + 1) + d - 1 ≤ Fintype.card J)
    (μ : J → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, (∑ j, μ j) (C i) = (∑ j, μ j) Set.univ / n) ∧ ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  obtain ⟨r, hr, -⟩ := exists_fin_sum_eq_balanced (d := d - 1) (by lia) (c - d + 1)
  have hsum : ∑ k, (n * r k + 1) = n * (c - d + 1) + (d - 1) := by
    rw [sum_add_distrib, ← mul_sum, hr]
    simp
  obtain ⟨I, -, hI, hcard⟩ := exists_disjoint_subsets_card_eq (t := (univ : Finset J))
    (m := fun k => n * r k + 1) (by rw [hsum, card_univ]; lia)
  obtain ⟨C, hC, h₁, h₂⟩ := exists_isConvexPartition_blocks (S := Unit) (by lia) hn
    (by simp; lia) μ hμ h₀ I (fun _ => ∑ j, μ j) fun _ A hA => by
      rw [sum_apply]
      exact sum_eq_zero fun j _ => hμ j hA
  refine ⟨C, hC, fun i => h₁ i (), fun i => ?_⟩
  refine le_trans ?_ (sum_le_card_filter_of_disjoint hI fun k =>
    le_card_filter_measure_pos hn μ (h₂ i k) (hcard k).ge)
  rw [sum_add_distrib, hr]
  simp
  lia

/-- **Theorem 1.5** of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures* (arXiv:1710.05118). Let `d ≥ 2` and `c ≥ d`, let `n = p^k` be a prime power, and
let `m` satisfy one of the conditions

* (a) `n (c - 1) ≥ m` and `max {m, n} ≥ n (c - d) + d n / p - n / p + n`, or
* (b) `n (c - 1) < m`.

For `m` finite measures `μ j` on `ℝ^d` with densities and `μ j (ℝ^d) > 0` there is a partition of
`ℝ^d` into `n` convex parts that divides the sum of the measures equally and in which every part has
positive measure for at least `c` of the measures. Both conditions give
`m ≥ n (c - d + 1) + d - 1`, so `exists_isConvexPartition_card_pos_sum` applies. -/
theorem exists_isConvexPartition_card_pos_sum_of_prime_pow {p k : ℕ} (hd : 2 ≤ d) (hc : d ≤ c)
    (hp : p.Prime) (hk : k ≠ 0) (hn : n = p ^ k)
    (hm : (m ≤ n * (c - 1) ∧ (n * (c - d) + d * n / p - n / p + n : ℚ) ≤ max m n) ∨
      n * (c - 1) < m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∀ j, 0 < μ j Set.univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      (∀ i, (∑ j, μ j) (C i) = (∑ j, μ j) Set.univ / n) ∧ ∀ i, c ≤ #{j | 0 < μ j (C i)} := by
  have hn₁ : 1 ≤ n := hn ▸ Nat.one_le_pow _ _ hp.pos
  refine exists_isConvexPartition_card_pos_sum hd hn₁ ?_ μ hμ h₀
  rw [Fintype.card_fin]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases hm with ⟨-, hm⟩ | hm
  · obtain ⟨q, rfl⟩ : ∃ q, n = p * q := hn ▸ dvd_pow_self p hk
    have hp₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq : 1 ≤ q := Nat.pos_of_mul_pos_left hn₁
    have e₁ : ((2 + b : ℕ) * (p * q : ℕ) / p : ℚ) = (2 + b) * q := by push_cast; field_simp
    have e₂ : ((p * q : ℕ) / p : ℚ) = q := by push_cast; field_simp
    rw [e₁, e₂] at hm
    have hm' : p * q * a + (1 + b) * q + p * q ≤ max m (p * q) := by
      rw [← Nat.cast_le (α := ℚ)]
      push_cast at hm ⊢
      linarith
    have h₁ : 1 + b ≤ (1 + b) * q := Nat.le_mul_of_pos_right _ hq
    rcases le_max_iff.1 hm' with h | h
    · rw [Nat.add_sub_cancel_left, mul_add]
      lia
    · lia
  · rw [Nat.add_sub_cancel_left]
    have h₁ : b ≤ n * b := Nat.le_mul_of_pos_left _ hn₁
    have h₂ : n * (2 + b + a - 1) = n * b + n * a + n := by
      rw [show 2 + b + a - 1 = b + a + 1 by lia]
      ring
    rw [mul_add]
    lia

end TopComb.ManyMeasures
