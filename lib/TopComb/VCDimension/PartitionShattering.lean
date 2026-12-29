module

public import Mathlib.Combinatorics.Hall.Basic
public import TopComb.VCDimension.SetExpressions

/-!
# Shattering of partitions into several parts

Let `𝓕` be a family of subsets of a set `X`. A partition of a finite set `S ⊆ X` into `r` parts
`S_1, …, S_r` is *realizable* if there are members `e_1, …, e_r` of `𝓕` with `S_i ⊆ e_i` for all `i`
and without a common point in `S`. The set `S` is *`r`-shattered* if all its partitions into `r`
parts, which may be empty, are realizable (`TopComb.VCDimension.IsPartitionShattered`). For `r = 2`
these are the shattered sets of the theory of Vapnik and Chervonenkis.

## Main results

* `TopComb.VCDimension.isPartitionShattered_two_iff`,
  `TopComb.VCDimension.IsPartitionShattered.mono_right`: the case `r = 2` and the monotonicity
  in `r`.
* `TopComb.VCDimension.IsPartitionShattered.card_le`: if the Vapnik–Chervonenkis dimension of `𝓕`
  is at most `d`, then an `r`-shattered set has at most `6 d r² log r` elements.
* `TopComb.VCDimension.exists_isPartitionShattered`: for all `d ≥ 1` and `r ≥ 2` there is a family
  of dimension `d` with an `r`-shattered set of `d ⌊r / 2⌋²` elements.
* `TopComb.VCDimension.card_realizable_le`: if no `r`-shattered set has more than `t` elements, then
  a set of `m` elements has at most `∑_{i ≤ t} C(m, i) (r - 1) ^ (m - i)` realizable partitions.

## The proofs

If `e_1, …, e_r` have no common point in a set `S` of `m` elements, then at most `(r - 1) ^ m`
partitions of `S` satisfy `S_i ⊆ e_i` for all `i`. So an `r`-shattered set satisfies
`r ^ m ≤ (r - 1) ^ m φ ^ r`, where `φ` is the number of the traces of the members of `𝓕` on `S`. The
bound for the number of the realizable partitions is a version of the Sauer–Shelah lemma for
functions with `r` values (`TopComb.VCDimension.card_le_sum_full_restrictions`).

In the example the set consists of `d` groups of `⌊r / 2⌋` blocks of `⌊r / 2⌋` elements. The members
of the family are the complements of the sets that contain at most one block of every group.

## References

* N. Alon, *On the density of sets of vectors*, Discrete Math. 46 (1983), 199–202.
* N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions
  of convex sets*, arXiv:2506.17777.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.VCDimension

variable {X : Type*} {𝓕 : Set (Set X)} {S : Finset X} {r d m : ℕ}

/-! ### Realizable partitions -/

/-- The partition of `S` into the sets `{x ∈ S | c x = i}`, `i < r`, is *realizable* by the family
`𝓕` if there are members `e i` of `𝓕` that contain the parts and have no common point in `S`. -/
def IsRealizable (𝓕 : Set (Set X)) (S : Finset X) (c : X → Fin r) : Prop :=
  ∃ e : Fin r → Set X, (∀ i, e i ∈ 𝓕) ∧ (∀ x ∈ S, x ∈ e (c x)) ∧ ∀ x ∈ S, ∃ i, x ∉ e i

/-- A finite set `S` is *`r`-shattered* by the family `𝓕` if every partition of `S` into `r` parts
is realizable. The parts may be empty. -/
def IsPartitionShattered (r : ℕ) (𝓕 : Set (Set X)) (S : Finset X) : Prop :=
  ∀ c : X → Fin r, IsRealizable 𝓕 S c

/-- The sets that are `2`-shattered are the shattered sets. -/
theorem isPartitionShattered_two_iff : IsPartitionShattered 2 𝓕 S ↔ IsShattered 𝓕 S := by
  classical
  rw [isShattered_iff]
  constructor
  · intro h B hB
    obtain ⟨e, he, h1, h2⟩ := h fun x => if x ∈ B then 0 else 1
    refine ⟨e 0, he 0, fun x hx => ⟨fun hx0 => ?_, fun hxB => by simpa [hxB] using h1 x hx⟩⟩
    by_contra hxB
    have h3 : x ∈ e 1 := by simpa [hxB] using h1 x hx
    obtain ⟨i, hi⟩ := h2 x hx
    fin_cases i
    exacts [hi hx0, hi h3]
  · intro h c
    obtain ⟨e₀, he₀, h₀⟩ := h {x ∈ S | c x = 0} (filter_subset _ _)
    obtain ⟨e₁, he₁, h₁⟩ := h {x ∈ S | c x = 1} (filter_subset _ _)
    refine ⟨![e₀, e₁], fun i => by fin_cases i <;> assumption, fun x hx => ?_, fun x hx => ?_⟩
    · obtain hc | hc : c x = 0 ∨ c x = 1 := by omega
      · rw [hc]
        exact (h₀ x hx).2 (mem_filter.2 ⟨hx, hc⟩)
      · rw [hc]
        exact (h₁ x hx).2 (mem_filter.2 ⟨hx, hc⟩)
    · by_cases hc : c x = 0
      · refine ⟨1, fun h1 => ?_⟩
        have h2 := (mem_filter.1 ((h₁ x hx).1 h1)).2
        rw [hc] at h2
        exact zero_ne_one h2
      · exact ⟨0, fun h1 => hc (mem_filter.1 ((h₀ x hx).1 h1)).2⟩

/-- An `r`-shattered set is `q`-shattered for all `q ≥ r`. -/
theorem IsPartitionShattered.mono_right {q : ℕ} (h : IsPartitionShattered r 𝓕 S) (hr : 1 ≤ r)
    (hq : r ≤ q) : IsPartitionShattered q 𝓕 S := by
  intro c
  -- the last `q - r + 1` parts are united
  let g : Fin q → Fin r := fun i => ⟨min i (r - 1), by omega⟩
  obtain ⟨e, he, h1, h2⟩ := h (g ∘ c)
  refine ⟨e ∘ g, fun i => he _, h1, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := h2 x hx
  refine ⟨⟨i, i.2.trans_le hq⟩, ?_⟩
  have h3 : g ⟨i, i.2.trans_le hq⟩ = i := Fin.ext (min_eq_left (Nat.le_sub_one_of_lt i.2))
  rwa [Function.comp_apply, h3]

/-! ### The bound for shattered sets -/

/-- **Counting partitions.** Let every coloring of `β` with `r` colors be realized by one of the
sequences `e_1, …, e_r` of subsets of `β` in a set `𝓔`, that is, `e_i` contains the elements of
color `i` for all `i`. If none of the sequences in `𝓔` has a common element, then `r ^ |β| ≤ |𝓔| (r
- 1) ^ |β|`. -/
theorem pow_card_le_card_mul_pow {β : Type*} [Fintype β] [DecidableEq β]
    (𝓔 : Finset (Fin r → Finset β)) (h1 : ∀ e ∈ 𝓔, ∀ b, ∃ i, b ∉ e i)
    (h2 : ∀ c : β → Fin r, ∃ e ∈ 𝓔, ∀ b, b ∈ e (c b)) :
    r ^ Fintype.card β ≤ #𝓔 * (r - 1) ^ Fintype.card β := by
  classical
  have h3 : (univ : Finset (β → Fin r)) ⊆
      𝓔.biUnion fun e => Fintype.piFinset fun b => {i | b ∈ e i} := fun c _ => by
    obtain ⟨e, he, h⟩ := h2 c
    exact mem_biUnion.2 ⟨e, he, Fintype.mem_piFinset.2 fun b => mem_filter.2 ⟨mem_univ _, h b⟩⟩
  have h4 := card_le_card h3
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h4
  refine h4.trans (card_biUnion_le_card_mul _ _ _ fun e he => ?_)
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (r - 1) fun b _ => ?_).trans_eq (by rw [card_univ])
  obtain ⟨i, hi⟩ := h1 e he b
  have h5 : #{i | b ∈ e i} < #(univ : Finset (Fin r)) :=
    card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, hi⟩)
  rw [card_univ, Fintype.card_fin] at h5
  omega

/-- If `r ^ m ≤ (C(m, 0) + ⋯ + C(m, d)) ^ k (r - 1) ^ m` and `r ≥ 2`, `k ≥ 2`, then
`m ≤ 3 d r k log (r k)`. -/
theorem le_mul_log_of_pow_le_mul_pow {k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (h : r ^ m ≤ (∑ j ∈ range (d + 1), m.choose j) ^ k * (r - 1) ^ m) :
    (m : ℝ) ≤ 3 * d * (r * k) * Real.log (r * k) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : m = 0 := by
      by_contra hm
      simp only [zero_add, sum_range_one, Nat.choose_zero_right, one_pow, one_mul] at h
      exact absurd h (not_le.2 (Nat.pow_lt_pow_left (by omega) hm))
    simp [this]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set M : ℝ := r * k with hM
  have hM4 : 4 ≤ M := by nlinarith
  have hL : Real.log 4 ≤ Real.log M := Real.log_le_log (by norm_num) hM4
  have hL4 : (1.386 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hL3 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) (by linarith)
  set L := Real.log M with hLdef
  by_contra! hlt
  have hdm : d ≤ m := by
    have h1 : (d : ℝ) * 1 ≤ d * (3 * M * L) := mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
    have h2 : (d : ℝ) ≤ m := by linarith
    exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := hd0.trans_le (by exact_mod_cast hdm)
  -- the logarithm of the inequality
  have h1 : (r : ℝ) ^ m ≤ ((Real.exp 1 * m / d) ^ d) ^ k * ((r : ℝ) - 1) ^ m := by
    have h2 : (r : ℝ) ^ m ≤
        ((∑ j ∈ range (d + 1), m.choose j : ℕ) : ℝ) ^ k * ((r : ℝ) - 1) ^ m := by
      rw [← Nat.cast_pred (by omega : 0 < r)]
      exact_mod_cast h
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k)
      (pow_nonneg (by linarith) _))
    rw [Nat.range_succ_eq_Iic]
    exact Piercing.sum_choose_le_exp_mul_div_pow hd hdm
  have h2 : (m : ℝ) * Real.log r ≤
      k * (d * (1 + Real.log (m / d))) + m * Real.log ((r : ℝ) - 1) := by
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp] at h3
    exact h3
  have h3 : (r : ℝ)⁻¹ ≤ Real.log r - Real.log ((r : ℝ) - 1) := by
    have h4 := Real.log_le_sub_one_of_pos (x := ((r : ℝ) - 1) / r)
      (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith), sub_div, div_self (by linarith)] at h4
    rw [inv_eq_one_div]
    linarith
  set u : ℝ := m / d with hu
  have hu0 : 0 < u := by positivity
  have hum : (m : ℝ) = u * d := by rw [hu, div_mul_cancel₀ _ hd0.ne']
  have h4 : u ≤ M * (1 + Real.log u) := by
    have h5 : (m : ℝ) * (r : ℝ)⁻¹ ≤ k * (d * (1 + Real.log u)) := by
      have := mul_le_mul_of_nonneg_left h3 hm0.le
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), hum] at h5
    refine le_of_mul_le_mul_right ?_ hd0
    rw [hM]
    linarith
  -- the tangent of the logarithm at `3 M L`
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by linarith
  have h5 : Real.log u ≤ 3 * L - 2 + u / (3 * M * L) := by
    have h6 := Real.log_le_sub_one_of_pos (x := u / (3 * M * L)) (by positivity)
    rw [Real.log_div hu0.ne' (by positivity), Real.log_mul (by positivity) hL0.ne',
      Real.log_mul (by norm_num) hM0.ne'] at h6
    have h7 := Real.log_le_sub_one_of_pos hL0
    linarith
  have h6 : u ≤ M * (3 * L - 1) + u / (3 * L) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (add_le_add_right h5 1) hM0.le).trans_eq ?_)
    field_simp
    ring
  have h7 : 3 * M * L < u := by
    rw [hu, lt_div_iff₀ hd0]
    linarith
  have h8 : u / (3 * L) * (3 * L) = u := div_mul_cancel₀ _ (by positivity)
  have h9 : 0 < 3 * L - 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_right h7 h9, mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 3 * L)]

/-- **Partition shattered sets of families of bounded dimension.** If the Vapnik–Chervonenkis
dimension of `𝓕` is at most `d` and `r ≥ 2`, then every `r`-shattered set has at most `6 d r² log r`
elements. This is the upper bound in Lemma 2.7 of N. Alon, S. Smorodinsky, *Extended VC-dimension,
and Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777. -/
theorem IsPartitionShattered.card_le (hr : 2 ≤ r) (h𝓕 : VCDimLE 𝓕 d)
    (hS : IsPartitionShattered r 𝓕 S) : (#S : ℝ) ≤ 6 * d * r ^ 2 * Real.log r := by
  classical
  let z : S → X := (↑)
  let 𝓔 : Finset (Fin r → Finset S) :=
    {e ∈ Fintype.piFinset fun _ => indexTraces 𝓕 z | ∀ b, ∃ i, b ∉ e i}
  have h1 : r ^ #S ≤ #𝓔 * (r - 1) ^ #S := by
    have h2 := pow_card_le_card_mul_pow 𝓔 (fun e he => (mem_filter.1 he).2) fun c => by
      obtain ⟨e, he, h3, h4⟩ := hS fun x => if h : x ∈ S then c ⟨x, h⟩ else ⟨0, by omega⟩
      refine ⟨fun i => {b | (b : X) ∈ e i}, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        mem_indexTraces.2 ⟨e i, he i, fun b => by simp [z]⟩, fun b => ?_⟩, fun b => ?_⟩
      · simpa using h4 b b.2
      · simpa using h3 b b.2
    rwa [Fintype.card_coe] at h2
  have h2 : #𝓔 ≤ (∑ j ∈ range (d + 1), (#S).choose j) ^ r := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ r
    have h3 := card_indexTraces_le h𝓕 z
    rwa [Fintype.card_coe] at h3
  have h3 := le_mul_log_of_pow_le_mul_pow hr hr (h1.trans (Nat.mul_le_mul_right _ h2))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [Real.log_mul hr0.ne' hr0.ne'] at h3
  linarith

/-! ### An example with many elements -/

/-- The elements of the example: `d` groups of `q` blocks of `q` elements. -/
abbrev BlockPoint (d q : ℕ) : Type := Fin d × Fin q × Fin q

/-- The family of the example: for a choice of at most one block in every group the set of the
elements outside the chosen blocks. -/
def blockComplements (d q : ℕ) : Set (Set (BlockPoint d q)) :=
  Set.range fun g : Fin d → Option (Fin q) => {x | g x.1 ≠ some x.2.1}

/-- The dimension of the family of the example is `d` if the groups have a block. -/
theorem vcDimLE_blockComplements_iff {d q : ℕ} (hq : 1 ≤ q) {k : ℕ} :
    VCDimLE (blockComplements d q) k ↔ d ≤ k := by
  classical
  constructor
  · intro h
    -- one element of every group
    let i₀ : Fin q := ⟨0, hq⟩
    have h1 := vcDimLE_iff.1 h (univ.image fun a : Fin d => (a, i₀, i₀)) (isShattered_iff.2
      fun B _ => ⟨_, ⟨fun a => if (a, i₀, i₀) ∈ B then none else some i₀, rfl⟩, fun x hx => by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hx
        by_cases ha : (a, i₀, i₀) ∈ B <;> simp [ha]⟩)
    rwa [card_image_of_injective _ fun a b hab => congrArg Prod.fst hab, card_univ,
      Fintype.card_fin] at h1
  · intro hk
    refine VCDimLE.mono (vcDimLE_iff.2 fun A hA => ?_) hk
    rw [isShattered_iff] at hA
    refine (card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_).trans_eq (card_fin d)
    intro x hx y hy hxy
    by_contra hne
    -- both elements are missed, so they lie in one block
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hA ∅ (empty_subset _)
    have h1 : g x.1 = some x.2.1 := by simpa using hg x hx
    have h2 : g y.1 = some y.2.1 := by simpa using hg y hy
    obtain ⟨_, ⟨g', rfl⟩, hg'⟩ := hA {x} (singleton_subset_iff.2 hx)
    have h3 : g' x.1 ≠ some x.2.1 := by simpa using hg' x hx
    have h4 : g' y.1 = some y.2.1 := by simpa [Ne.symm hne] using hg' y hy
    rw [← hxy, h1, Option.some_inj] at h2
    rw [← hxy, ← h2] at h4
    exact h3 h4

/-- If `q` blocks of `q` elements are colored with at least `2 q` colors, then there are different
colors for the blocks such that no block contains an element of its color. -/
theorem exists_injective_forall_ne {q : ℕ} (hq : 2 * q ≤ r) (c : Fin q → Fin q → Fin r) :
    ∃ g : Fin q → Fin r, Function.Injective g ∧ ∀ i j, c i j ≠ g i := by
  classical
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun i : Fin q => univ \ univ.image (c i)).1 fun s => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · refine le_trans ?_ (card_le_card (subset_biUnion_of_mem
          (fun i : Fin q => univ \ univ.image (c i)) hi))
        have h1 := card_le_univ s
        have h2 : #(univ.image (c i)) ≤ q := card_image_le.trans_eq (card_fin q)
        have h3 := le_card_sdiff (univ.image (c i)) (univ : Finset (Fin r))
        rw [Fintype.card_fin] at h1
        rw [card_univ, Fintype.card_fin] at h3
        omega
  exact ⟨g, hg, fun i j h => (mem_sdiff.1 (hg' i)).2 (mem_image.2 ⟨j, mem_univ _, h⟩)⟩

/-- **A partition shattered set with many elements.** For all `d` and `r ≥ 2` there is a family of
Vapnik–Chervonenkis dimension `d` with an `r`-shattered set of `d ⌊r / 2⌋²` elements. This is the
lower bound in Lemma 2.7 of N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg
type theorems for unions of convex sets*, arXiv:2506.17777. -/
theorem exists_isPartitionShattered (d : ℕ) (hr : 2 ≤ r) :
    ∃ (Y : Type) (𝓖 : Set (Set Y)) (S : Finset Y), (∀ k, VCDimLE 𝓖 k ↔ d ≤ k) ∧
      IsPartitionShattered r 𝓖 S ∧ #S = d * (r / 2) ^ 2 := by
  classical
  refine ⟨BlockPoint d (r / 2), blockComplements d (r / 2), univ,
    fun k => vcDimLE_blockComplements_iff (by omega), fun c => ?_, by simp [sq]⟩
  choose g hg hgc using fun a : Fin d =>
    exists_injective_forall_ne (q := r / 2) (by omega) fun i j => c (a, i, j)
  refine ⟨fun k => {x | (if h : ∃ i, g x.1 i = k then some h.choose else none) ≠ some x.2.1},
    fun k => ⟨fun a => if h : ∃ i, g a i = k then some h.choose else none, rfl⟩,
    fun x _ => ?_, fun x _ => ⟨g x.1 x.2.1, ?_⟩⟩
  · rw [Set.mem_ofPred_eq]
    split_ifs with h
    · intro h1
      have h2 := h.choose_spec
      rw [Option.some_inj.1 h1] at h2
      exact hgc x.1 x.2.1 x.2.2 h2.symm
    · exact Option.some_ne_none _ |>.symm
  · have h : ∃ i, g x.1 i = g x.1 x.2.1 := ⟨_, rfl⟩
    rw [Set.mem_ofPred_eq, dite_eq_left h, not_not, hg x.1 h.choose_spec]

/-! ### The number of the realizable partitions -/

/-- The restrictions of the functions in `𝓖` to the set `T` are all functions on `T`. -/
def IsFullOn {β : Type*} (𝓖 : Finset (β → Fin r)) (T : Finset β) : Prop :=
  ∀ f : β → Fin r, ∃ g ∈ 𝓖, ∀ b ∈ T, g b = f b

open scoped Classical in
/-- **A Sauer–Shelah lemma for functions with `r` values.** A set `𝓖` of functions on `n` elements
has at most `∑_T (r - 1) ^ (n - |T|)` members, where the sum is over the sets `T` such that every
function on `T` is a restriction of a member of `𝓖`. For `r = 2` this is a lemma of A. Pajor. -/
theorem card_le_sum_full_restrictions {n : ℕ} (hr : 1 ≤ r) (𝓖 : Finset (Fin n → Fin r)) :
    #𝓖 ≤ ∑ T with IsFullOn 𝓖 T, (r - 1) ^ (n - #T) := by
  induction n with
  | zero =>
    rcases 𝓖.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact Nat.zero_le _
    · calc #𝓖 ≤ 1 := card_le_one_of_subsingleton 𝓖
        _ = (r - 1) ^ (0 - #(∅ : Finset (Fin 0))) := by simp
        _ ≤ _ := single_le_sum (f := fun T : Finset (Fin 0) => (r - 1) ^ (0 - #T))
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ ∅, fun _ => ⟨g, hg, by simp⟩⟩)
  | succ n ih =>
    -- the restrictions to the last `n` elements, and those with all `r` extensions
    let π : Finset (Fin n → Fin r) := 𝓖.image Fin.tail
    let 𝓖₁ : Finset (Fin n → Fin r) := {h | ∀ a, Fin.cons a h ∈ 𝓖}
    have h𝓖₁ : 𝓖₁ ⊆ π := fun h hh =>
      mem_image.2 ⟨Fin.cons ⟨0, hr⟩ h, (mem_filter.1 hh).2 _, Fin.tail_cons _ _⟩
    have h1 : #𝓖 ≤ #π * (r - 1) + #𝓖₁ := by
      rw [card_eq_sum_card_image Fin.tail 𝓖]
      calc ∑ h ∈ π, #{g ∈ 𝓖 | Fin.tail g = h}
          ≤ ∑ h ∈ π, ((r - 1) + if h ∈ 𝓖₁ then 1 else 0) := sum_le_sum fun h _ => by
            have h2 : #{g ∈ 𝓖 | Fin.tail g = h} ≤ #{a : Fin r | Fin.cons a h ∈ 𝓖} := by
              refine card_le_card_of_injOn (fun g => g 0) (fun g hg => ?_) fun g hg g' hg' h0 => ?_
              · obtain ⟨hg, rfl⟩ := mem_filter.1 hg
                refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
                rwa [Fin.cons_self_tail]
              · rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail g', (mem_filter.1 hg).2,
                  (mem_filter.1 hg').2]
                exact congrArg (fun a => (Fin.cons a h : Fin (n + 1) → Fin r)) h0
            refine h2.trans ?_
            split_ifs with hh
            · exact (card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
            · obtain ⟨a, ha⟩ : ∃ a, Fin.cons a h ∉ 𝓖 := by simpa [𝓖₁] using hh
              have h3 : #{a : Fin r | Fin.cons a h ∈ 𝓖} < #(univ : Finset (Fin r)) :=
                card_lt_card (filter_ssubset.2 ⟨a, mem_univ a, ha⟩)
              rw [card_univ, Fintype.card_fin] at h3
              omega
        _ = #π * (r - 1) + #𝓖₁ := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, inter_eq_right.2 h𝓖₁,
              sum_const, smul_eq_mul, mul_one]
    let 𝒜 : Finset (Finset (Fin n)) := {T | IsFullOn π T}
    let ℬ : Finset (Finset (Fin n)) := {T | IsFullOn 𝓖₁ T}
    let e : Finset (Fin n) → Finset (Fin (n + 1)) := fun T => T.map (Fin.succEmb n)
    have he0 : ∀ T, 0 ∉ e T := fun T h => by
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
      exact Fin.succ_ne_zero b hb
    have heinj : Function.Injective e := map_injective _
    have hinj : Function.Injective fun T => insert 0 (e T) := fun T T' h => heinj (by
      rw [← erase_insert (he0 T), ← erase_insert (he0 T')]
      exact congrArg (erase · 0) h)
    have h2 : 𝒜.image e ∪ ℬ.image (fun T => insert 0 (e T)) ⊆ univ.filter (IsFullOn 𝓖) := by
      refine union_subset (image_subset_iff.2 fun T hT => ?_) (image_subset_iff.2 fun T hT => ?_)
      · refine mem_filter.2 ⟨mem_univ _, fun f => ?_⟩
        obtain ⟨_, hh, hf⟩ := (mem_filter.1 hT).2 (Fin.tail f)
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hh
        refine ⟨g, hg, fun b hb => ?_⟩
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
        exact hf b' hb'
      · refine mem_filter.2 ⟨mem_univ _, fun f => ?_⟩
        obtain ⟨h, hh, hf⟩ := (mem_filter.1 hT).2 (Fin.tail f)
        refine ⟨Fin.cons (f 0) h, (mem_filter.1 hh).2 _, fun b hb => ?_⟩
        rcases mem_insert.1 hb with rfl | hb
        · rfl
        · obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
          exact hf b' hb'
    have h3 : Disjoint (𝒜.image e) (ℬ.image fun T => insert 0 (e T)) := by
      refine disjoint_left.2 fun U hU hU' => ?_
      obtain ⟨T, -, rfl⟩ := mem_image.1 hU
      obtain ⟨T', -, h⟩ := mem_image.1 hU'
      exact he0 T (h ▸ mem_insert_self 0 _)
    refine h1.trans (le_trans ?_ (sum_le_sum_of_subset h2))
    rw [sum_union h3, sum_image heinj.injOn, sum_image hinj.injOn]
    refine Nat.add_le_add ?_ ?_
    · refine (Nat.mul_le_mul_right _ (ih π)).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun T _ => ?_
      have h4 : #T ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
      rw [card_map, ← pow_succ, Nat.sub_add_comm h4]
    · refine (ih 𝓖₁).trans_eq (sum_congr rfl fun T _ => ?_)
      rw [card_insert_of_notMem (he0 T), card_map, Nat.add_sub_add_right]

open scoped Classical in
/-- **The number of the realizable partitions.** If no `r`-shattered set has more than `t` elements,
then at most `∑_{i ≤ t} C(m, i) (r - 1) ^ (m - i)` partitions of a set of `m` elements into `r`
parts are realizable. This is Lemma 2.8 of N. Alon, S. Smorodinsky, *Extended VC-dimension, and
Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777. The partitions are
given by functions on the set. -/
theorem card_realizable_le {t : ℕ} (hr : 1 ≤ r)
    (h : ∀ T : Finset X, IsPartitionShattered r 𝓕 T → #T ≤ t) (S : Finset X) :
    #{c : S → Fin r | ∃ c' : X → Fin r, IsRealizable 𝓕 S c' ∧ ∀ x : S, c' x = c x} ≤
      ∑ i ∈ range (t + 1), (#S).choose i * (r - 1) ^ (#S - i) := by
  let R : Finset (S → Fin r) := {c | ∃ c' : X → Fin r, IsRealizable 𝓕 S c' ∧ ∀ x : S, c' x = c x}
  let q := S.equivFin
  let 𝓖 : Finset (Fin #S → Fin r) := R.image fun c => c ∘ q.symm
  have h1 : #𝓖 = #R := card_image_of_injective _ q.symm.surjective.injective_comp_right
  have h2 : ∀ T, IsFullOn 𝓖 T → #T ≤ t := by
    intro T hT
    let j : Fin #S ↪ X := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
    rw [← card_map j]
    refine h _ fun c => ?_
    obtain ⟨_, hg, hgc⟩ := hT (c ∘ j)
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.1 hg
    obtain ⟨c', ⟨e, he, he1, he2⟩, hc'⟩ := (mem_filter.1 hc₀).2
    refine ⟨e, he, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
      have h3 := he1 (j b) (q.symm b).2
      have h4 : c' (j b) = c (j b) := (hc' (q.symm b)).trans (hgc b hb)
      rwa [h4] at h3
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hx
      exact he2 _ (q.symm b).2
  change #R ≤ _
  rw [← h1]
  refine (card_le_sum_full_restrictions hr 𝓖).trans ?_
  calc ∑ T with IsFullOn 𝓖 T, (r - 1) ^ (#S - #T)
      ≤ ∑ T : Finset (Fin #S) with #T ≤ t, (r - 1) ^ (#S - #T) :=
        sum_le_sum_of_subset fun T hT => mem_filter.2 ⟨mem_univ T, h2 T (mem_filter.1 hT).2⟩
    _ = ∑ i ∈ range (t + 1), ∑ T ∈ {T : Finset (Fin #S) | #T ≤ t} with #T = i,
          (r - 1) ^ (#S - #T) :=
        (sum_fiberwise_of_maps_to (fun T hT =>
          mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hT).2)) _).symm
    _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        rw [← Fintype.card_fin #S, ← card_univ, ← card_powersetCard, card_univ, Fintype.card_fin]
        exact card_le_card fun T hT =>
          mem_powersetCard.2 ⟨subset_univ T, (mem_filter.1 hT).2⟩

end TopComb.VCDimension
