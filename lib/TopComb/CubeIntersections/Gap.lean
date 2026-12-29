module

public import TopComb.CubeIntersections.Constructions
public import TopComb.CubeIntersections.Isometries

/-!
# The second largest intersection of a subspace with the cube

A `k`-dimensional affine subspace of `ℝ^n` contains at most `2^k` vertices of the cube `{0, 1}^n`,
and if it contains fewer, then it contains at most `2^k - 2^(k - 2)` of them. If the subspace is the
graph of a linear isometry or contraction `ℝ^k → ℝ^(n - k)`, it contains `2^k` or at most
`2^(k - 1)` vertices. Both bounds are attained, so they are the second largest numbers of vertices.

Let `f_i` be the images of the unit vectors under the linear map `L`, and call a set `s` of
coordinates good if `∑ i ∈ s, f_i` is a vertex. If all sets with one or two elements are good, then
all sets are good. If there are two coordinates `i ≠ j` such that for every set `u` avoiding both,
one of `u`, `u ∪ {i}`, `u ∪ {j}`, `u ∪ {i, j}` is not good, then `2^(k - 2)` sets are not good.

## Main results

* `TopComb.CubeIntersections.isGreatest_subspaceSizes_sdiff`,
  `TopComb.CubeIntersections.isGreatest_iUnion_subspaceSizes_sdiff`: the second largest element of
  `H(n, k)`, `n > k`, and of `H(∞, k)` is `2^k - 2^(k - 2)` for `k ≥ 2`.
* `TopComb.CubeIntersections.isGreatest_contractionSizes_sdiff`,
  `TopComb.CubeIntersections.isGreatest_isometrySizes_sdiff` and the corresponding statements for
  the unions: the second largest element of `H̃(n, k)`, `n > k`, and of `Ĥ(n, k)`, `n ≥ 2k`, is
  `2^(k - 1)` for `k ≥ 1`.

## References

* N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
  J. Combin. Theory Ser. A 164 (2019), 60–71, arXiv:1712.01763
-/

@[expose] public section

open Finset Module

namespace TopComb.CubeIntersections

variable {ι κ : Type*} [Fintype ι]

theorem cubeCount_le (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : cubeCount L ≤ 2 ^ Fintype.card ι := by
  classical
  rw [cubeCount_eq_card, ← Fintype.card_finset]
  exact card_le_univ _

/-- If a family of subsets contains more than half of all subsets, then it contains `s` and
`s ∪ {i}` for some `s` with `i ∉ s`. -/
private theorem exists_mem_insert_mem [DecidableEq ι] {G : Finset (Finset ι)}
    (h : 2 ^ (Fintype.card ι - 1) < #G) (i : ι) : ∃ s, i ∉ s ∧ s ∈ G ∧ insert i s ∈ G := by
  have hc : #(univ.erase i).powerset < #G := by
    rwa [card_powerset, card_erase_of_mem (mem_univ i), card_univ]
  obtain ⟨s, hs, t, ht, hst, h1⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun s ↦ s.erase i) fun s _ ↦ mem_powerset.2 (erase_subset_erase i (subset_univ s))
  have h2 : ∀ {s t : Finset ι}, s ∈ G → t ∈ G → s.erase i = t.erase i → i ∈ s → i ∉ t →
      ∃ s, i ∉ s ∧ s ∈ G ∧ insert i s ∈ G := fun hs ht h1 his hit ↦
    ⟨_, hit, ht, by rwa [← erase_eq_of_notMem hit, ← h1, insert_erase his]⟩
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t
  · exact absurd (by rw [← insert_erase his, h1, insert_erase hit]) hst
  · exact h2 hs ht h1 his hit
  · exact h2 ht hs h1.symm hit his
  · exact absurd (by rwa [erase_eq_of_notMem his, erase_eq_of_notMem hit] at h1) hst

/-- If every coset of the subsets of `d` contains a set outside of `G`, then at least
`2 ^ (|ι| - |d|)` sets are not in `G`. -/
private theorem card_add_le [DecidableEq ι] {G : Finset (Finset ι)} (d : Finset ι)
    (h : ∀ u, Disjoint u d → ∃ s ∉ G, s \ d = u) :
    #G + 2 ^ (Fintype.card ι - #d) ≤ 2 ^ Fintype.card ι := by
  have h1 : #dᶜ.powerset ≤ #Gᶜ := card_le_card_of_surjOn (· \ d) fun u hu ↦ by
    obtain ⟨s, hs, rfl⟩ := h u (subset_compl_iff_disjoint_right.1 (mem_powerset.1 hu))
    exact ⟨s, by simpa using hs, rfl⟩
  rw [card_powerset, card_compl] at h1
  have := card_add_card_compl G
  rw [Fintype.card_finset] at this
  omega

/-- If the unit vectors are mapped to vertices with disjoint supports, then all vertices are mapped
to vertices. -/
private theorem cubeCount_eq_of_forall (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) [DecidableEq ι]
    (h1 : ∀ i j, L (Pi.single i 1) j = 0 ∨ L (Pi.single i 1) j = 1)
    (h2 : ∀ i i' j, i ≠ i' → L (Pi.single i 1) j = 0 ∨ L (Pi.single i' 1) j = 0) :
    cubeCount L = 2 ^ Fintype.card ι := by
  classical
  rw [cubeCount_eq_card, ← Fintype.card_finset, ← card_univ, filter_eq_self.2]
  intro s _ j
  by_cases h : ∃ i ∈ s, L (Pi.single i 1) j = 1
  · obtain ⟨i, hi, h⟩ := h
    right
    rw [sum_eq_single_of_mem i hi fun i' _ hne ↦ (h2 i' i j hne).resolve_right (by simp [h]), h]
  · push Not at h
    exact .inl (sum_eq_zero fun i hi ↦ (h1 i j).resolve_right (h i hi))

/-- **The bound for linear maps.** A linear map `ℝ^k → ℝ^m` that does not map all vertices of the
cube to vertices maps at most `2^k - 2^(k - 2)` vertices to vertices. Theorem 3.1 of
arXiv:1712.01763. -/
theorem cubeCount_eq_or_le (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (hι : 2 ≤ Fintype.card ι) :
    cubeCount L = 2 ^ Fintype.card ι ∨
      cubeCount L ≤ 2 ^ Fintype.card ι - 2 ^ (Fintype.card ι - 2) := by
  classical
  let f (i : ι) (j : κ) : ℝ := L (Pi.single i 1) j
  let G : Finset (Finset ι) := {s | ∀ j, ∑ i ∈ s, f i j = 0 ∨ ∑ i ∈ s, f i j = 1}
  have hG : cubeCount L = #G := cubeCount_eq_card L
  have hmem {s : Finset ι} : s ∈ G ↔ ∀ j, ∑ i ∈ s, f i j = 0 ∨ ∑ i ∈ s, f i j = 1 :=
    mem_filter_univ _
  -- it is enough to find two coordinates and a set that is not good in every coset
  have key {a b : ι} (hab : a ≠ b)
      (h : ∀ u : Finset ι, a ∉ u → b ∉ u → ∃ s ∉ G, s \ {a, b} = u) :
      cubeCount L ≤ 2 ^ Fintype.card ι - 2 ^ (Fintype.card ι - 2) := by
    have := card_add_le (G := G) {a, b} fun u hu ↦ by
      rw [disjoint_insert_right, disjoint_singleton_right] at hu
      exact h u hu.1 hu.2
    rw [card_pair hab] at this
    omega
  by_cases h1 : ∀ i j, f i j = 0 ∨ f i j = 1
  · by_cases h2 : ∀ a b j, a ≠ b → f a j = 0 ∨ f b j = 0
    · exact .inl (cubeCount_eq_of_forall L h1 h2)
    · push Not at h2
      obtain ⟨a, b, j, hab, ha, hb⟩ := h2
      refine .inr (key hab fun u hau hbu ↦ ⟨insert a (insert b u), fun h ↦ ?_, by grind⟩)
      have h3 : 0 ≤ ∑ i ∈ u, f i j := sum_nonneg fun i _ ↦ by rcases h1 i j with h | h <;> simp [h]
      have h4 := hmem.1 h j
      rw [sum_insert (by simp [hab, hau]), sum_insert hbu, (h1 a j).resolve_left ha,
        (h1 b j).resolve_left hb] at h4
      grind
  · push Not at h1
    obtain ⟨a, j₀, ha⟩ := h1
    right
    by_cases hc : #G ≤ 2 ^ (Fintype.card ι - 1)
    · obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le' hι
      rw [hc'] at hc ⊢
      rw [hG]
      simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega, pow_succ] at hc ⊢
      omega
    · obtain ⟨v, hav, hv, hv'⟩ := exists_mem_insert_mem (not_le.1 hc) a
      have h3 := hmem.1 hv j₀
      have h4 := hmem.1 hv' j₀
      rw [sum_insert hav] at h4
      have h5 : f a j₀ = -1 ∧ ∑ i ∈ v, f i j₀ = 1 := by grind
      obtain ⟨b, hb, hb'⟩ := exists_lt_of_sum_lt (s := v) (f := fun _ ↦ (0 : ℝ))
        (g := fun i ↦ f i j₀) (by simp [h5.2])
      have hab : a ≠ b := fun h ↦ hav (h ▸ hb)
      refine key hab fun u hau hbu ↦ ?_
      by_contra! h
      have h6 := hmem.1 (not_not.1 fun h' ↦ h _ h' (by grind : insert a u \ {a, b} = u)) j₀
      have h7 := hmem.1 (not_not.1 fun h' ↦ h _ h' (by grind : insert b u \ {a, b} = u)) j₀
      rw [sum_insert hau, h5.1] at h6
      rw [sum_insert hbu] at h7
      grind

/-- **The bound for contractions.** A linear contraction `ℝ^k → ℝ^m` that does not map all vertices
of the cube to vertices maps at most `2^(k - 1)` vertices to vertices. Theorem 4.1 of
arXiv:1712.01763. -/
theorem IsContracting.cubeCount_eq_or_le [Fintype κ] {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)}
    (hL : IsContracting L) :
    cubeCount L = 2 ^ Fintype.card ι ∨ cubeCount L ≤ 2 ^ (Fintype.card ι - 1) := by
  classical
  let f (i : ι) (j : κ) : ℝ := L (Pi.single i 1) j
  let G : Finset (Finset ι) := {s | ∀ j, ∑ i ∈ s, f i j = 0 ∨ ∑ i ∈ s, f i j = 1}
  have hG : cubeCount L = #G := cubeCount_eq_card L
  have hmem {s : Finset ι} : s ∈ G ↔ ∀ j, ∑ i ∈ s, f i j = 0 ∨ ∑ i ∈ s, f i j = 1 :=
    mem_filter_univ _
  rw [or_iff_not_imp_right, not_le, hG]
  intro hc
  have h1 (i : ι) (j : κ) : f i j = 0 ∨ f i j = 1 ∨ f i j = -1 := by
    obtain ⟨s, his, hs, hs'⟩ := exists_mem_insert_mem hc i
    have h3 := hmem.1 hs j
    have h4 := hmem.1 hs' j
    rw [sum_insert his] at h4
    grind
  -- the rows of the matrix of a contraction have at most one entry `± 1`
  have h2 (a b : ι) (j : κ) (hab : a ≠ b) : f a j = 0 ∨ f b j = 0 := by
    by_contra! h
    have h3 := (single_le_sum (f := fun j' ↦ L (Pi.single a (f a j) + Pi.single b (f b j)) j' ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans (hL _)
    have h4 (i : ι) (c : ℝ) : L (Pi.single i c) j = c * f i j := by
      rw [← mul_one c, ← smul_eq_mul, Pi.single_smul, map_smul]
      simp [f]
    have h5 : ∑ i, (Pi.single a (f a j) + Pi.single b (f b j) : ι → ℝ) i ^ 2 =
        f a j ^ 2 + f b j ^ 2 := by
      rw [← sum_subset (subset_univ {a, b}) (by simp +contextual),
        sum_pair hab]
      simp [hab, hab.symm]
    simp only [map_add, Pi.add_apply, h4] at h3
    simp only [Pi.add_apply] at h5
    rw [h5] at h3
    rcases (h1 a j).resolve_left h.1 with ha | ha <;> rcases (h1 b j).resolve_left h.2 with hb | hb
      <;> norm_num [ha, hb] at h3
  rw [← hG]
  refine cubeCount_eq_of_forall L (fun a j ↦ ?_) h2
  refine (h1 a j).imp_right fun h ↦ h.resolve_right fun ha ↦ ?_
  have := card_add_le (G := G) {a} fun u hu ↦ by
    rw [disjoint_singleton_right] at hu
    refine ⟨insert a u, fun h ↦ ?_, by grind⟩
    have h3 := hmem.1 h j
    rw [sum_insert hu, ha, sum_eq_zero fun b hb ↦ (h2 a b j (by grind)).resolve_left
      (by simp [ha])] at h3
    norm_num at h3
  have h6 : Fintype.card ι - 1 + 1 = Fintype.card ι :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [card_singleton, ← h6, pow_succ, h6] at this
  omega

/-! ### The second largest elements -/

variable {n k t : ℕ}

theorem le_two_pow_of_mem_subspaceSizes (h : t ∈ subspaceSizes n k) : t ≤ 2 ^ k := by
  obtain ⟨m, -, L, rfl⟩ := mem_subspaceSizes_iff_linearMap.1 h
  exact (cubeCount_le L).trans_eq (by simp)

theorem eq_or_le_of_mem_subspaceSizes (hk : 2 ≤ k) (h : t ∈ subspaceSizes n k) :
    t = 2 ^ k ∨ t ≤ 2 ^ k - 2 ^ (k - 2) := by
  obtain ⟨m, -, L, rfl⟩ := mem_subspaceSizes_iff_linearMap.1 h
  change cubeCount L = _ ∨ cubeCount L ≤ _
  simpa using cubeCount_eq_or_le L (by simpa)

theorem eq_or_le_of_mem_contractionSizes (h : t ∈ contractionSizes n k) :
    t = 2 ^ k ∨ t ≤ 2 ^ (k - 1) := by
  obtain ⟨m, -, L, hL, rfl⟩ := mem_contractionSizes_iff.1 h
  simpa using hL.cubeCount_eq_or_le

/-- `2^k - 2^(k - 2) ∈ H(n, k)` for `2 ≤ k < n`. -/
theorem two_pow_sub_two_pow_mem_subspaceSizes (hk : 2 ≤ k) (hn : k < n) :
    2 ^ k - 2 ^ (k - 2) ∈ subspaceSizes n k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := mul_mem_subspaceSizes (add_one_mem_subspaceSizes 2)
    (show 2 ^ a ∈ subspaceSizes a a from subspaceSizes_self a ▸ rfl)
  rw [show 2 ^ (2 + a) - 2 ^ (2 + a - 2) = (2 + 1) * 2 ^ a by
    rw [Nat.add_sub_cancel_left, pow_add]; omega]
  exact subspaceSizes_mono le_rfl (by omega) (.inr rfl) h1

/-- The largest element of `H(n, k)`, `n > k`, is `2^k`. -/
theorem isGreatest_subspaceSizes (hn : k < n) : IsGreatest (subspaceSizes n k) (2 ^ k) :=
  ⟨two_pow_mem_subspaceSizes le_rfl hn, fun _ ↦ le_two_pow_of_mem_subspaceSizes⟩

/-- **The second largest element of `H(n, k)`.** For `2 ≤ k < n`, the largest number of vertices of
the cube `{0, 1}^n` in an affine subspace of dimension `k` that is smaller than the maximum `2^k` is
`2^k - 2^(k - 2)`. Theorem 3.1 of arXiv:1712.01763. -/
theorem isGreatest_subspaceSizes_sdiff (hk : 2 ≤ k) (hn : k < n) :
    IsGreatest (subspaceSizes n k \ {2 ^ k}) (2 ^ k - 2 ^ (k - 2)) := by
  refine ⟨⟨two_pow_sub_two_pow_mem_subspaceSizes hk hn, ?_⟩,
    fun t ht ↦ (eq_or_le_of_mem_subspaceSizes hk ht.1).resolve_left ht.2⟩
  have h1 : 0 < 2 ^ (k - 2) := by positivity
  have h2 : 2 ^ (k - 2) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (k.sub_le 2)
  rw [Set.mem_singleton_iff]
  omega

private theorem mem_upperBounds_iUnion {S : ℕ → Set ℕ} {a b : ℕ} (h : ∀ n ≥ a, ∀ t ∈ S n, t ≤ b) :
    b ∈ upperBounds (⋃ n ≥ a, S n) := fun t ht ↦ by
  obtain ⟨n, hn, ht⟩ := Set.mem_iUnion₂.1 ht
  exact h n hn t ht

/-- The largest element of `H(∞, k) = ⋃ n ≥ k, H(n, k)` is `2^k`. -/
theorem isGreatest_iUnion_subspaceSizes (k : ℕ) :
    IsGreatest (⋃ n ≥ k, subspaceSizes n k) (2 ^ k) :=
  ⟨Set.mem_iUnion₂.2 ⟨_, k.le_succ, two_pow_mem_subspaceSizes le_rfl k.lt_succ_self⟩,
    mem_upperBounds_iUnion fun _ _ _ ↦ le_two_pow_of_mem_subspaceSizes⟩

/-- **The second largest element of `H(∞, k)`** is `2^k - 2^(k - 2)` for `k ≥ 2`. Theorem 3.1 of
arXiv:1712.01763. -/
theorem isGreatest_iUnion_subspaceSizes_sdiff (hk : 2 ≤ k) :
    IsGreatest ((⋃ n ≥ k, subspaceSizes n k) \ {2 ^ k}) (2 ^ k - 2 ^ (k - 2)) := by
  have h := (isGreatest_subspaceSizes_sdiff hk k.lt_succ_self).1
  refine ⟨⟨Set.mem_iUnion₂.2 ⟨_, k.le_succ, h.1⟩, h.2⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  obtain ⟨n, -, ht⟩ := Set.mem_iUnion₂.1 ht
  exact (eq_or_le_of_mem_subspaceSizes hk ht).resolve_left ht'

private theorem two_pow_sub_one_notMem (hk : 1 ≤ k) : 2 ^ (k - 1) ∉ ({2 ^ k} : Set ℕ) := fun h ↦ by
  have := Nat.pow_right_injective le_rfl h
  omega

/-- **The second largest element of `H̃(n, k)`.** For `1 ≤ k < n` it is `2^(k - 1)`, the largest
element being `2^k`. Theorem 4.1 of arXiv:1712.01763. -/
theorem isGreatest_contractionSizes_sdiff (hk : 1 ≤ k) (hn : k < n) :
    IsGreatest (contractionSizes n k) (2 ^ k) ∧
      IsGreatest (contractionSizes n k \ {2 ^ k}) (2 ^ (k - 1)) :=
  ⟨⟨two_pow_mem_contractionSizes le_rfl hn, fun _ h ↦
    le_two_pow_of_mem_subspaceSizes (contractionSizes_subset_subspaceSizes _ _ h)⟩,
    ⟨two_pow_mem_contractionSizes (k.sub_le 1) hn, two_pow_sub_one_notMem hk⟩,
    fun _ h ↦ (eq_or_le_of_mem_contractionSizes h.1).resolve_left h.2⟩

/-- **The second largest element of `Ĥ(n, k)`.** For `k ≥ 1` and `n ≥ 2k` it is `2^(k - 1)`, the
largest element being `2^k`. Theorem 4.1 of arXiv:1712.01763. -/
theorem isGreatest_isometrySizes_sdiff (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsGreatest (isometrySizes n k) (2 ^ k) ∧
      IsGreatest (isometrySizes n k \ {2 ^ k}) (2 ^ (k - 1)) := by
  have h := isometrySizes_subset_contractionSizes n k
  have h' := isGreatest_contractionSizes_sdiff hk (show k < n by omega)
  exact ⟨⟨two_pow_mem_isometrySizes le_rfl hn, fun _ ht ↦ h'.1.2 (h ht)⟩,
    ⟨two_pow_mem_isometrySizes (k.sub_le 1) hn, two_pow_sub_one_notMem hk⟩,
    fun _ ht ↦ h'.2.2 ⟨h ht.1, ht.2⟩⟩

/-- **The second largest element of `H̃(∞, k)`** is `2^(k - 1)` for `k ≥ 1`, the largest element
being `2^k`. Theorem 4.1 of arXiv:1712.01763. -/
theorem isGreatest_iUnion_contractionSizes_sdiff (hk : 1 ≤ k) :
    IsGreatest (⋃ n ≥ k, contractionSizes n k) (2 ^ k) ∧
      IsGreatest ((⋃ n ≥ k, contractionSizes n k) \ {2 ^ k}) (2 ^ (k - 1)) := by
  have h := isGreatest_contractionSizes_sdiff hk k.lt_succ_self
  have hsub := Set.subset_iUnion₂ (s := fun n (_ : n ≥ k) ↦ contractionSizes n k) _ k.le_succ
  refine ⟨⟨hsub h.1.1, mem_upperBounds_iUnion fun _ _ _ ht ↦
    le_two_pow_of_mem_subspaceSizes (contractionSizes_subset_subspaceSizes _ _ ht)⟩,
    ⟨hsub h.2.1.1, h.2.1.2⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  obtain ⟨n, -, ht⟩ := Set.mem_iUnion₂.1 ht
  exact (eq_or_le_of_mem_contractionSizes ht).resolve_left ht'

/-- **The second largest element of `Ĥ(∞, k) = ⋃ n ≥ 2k, Ĥ(n, k)`** is `2^(k - 1)` for `k ≥ 1`, the
largest element being `2^k`. Theorem 4.1 of arXiv:1712.01763. -/
theorem isGreatest_iUnion_isometrySizes_sdiff (hk : 1 ≤ k) :
    IsGreatest (⋃ n ≥ 2 * k, isometrySizes n k) (2 ^ k) ∧
      IsGreatest ((⋃ n ≥ 2 * k, isometrySizes n k) \ {2 ^ k}) (2 ^ (k - 1)) := by
  have h := isGreatest_isometrySizes_sdiff hk le_rfl
  have hsub := Set.subset_iUnion₂ (s := fun n (_ : n ≥ 2 * k) ↦ isometrySizes n k) _ le_rfl
  refine ⟨⟨hsub h.1.1, mem_upperBounds_iUnion fun _ hn _ ht ↦
    (isGreatest_isometrySizes_sdiff hk hn).1.2 ht⟩, ⟨hsub h.2.1.1, h.2.1.2⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  obtain ⟨n, hn, ht⟩ := Set.mem_iUnion₂.1 ht
  exact (isGreatest_isometrySizes_sdiff hk hn).2.2 ⟨ht, ht'⟩

/-! ### Small dimensions -/

private theorem pos_of_mem_iUnion (h : t ∈ ⋃ n ≥ k, subspaceSizes n k) : 0 < t := by
  obtain ⟨n, -, h⟩ := Set.mem_iUnion₂.1 h
  exact h.1

/-- `H(∞, 1) = {1, 2}`. Section 2 of arXiv:1712.01763. -/
theorem iUnion_subspaceSizes_one : ⋃ n ≥ 1, subspaceSizes n 1 = {1, 2} := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) ?_
  · have h1 := pos_of_mem_iUnion ht
    have h2 := (isGreatest_iUnion_subspaceSizes 1).2 ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro t (rfl | rfl) <;> exact Set.mem_iUnion₂.2 ⟨2, by simp, mem_subspaceSizes_of_le
      (by simp) (by simp) (by simp)⟩

/-- `H(∞, 2) = {1, 2, 3, 4}`. Section 2 of arXiv:1712.01763. -/
theorem iUnion_subspaceSizes_two : ⋃ n ≥ 2, subspaceSizes n 2 = {1, 2, 3, 4} := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) ?_
  · have h1 := pos_of_mem_iUnion ht
    have h2 := (isGreatest_iUnion_subspaceSizes 2).2 ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro t (rfl | rfl | rfl | rfl) <;> refine Set.mem_iUnion₂.2 ⟨3, by simp, ?_⟩
    iterate 3 exact mem_subspaceSizes_of_le (by simp) (by simp) (by simp)
    exact two_pow_mem_subspaceSizes (j := 2) le_rfl (by simp)

/-- `H(∞, 3) = {1, 2, 3, 4, 5, 6, 8}`. The inclusion of the right-hand side is in Section 2 of
arXiv:1712.01763, and `7` is excluded by its Theorem 3.1. -/
theorem iUnion_subspaceSizes_three : ⋃ n ≥ 3, subspaceSizes n 3 = {1, 2, 3, 4, 5, 6, 8} := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) ?_
  · have h1 := pos_of_mem_iUnion ht
    have h2 : t ≠ 8 → t ≤ 6 := fun h ↦
      (isGreatest_iUnion_subspaceSizes_sdiff (k := 3) (by simp)).2 ⟨ht, h⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine Set.mem_iUnion₂.2 ⟨5, by simp, ?_⟩
    iterate 4 exact mem_subspaceSizes_of_le (by simp) (by simp) (by simp)
    · exact two_pow_add_one_mem_subspaceSizes (k := 3) (by simp)
    · exact two_pow_sub_two_pow_mem_subspaceSizes (k := 3) (by simp) (by simp)
    · exact two_pow_mem_subspaceSizes (j := 3) le_rfl (by simp)

/-- `Ĥ(6, 3) = Ĥ(∞, 3) = H̃(∞, 3) = {1, 2, 3, 4, 8}`. Section 4 of arXiv:1712.01763. -/
theorem isometrySizes_six_three : isometrySizes 6 3 = {1, 2, 3, 4, 8} ∧
    ⋃ n ≥ 6, isometrySizes n 3 = {1, 2, 3, 4, 8} ∧
      ⋃ n ≥ 3, contractionSizes n 3 = {1, 2, 3, 4, 8} := by
  have h1 : ({1, 2, 3, 4, 8} : Set ℕ) ⊆ isometrySizes 6 3 := by
    rintro t (rfl | rfl | rfl | rfl | rfl)
    · exact two_pow_mem_isometrySizes (j := 0) (by simp) le_rfl
    · exact two_pow_mem_isometrySizes (j := 1) (by simp) le_rfl
    · exact three_mem_isometrySizes
    · exact two_pow_mem_isometrySizes (j := 2) (by simp) le_rfl
    · exact two_pow_mem_isometrySizes (j := 3) (by simp) le_rfl
  have h2 : isometrySizes 6 3 ⊆ ⋃ n ≥ 6, isometrySizes n 3 :=
    Set.subset_iUnion₂ (s := fun n (_ : n ≥ 6) ↦ isometrySizes n 3) 6 le_rfl
  have h3 : ⋃ n ≥ 6, isometrySizes n 3 ⊆ ⋃ n ≥ 3, contractionSizes n 3 :=
    Set.iUnion₂_subset fun n hn ↦ (isometrySizes_subset_contractionSizes n 3).trans
      (Set.subset_iUnion₂ (s := fun n (_ : n ≥ 3) ↦ contractionSizes n 3) n (by omega))
  have h4 : ⋃ n ≥ 3, contractionSizes n 3 ⊆ {1, 2, 3, 4, 8} := by
    refine Set.iUnion₂_subset fun n _ t ht ↦ ?_
    have h5 := (contractionSizes_subset_subspaceSizes _ _ ht).1
    have h6 := eq_or_le_of_mem_contractionSizes ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact ⟨((h2.trans h3).trans h4).antisymm h1, (h3.trans h4).antisymm (h1.trans h2),
    h4.antisymm ((h1.trans h2).trans h3)⟩

end TopComb.CubeIntersections
