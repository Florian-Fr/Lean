module

public import TopComb.KSets.GenericExtensions
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The largest numbers of k-facets and of halving facets

`TopComb.KSets.maxKFacets d n k` is the largest number of `k`-facets, and
`TopComb.KSets.maxHalvingFacets d n` the largest number of halving facets, of `n` points in general
position in `ℝ^d`. If `n - d = 2 k`, then every halving facet is a `k`-facet with both orientations,
so the first number is twice the second one. In general the number of `k`-facets of `n` points is at
most twice the number of halving facets of suitable `2 n + d` points: a direction divides the
`k`-facets into those whose positive side is above the hyperplane and those whose positive side is
below. For the facets of the first kind `n - k` points are added far above all their hyperplanes and
`k + d` points far below.

## Main results

* `TopComb.KSets.ncard_kFacets_le_maxKFacets`, `TopComb.KSets.exists_ncard_kFacets_eq`: the maximum
  is attained, for every index type with `n` elements.
* `TopComb.KSets.two_mul_maxHalvingFacets`: `maxKFacets d (2 k + d) k = 2 maxHalvingFacets d
  (2 k + d)`.
* `TopComb.KSets.maxKFacets_symm`: `k` can be replaced by `n - d - k`.
* `TopComb.KSets.maxKFacets_le_two_mul`: **`maxKFacets d n k ≤ 2 maxHalvingFacets d (2 n + d)`**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1 and Exercise 11.1.1.
-/

@[expose] public section

open Module Finset EuclideanSpace

namespace TopComb.KSets

variable {ι : Type*} {d n k : ℕ}

/-! ### Definitions -/

/-- **The largest number of `k`-facets** of `n` points in general position in `ℝ^d`. -/
noncomputable def maxKFacets (d n k : ℕ) : ℕ :=
  sSup {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p ∧ (kFacets p k).ncard = m}

/-- **The largest number of halving facets** of `n` points in general position in `ℝ^d`. -/
noncomputable def maxHalvingFacets (d n : ℕ) : ℕ :=
  sSup {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p ∧
    (halvingFacets p).ncard = m}

private theorem exists_inGeneralPosition (d n : ℕ) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p :=
  (dense_inGeneralPosition (Fin n) d).nonempty

private theorem bddAbove_kFacets : BddAbove {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (kFacets p k).ncard = m} :=
  ⟨2 * n.choose d, by
    rintro _ ⟨p, hp, rfl⟩
    simpa using ncard_kFacets_le hp k⟩

private theorem bddAbove_halvingFacets : BddAbove {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (halvingFacets p).ncard = m} :=
  ⟨Nat.card (Finset (Fin n)), by
    rintro _ ⟨p, hp, rfl⟩
    exact Set.ncard_le_card _⟩

theorem ncard_kFacets_le_maxKFacets [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (k : ℕ) : (kFacets p k).ncard ≤ maxKFacets d (Nat.card ι) k := by
  let e := Finite.equivFin ι
  rw [← ncard_kFacets_comp_equiv e.symm p k]
  exact le_csSup bddAbove_kFacets ⟨_, hp.comp_injective e.symm.injective, rfl⟩

theorem ncard_halvingFacets_le_maxHalvingFacets [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) : (halvingFacets p).ncard ≤ maxHalvingFacets d (Nat.card ι) := by
  let e := Finite.equivFin ι
  rw [← ncard_halvingFacets_comp_equiv e.symm p]
  exact le_csSup bddAbove_halvingFacets ⟨_, hp.comp_injective e.symm.injective, rfl⟩

/-- The largest number of `k`-facets is attained. -/
theorem exists_ncard_kFacets_eq (d n k : ℕ) : ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (kFacets p k).ncard = maxKFacets d n k := by
  obtain ⟨p, hp⟩ := exists_inGeneralPosition d n
  exact Nat.sSup_mem (s := {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (kFacets p k).ncard = m}) ⟨_, p, hp, rfl⟩ bddAbove_kFacets

/-- The largest number of halving facets is attained. -/
theorem exists_ncard_halvingFacets_eq (d n : ℕ) : ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (halvingFacets p).ncard = maxHalvingFacets d n := by
  obtain ⟨p, hp⟩ := exists_inGeneralPosition d n
  exact Nat.sSup_mem (s := {m | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p ∧ (halvingFacets p).ncard = m}) ⟨_, p, hp, rfl⟩ bddAbove_halvingFacets

theorem maxKFacets_le {m : ℕ} (h : ∀ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p →
    (kFacets p k).ncard ≤ m) : maxKFacets d n k ≤ m := by
  obtain ⟨p, hp, h1⟩ := exists_ncard_kFacets_eq d n k
  exact h1 ▸ h p hp

theorem maxHalvingFacets_le {m : ℕ} (h : ∀ p : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition p → (halvingFacets p).ncard ≤ m) : maxHalvingFacets d n ≤ m := by
  obtain ⟨p, hp, h1⟩ := exists_ncard_halvingFacets_eq d n
  exact h1 ▸ h p hp

/-! ### Elementary properties -/

/-- **Halving facets have two orientations**: for `n = 2 k + d` the largest number of `k`-facets is
twice the largest number of halving facets. -/
theorem two_mul_maxHalvingFacets (d k : ℕ) :
    2 * maxHalvingFacets d (2 * k + d) = maxKFacets d (2 * k + d) k := by
  refine le_antisymm ?_ (maxKFacets_le fun p hp => ?_)
  · obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq d (2 * k + d)
    rw [← h, two_mul_ncard_halvingFacets hp (Nat.card_fin _)]
    simpa using ncard_kFacets_le_maxKFacets hp k
  · rw [← two_mul_ncard_halvingFacets hp (Nat.card_fin _)]
    simpa using ncard_halvingFacets_le_maxHalvingFacets hp

/-- There are halving facets only if `n - d` is even and nonnegative. -/
theorem maxHalvingFacets_eq_zero (h : ∀ k, n ≠ 2 * k + d) : maxHalvingFacets d n = 0 := by
  refine Nat.le_zero.1 (maxHalvingFacets_le fun p hp => ?_)
  refine ((Set.ncard_eq_zero (Set.toFinite _)).2
    (Set.eq_empty_iff_forall_notMem.2 fun T hT => ?_)).le
  obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets hp hT
  exact h k (by simpa using hk)

/-- **The symmetry** between `k` and `n - d - k`. -/
theorem maxKFacets_symm (hk : k + d ≤ n) : maxKFacets d n (n - d - k) = maxKFacets d n k := by
  have key : ∀ k, k + d ≤ n → maxKFacets d n (n - d - k) ≤ maxKFacets d n k := fun k hk =>
    maxKFacets_le fun p hp => by
      have h1 := ncard_kFacets_symm hp (k := k) (by simpa using hk)
      rw [Nat.card_fin] at h1
      rw [h1]
      simpa using ncard_kFacets_le_maxKFacets hp k
  refine le_antisymm (key k hk) ?_
  have h := key (n - d - k) (by omega)
  rwa [show n - d - (n - d - k) = k by omega] at h

theorem maxKFacets_eq_zero (hk : n < k + d) : maxKFacets d n k = 0 :=
  Nat.le_zero.1 (maxKFacets_le fun p hp => by
    rw [kFacets_eq_empty hp (by simpa using hk), Set.ncard_empty])

/-! ### Reduction to halving facets -/

/-- Let `u` be a direction, and let `f T` be the hyperplanes through the sets `T` of `d` points, all
increasing in the direction `u`. The number of the hyperplanes with exactly `k` points above is at
most the largest number of halving facets of `2 n + d` points. -/
private theorem ncard_above_le [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {f : Finset ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {u : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ T, #T = d → 0 < (f T).linear u ∧ ∀ i ∈ T, f T (p i) = 0) (k : ℕ) :
    {T | #T = d ∧ {i | 0 < f T (p i)}.ncard = k}.ncard ≤
      maxHalvingFacets d (2 * Nat.card ι + d) := by
  have := Fintype.ofFinite ι
  set A : Set (Finset ι) := {T | #T = d ∧ {i | 0 < f T (p i)}.ncard = k} with hA
  have hf0 : ∀ T, #T = d → (f T).linear ≠ 0 := fun T hT h0 => by
    have := (hf T hT).1
    rw [h0, LinearMap.zero_apply] at this
    exact lt_irrefl _ this
  rcases A.eq_empty_or_nonempty with h0 | ⟨T₀, hT₀⟩
  · rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  have hk : k + d ≤ Nat.card ι := by
    have := ncard_pos_add_ncard_neg hp hT₀.1 (hf0 _ hT₀.1) (hf _ hT₀.1).2
    have := hT₀.2
    omega
  -- the regions above and below all hyperplanes
  let U : Bool → Set (EuclideanSpace ℝ (Fin d)) := fun b =>
    if b then ⋂ T ∈ {T : Finset ι | #T = d}, {x | 0 < f T x}
      else ⋂ T ∈ {T : Finset ι | #T = d}, {x | f T x < 0}
  have hcont : ∀ T, Continuous (f T) := fun T => (f T).continuous_of_finiteDimensional
  have hU : ∀ b, IsOpen (U b) := fun b => by
    cases b
    · exact Set.Finite.isOpen_biInter (Set.toFinite _) fun T _ => isOpen_Iio.preimage (hcont T)
    · exact Set.Finite.isOpen_biInter (Set.toFinite _) fun T _ => isOpen_Ioi.preimage (hcont T)
  have hval : ∀ T (t : ℝ), f T (t • u) = f T 0 + t * (f T).linear u := fun T t => by
    have := (f T).linear_apply_vsub (t • u) 0
    simp only [vsub_eq_sub, sub_zero, map_smul, smul_eq_mul] at this
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ T, |f T 0| / (f T).linear u < M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun T => |f T 0| / (f T).linear u).bddAbove
    exact ⟨M + 1, fun T => (hM ⟨T, rfl⟩).trans_lt (lt_add_one M)⟩
  have hne : ∀ b, (U b).Nonempty := fun b => by
    cases b
    · refine ⟨(-M) • u, Set.mem_iInter₂.2 fun T hT => ?_⟩
      have h1 := (div_lt_iff₀ (hf T hT).1).1 (hM T)
      change f T _ < 0
      rw [hval]
      linarith [le_abs_self (f T 0)]
    · refine ⟨M • u, Set.mem_iInter₂.2 fun T hT => ?_⟩
      have h1 := (div_lt_iff₀ (hf T hT).1).1 (hM T)
      change 0 < f T _
      rw [hval]
      linarith [neg_abs_le (f T 0)]
  -- `n - k` points above and `k + d` points below
  obtain ⟨q, hq, hr⟩ := exists_extension hp (κ := Fin (Nat.card ι - k) ⊕ Fin (k + d))
    (U := Sum.elim (fun _ => U true) fun _ => U false)
    (by rintro (j | j); exacts [hU _, hU _]) (by rintro (j | j); exacts [hne _, hne _])
  have hcard : Nat.card (ι ⊕ (Fin (Nat.card ι - k) ⊕ Fin (k + d))) = 2 * Nat.card ι + d := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    omega
  have hqt : ∀ j T, #T = d → 0 < f T (q (.inl j)) := fun j T hT =>
    Set.mem_iInter₂.1 (hq (.inl j)) T hT
  have hqf : ∀ j T, #T = d → f T (q (.inr j)) < 0 := fun j T hT =>
    Set.mem_iInter₂.1 (hq (.inr j)) T hT
  have h1 := ncard_halvingFacets_le_maxHalvingFacets hr
  rw [hcard] at h1
  refine (Set.ncard_le_ncard_of_injOn (fun T => T.map Function.Embedding.inl) (fun T hT => ?_)
    (fun S _ T _ h => map_injective _ h) (Set.toFinite _)).trans h1
  obtain ⟨hT, h2⟩ := hT
  have hv : ∀ i ∈ T.map (Function.Embedding.inl (β := Fin (Nat.card ι - k) ⊕ Fin (k + d))),
      f T (Sum.elim p q i) = 0 := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact (hf T hT).2 j hj
  have h3 := ncard_pos_add_ncard_neg hr ((card_map _).trans hT) (hf0 T hT) hv
  rw [hcard] at h3
  have h4 : {i | 0 < f T (Sum.elim p q i)} =
      Sum.inl '' {i | 0 < f T (p i)} ∪ Sum.inr '' (Sum.inl '' Set.univ) := by
    ext i
    rcases i with i | i | i
    · simp
    · simp [hqt i T hT]
    · simp [(hqf i T hT).le]
  have h5 : {i | 0 < f T (Sum.elim p q i)}.ncard = Nat.card ι := by
    rw [h4, Set.ncard_union_eq (Set.disjoint_left.2 (by rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩; simp at h))
      (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Sum.inl_injective, h2, Set.ncard_univ, Nat.card_fin]
    omega
  exact ⟨(card_map _).trans (hT.trans finrank_euclideanSpace_fin.symm), f T, hf0 T hT, hv, by
    omega⟩

/-- For `n` points in general position the number of `k`-facets is at most twice the largest number
of halving facets of `2 n + d` points. -/
theorem ncard_kFacets_le_two_mul [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ 2 * maxHalvingFacets d (2 * Nat.card ι + d) := by
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl]
    simp
  choose! g hg using fun (T : Finset ι) (hT : #T = d) => exists_sideForm hd hp hT
  obtain ⟨u, hu⟩ : ∃ u, ∀ T : {T : Finset ι // #T = d}, (g T.1).linear u ≠ 0 :=
    Module.Dual.exists_forall_ne_zero_of_forall_exists (fun T : {T : Finset ι // #T = d} =>
      (g T.1).linear) fun T => by
        by_contra! h1
        exact (hg T.1 T.2).1 (LinearMap.ext h1)
  -- the forms are chosen to be increasing in the direction `u`
  let f : Finset ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := fun T => (g T).linear u • g T
  have hf : ∀ T, #T = d → 0 < (f T).linear u ∧ ∀ i ∈ T, f T (p i) = 0 := fun T hT => by
    refine ⟨mul_self_pos.2 (hu ⟨T, hT⟩), fun i hi => ?_⟩
    change _ * g T (p i) = 0
    rw [(hg T hT).2 i hi, mul_zero]
  have hf' : ∀ T, #T = d → 0 < (-f T).linear (-u) ∧ ∀ i ∈ T, (-f T) (p i) = 0 := fun T hT => by
    refine ⟨by simpa using (hf T hT).1, fun i hi => ?_⟩
    rw [neg_apply, (hf T hT).2 i hi, neg_zero]
  have hf0 : ∀ T, #T = d → (f T).linear ≠ 0 := fun T hT h0 => by
    have := (hf T hT).1
    rw [h0, LinearMap.zero_apply] at this
    exact lt_irrefl _ this
  have h1 := ncard_above_le hp hf k
  have h2 := ncard_above_le hp (f := fun T => -f T) hf' k
  have h3 : kFacets p k ⊆ (fun T => (T, {x | 0 < f T x})) ''
      {T | #T = d ∧ {i | 0 < f T (p i)}.ncard = k} ∪ (fun T => (T, {x | f T x < 0})) ''
        {T | #T = d ∧ {i | 0 < (-f T) (p i)}.ncard = k} := by
    rintro ⟨T, H⟩ hF
    have hT : #T = d := card_of_mem_kFacets hF
    rcases (mem_kFacets_iff hp hT (hf0 T hT) (hf T hT).2).1 hF with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨T, ⟨hT, h⟩, rfl⟩
    · refine .inr ⟨T, ⟨hT, ?_⟩, rfl⟩
      simpa using h
  have h4 := (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h5 := h4.trans (Nat.add_le_add (Set.ncard_image_le (Set.toFinite _))
    (Set.ncard_image_le (Set.toFinite _)))
  omega

/-- **Reduction to halving facets**: the largest number of `k`-facets of `n` points is at most twice
the largest number of halving facets of `2 n + d` points, for all `k`. -/
theorem maxKFacets_le_two_mul (d n k : ℕ) :
    maxKFacets d n k ≤ 2 * maxHalvingFacets d (2 * n + d) :=
  maxKFacets_le fun p hp => by simpa using ncard_kFacets_le_two_mul hp k

end TopComb.KSets
