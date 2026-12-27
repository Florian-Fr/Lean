module

public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.KSets.Basic

/-!
# Counting k-facets of points in general position

Let `n` points of `ℝ^d` be in general position, that is, any at most `d + 1` of them are affinely
independent. Then `d` of the points lie on exactly one hyperplane, which contains no other point,
and there are two orientations. So each of the `C(n, d)` sets of `d` points gives two facets, a
`k`-facet and an `(n - d - k)`-facet.

## Main results

* `TopComb.KSets.exists_sideForm`, `TopComb.KSets.apply_eq_zero_iff`: `d` points span a hyperplane
  `f = 0` that contains no other point. `TopComb.KSets.exists_eq_smul`: the form `f` is unique up to
  a factor.
* `TopComb.KSets.isSide_iff`, `TopComb.KSets.mem_kFacets_iff`: `d` points have exactly the sides
  `0 < f` and `f < 0`.
* `TopComb.KSets.sum_ncard_kFacets`: **the total number of `k`-facets**, for all `k`, is
  `2 C(n, d)`.
* `TopComb.KSets.mem_kFacets_swap`, `TopComb.KSets.ncard_kFacets_symm`: with the other orientation a
  `k`-facet is an `(n - d - k)`-facet.
* `TopComb.KSets.mem_halvingFacets_iff`, `TopComb.KSets.two_mul_ncard_halvingFacets`: each halving
  facet is a `k`-facet with both orientations, `n = 2 k + d`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module Finset

namespace TopComb.KSets

/-! ### Hyperplanes through d points in general position -/

section GeneralPosition

open EuclideanSpace

variable {ι : Type*} {d k : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} {T : Finset ι}
  {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}

/-- The points where an affine form vanishes. -/
private theorem affineSpan_le_of_forall {A : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ x ∈ A, f x = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ affineSpan ℝ A) : f x = 0 := by
  have h1 : affineSpan ℝ A ≤ (affineSpan ℝ {(0 : ℝ)}).comap f :=
    affineSpan_le.2 fun y hy => by simpa using hf y hy
  simpa using h1 hx

/-- An affine form that vanishes at `d + 1` of the points is zero. -/
private theorem linear_eq_zero_of_card (hp : InGeneralPosition p) (hT : #T = d + 1)
    (hf : ∀ i ∈ T, f (p i) = 0) : f.linear = 0 := by
  have h1 : affineSpan ℝ (Set.range fun i : T => p i) = ⊤ := by
    rw [(hp T hT.le).affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, hT,
      finrank_euclideanSpace_fin]
  have h2 : ∀ x, f x = 0 := fun x =>
    affineSpan_le_of_forall (A := Set.range fun i : T => p i) (by
      rintro _ ⟨i, rfl⟩
      exact hf i i.2) (h1 ▸ AffineSubspace.mem_top ℝ _ x)
  have h3 : f = 0 := AffineMap.ext h2
  rw [h3]
  rfl

/-- **Points in general position on a hyperplane**: a hyperplane that contains `d` of the points
contains no other point. -/
theorem apply_eq_zero_iff (hp : InGeneralPosition p) (hT : #T = d) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) {i : ι} : f (p i) = 0 ↔ i ∈ T := by
  classical
  refine ⟨fun hi => ?_, h i⟩
  by_contra hiT
  refine hf (linear_eq_zero_of_card (T := insert i T) hp ?_ ?_)
  · rw [card_insert_of_notMem hiT, hT]
  · simpa [hi] using h

/-- A hyperplane contains at most `d` points in general position. -/
theorem card_le_of_forall_apply_eq_zero (hp : InGeneralPosition p) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) : #T ≤ d := by
  by_contra! hT
  obtain ⟨S, hST, hS⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hT)
  exact hf (linear_eq_zero_of_card hp hS fun i hi => h i (hST hi))

/-- **`d` points in general position lie on a hyperplane.** The hyperplane contains no other point
of the family by `TopComb.KSets.apply_eq_zero_iff`. -/
theorem exists_sideForm (hd : 0 < d) (hp : InGeneralPosition p) (hT : #T = d) :
    ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ ∀ i ∈ T, f (p i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (hT.symm ▸ hd)
  have h1 := (hp T (by omega)).finrank_vectorSpan (n := d - 1) (by rw [Fintype.card_coe]; omega)
  have h2 : vectorSpan ℝ (Set.range fun i : T => p i) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ h2
  refine ⟨φ.toAffineMap - AffineMap.const ℝ _ (φ (p i₀)), ?_, fun i hi => ?_⟩
  · simpa using hφ
  · have h3 := hle (vsub_mem_vectorSpan ℝ (Set.mem_range_self (⟨i, hi⟩ : T))
      (Set.mem_range_self (⟨i₀, hi₀⟩ : T)))
    simpa using h3

/-- **The hyperplane through `d` points in general position is unique**: the affine forms that
vanish at these points are proportional. -/
theorem exists_eq_smul (hp : InGeneralPosition p) (hT : #T = d) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) (hg : g.linear ≠ 0) (h' : ∀ i ∈ T, g (p i) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ g = c • f := by
  obtain ⟨v, hv⟩ : ∃ v, f.linear v ≠ 0 := by
    by_contra! h1
    exact hf (LinearMap.ext h1)
  have hd : 0 < d := by
    have h1 := (finrank_pos_iff_exists_ne_zero (R := ℝ)).2
      ⟨v, fun h0 => hv (by rw [h0, map_zero])⟩
    rwa [finrank_euclideanSpace_fin] at h1
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (hT.symm ▸ hd)
  let W := vectorSpan ℝ (Set.range fun i : T => p i)
  have key : ∀ {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}, (∀ i ∈ T, f (p i) = 0) →
      W ≤ LinearMap.ker f.linear := fun {f} h => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change f.linear (p i -ᵥ p j) = 0
    rw [AffineMap.linear_apply_vsub, h i i.2, h j j.2, vsub_self]
  have h1 : W = LinearMap.ker f.linear := by
    refine Submodule.eq_of_le_of_finrank_le (key h) ?_
    have h2 := (hp T (by omega)).finrank_vectorSpan (n := d - 1) (by rw [Fintype.card_coe]; omega)
    have h3 := f.linear.finrank_range_add_finrank_ker
    have h4 : 0 < finrank ℝ (LinearMap.range f.linear) :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, v, rfl⟩, fun h0 => hv (congrArg Subtype.val h0)⟩
    rw [finrank_euclideanSpace_fin] at h3
    change finrank ℝ W = d - 1 at h2
    omega
  have h2 : g.linear = (g.linear v / f.linear v) • f.linear := LinearMap.ext fun x => by
    have h3 : x - (f.linear x / f.linear v) • v ∈ W := by
      rw [h1, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
    have h4 := LinearMap.mem_ker.1 (key h' h3)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h4
    rw [h4, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨g.linear v / f.linear v, fun h0 => hg (by rw [h2, h0, zero_smul]), ?_⟩
  refine AffineMap.ext_linear h2 (p := p i₀) ?_
  rw [h' i₀ hi₀, smul_apply, h i₀ hi₀, smul_zero]

/-- **The two sides**: `d` points in general position, on the hyperplane `f = 0`, have exactly the
sides `0 < f` and `f < 0`. -/
theorem isSide_iff (hp : InGeneralPosition p) (hT : #T = d) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsSide (p '' T) H ↔ H = {x | 0 < f x} ∨ H = {x | f x < 0} := by
  constructor
  · rintro ⟨g, hg, h', rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_eq_smul hp hT hf h hg fun i hi => h' _ (Set.mem_image_of_mem _ hi)
    rcases lt_or_gt_of_ne hc with hc | hc
    · refine Or.inr (Set.ext fun x => ?_)
      simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul]
      exact ⟨fun h1 => (mul_pos_iff.1 h1).elim (fun h2 => absurd h2.1 hc.asymm) (·.2),
        fun h1 => mul_pos_of_neg_of_neg hc h1⟩
    · refine Or.inl (Set.ext fun x => ?_)
      simp [mul_pos_iff_of_pos_left hc]
  · rintro (rfl | rfl)
    · exact ⟨f, hf, by simpa using h, rfl⟩
    · refine ⟨-f, by simpa using hf, by simpa using h, ?_⟩
      ext x
      simp

/-- The two sides are different. -/
theorem setOf_pos_ne_setOf_neg (hf : f.linear ≠ 0) :
    {x | 0 < f x} ≠ {x | f x < 0} := by
  intro h
  have h0 : ∀ x, f x = 0 := fun x => by
    have h1 := Set.ext_iff.1 h x
    simp only [Set.mem_ofPred_eq] at h1
    rcases lt_trichotomy (f x) 0 with h2 | h2 | h2
    · exact absurd (h1.2 h2) h2.asymm
    · exact h2
    · exact absurd (h1.1 h2) h2.asymm
  refine hf ?_
  rw [show f = 0 from AffineMap.ext h0]
  rfl

/-- The numbers of points on both sides and on the hyperplane. -/
theorem ncard_pos_add_ncard_neg [Finite ι] (hp : InGeneralPosition p) (hT : #T = d)
    (hf : f.linear ≠ 0) (h : ∀ i ∈ T, f (p i) = 0) :
    {i | 0 < f (p i)}.ncard + {i | f (p i) < 0}.ncard + d = Nat.card ι := by
  have h1 : ({i | f (p i) = 0} : Set ι) = T := Set.ext fun i => apply_eq_zero_iff hp hT hf h
  have h2 : {i | f (p i) = 0}.ncard = d := by rw [h1, Set.ncard_coe_finset, hT]
  refine (congrArg (_ + ·) h2.symm).trans ?_
  rw [← Set.ncard_univ, ← Set.ncard_union_eq
    (Set.disjoint_left.2 fun i (h3 : 0 < f (p i)) (h4 : f (p i) < 0) => h3.asymm h4),
    ← Set.ncard_union_eq (Set.disjoint_left.2 ?_)]
  · congr 1
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (f (p i)) 0 with h3 | h3 | h3
    exacts [.inl (.inr h3), .inr h3, .inl (.inl h3)]
  · rintro i (h3 | h3) h4
    · exact (h3 : 0 < f (p i)).ne' h4
    · exact (h3 : f (p i) < 0).ne h4

theorem mem_kFacets_iff (hp : InGeneralPosition p) (hT : #T = d) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) {H : Set (EuclideanSpace ℝ (Fin d))} : (T, H) ∈ kFacets p k ↔
      (H = {x | 0 < f x} ∧ {i | 0 < f (p i)}.ncard = k) ∨
        (H = {x | f x < 0} ∧ {i | f (p i) < 0}.ncard = k) := by
  change #T = finrank ℝ _ ∧ IsSide (p '' T) H ∧ {i | p i ∈ H}.ncard = k ↔ _
  rw [finrank_euclideanSpace_fin, isSide_iff hp hT hf h]
  constructor
  · rintro ⟨-, rfl | rfl, h1⟩
    exacts [.inl ⟨rfl, h1⟩, .inr ⟨rfl, h1⟩]
  · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
    exacts [⟨hT, .inl rfl, h1⟩, ⟨hT, .inr rfl, h1⟩]

theorem card_of_mem_kFacets {F : Finset ι × Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ kFacets p k) : #F.1 = d := hF.1.trans finrank_euclideanSpace_fin

theorem pos_of_mem_kFacets {F : Finset ι × Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ kFacets p k) : 0 < d := by
  obtain ⟨-, ⟨f, hf, -⟩, -⟩ := hF
  rcases Nat.eq_zero_or_pos d with rfl | h
  · exact absurd (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]) hf
  · exact h

/-! ### Counting -/

variable [Finite ι]

omit [Finite ι] in
/-- A hyperplane through the points with the indices in `T`, for `#T = d`. -/
private theorem exists_forms (hd : 0 < d) (hp : InGeneralPosition p) :
    ∃ F : Finset ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ T, #T = d →
      (F T).linear ≠ 0 ∧ ∀ i ∈ T, F T (p i) = 0 := by
  choose! F hF using fun (T : Finset ι) (hT : #T = d) => exists_sideForm hd hp hT
  exact ⟨F, hF⟩

omit [Finite ι] in
/-- The `k`-facets for all `k`, as the images of pairs of a set of `d` indices and a sign. -/
private theorem exists_param (hd : 0 < d) (hp : InGeneralPosition p) :
    ∃ Φ : Finset ι × Bool → Finset ι × Set (EuclideanSpace ℝ (Fin d)),
      Set.InjOn Φ {P | #P.1 = d} ∧ (⋃ k, kFacets p k) = Φ '' {P | #P.1 = d} := by
  obtain ⟨F, hF⟩ := exists_forms hd hp
  refine ⟨fun P => (P.1, if P.2 then {x | 0 < F P.1 x} else {x | F P.1 x < 0}), ?_, ?_⟩
  · rintro ⟨T, a⟩ hT ⟨S, b⟩ - h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : T = S := h1
    refine Prod.ext rfl ?_
    have h3 := setOf_pos_ne_setOf_neg (hF T hT).1
    cases a <;> cases b <;> simp_all
  · ext ⟨T, H⟩
    rw [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      have hT : #T = d := card_of_mem_kFacets hk
      rcases (mem_kFacets_iff hp hT (hF T hT).1 (hF T hT).2).1 hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨(T, true), hT, by simp⟩
      · exact ⟨(T, false), hT, by simp⟩
    · rintro ⟨⟨S, b⟩, hS, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain rfl : S = T := h1
      cases b
      · exact ⟨_, (mem_kFacets_iff hp hS (hF S hS).1 (hF S hS).2).2
          (.inr ⟨by simpa using h2.symm, rfl⟩)⟩
      · exact ⟨_, (mem_kFacets_iff hp hS (hF S hS).1 (hF S hS).2).2
          (.inl ⟨by simpa using h2.symm, rfl⟩)⟩

private theorem finite_iUnion_kFacets (hp : InGeneralPosition p) : (⋃ k, kFacets p k).Finite := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Set.finite_empty.subset fun F hF => ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hF
    exact absurd (pos_of_mem_kFacets hk) (lt_irrefl _)
  · obtain ⟨Φ, -, h⟩ := exists_param hd hp
    exact h ▸ (Set.toFinite _).image _

theorem finite_kFacets (hp : InGeneralPosition p) (k : ℕ) : (kFacets p k).Finite :=
  (finite_iUnion_kFacets hp).subset (Set.subset_iUnion _ k)

omit [Finite ι] in
theorem disjoint_kFacets {l : ℕ} (h : k ≠ l) : Disjoint (kFacets p k) (kFacets p l) :=
  Set.disjoint_left.2 fun _ h1 h2 => h (h1.2.2.symm.trans h2.2.2)

/-- For more than `n - d` points on the positive side there are no `k`-facets. -/
theorem kFacets_eq_empty (hp : InGeneralPosition p) (hk : Nat.card ι < k + d) :
    kFacets p k = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨T, H⟩ hF => ?_
  have hT : #T = d := card_of_mem_kFacets hF
  obtain ⟨f, hf, h⟩ := exists_sideForm (pos_of_mem_kFacets hF) hp hT
  have h1 := ncard_pos_add_ncard_neg hp hT hf h
  rcases (mem_kFacets_iff hp hT hf h).1 hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-- **The number of all `k`-facets**, for all `k` together: each of the `C(n, d)` sets of `d` points
has two orientations. -/
theorem sum_ncard_kFacets (hd : 0 < d) (hp : InGeneralPosition p) {m : ℕ}
    (hm : Nat.card ι < m + d) :
    ∑ k ∈ range m, (kFacets p k).ncard = 2 * (Nat.card ι).choose d := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Φ, h1, h2⟩ := exists_param hd hp
  have h3 : (⋃ k, kFacets p k).ncard = 2 * (Nat.card ι).choose d := by
    rw [h2, h1.ncard_image]
    have h4 : ({P | #P.1 = d} : Set (Finset ι × Bool)) =
        ((univ : Finset ι).powersetCard d ×ˢ (univ : Finset Bool) : Finset _) := by
      ext P
      simp
    rw [h4, Set.ncard_coe_finset, card_product, card_powersetCard, card_univ, card_univ,
      Fintype.card_bool, Nat.card_eq_fintype_card, mul_comm]
  have h5 : (⋃ k, kFacets p k) = ⋃ k ∈ range m, kFacets p k := by
    refine (Set.iUnion_subset fun k F hF => ?_).antisymm (Set.iUnion₂_subset fun k _ =>
      Set.subset_iUnion _ k)
    refine Set.mem_iUnion₂.2 ⟨k, mem_range.2 ?_, hF⟩
    by_contra! hk
    rw [kFacets_eq_empty hp (by omega)] at hF
    exact hF
  rw [← h3, h5]
  symm
  clear hm h5
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← Set.ncard_union_eq (Set.disjoint_iUnion₂_left.2 fun k hk =>
      disjoint_kFacets (mem_range.1 hk).ne) ((finite_iUnion_kFacets hp).subset
        (Set.iUnion₂_subset fun k _ => Set.subset_iUnion _ k)) (finite_kFacets hp m)]
    congr 1
    rw [range_add_one, set_biUnion_insert, Set.union_comm]

/-- There are at most `2 C(n, d)` facets for each `k`. -/
theorem ncard_kFacets_le (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ 2 * (Nat.card ι).choose d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl]
    simp
  · rw [← sum_ncard_kFacets hd hp (m := Nat.card ι + k + 1) (by omega)]
    exact single_le_sum (f := fun k => (kFacets p k).ncard) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))

/-! ### The other orientation -/

/-- **The other orientation**: if `T` is a `k`-facet with the positive side `H`, then `T` with the
other side is a facet with `n - d - k` points on the positive side. -/
theorem mem_kFacets_swap (hp : InGeneralPosition p) {H : Set (EuclideanSpace ℝ (Fin d))}
    (hF : (T, H) ∈ kFacets p k) : k + d ≤ Nat.card ι ∧
      ∃ H', H' ≠ H ∧ (T, H') ∈ kFacets p (Nat.card ι - d - k) := by
  have hT : #T = d := card_of_mem_kFacets hF
  obtain ⟨f, hf, h⟩ := exists_sideForm (pos_of_mem_kFacets hF) hp hT
  have h1 := ncard_pos_add_ncard_neg hp hT hf h
  have h3 := setOf_pos_ne_setOf_neg hf
  rcases (mem_kFacets_iff hp hT hf h).1 hF with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact ⟨by omega, _, h3.symm, (mem_kFacets_iff hp hT hf h).2 (.inr ⟨rfl, by omega⟩)⟩
  · exact ⟨by omega, _, h3, (mem_kFacets_iff hp hT hf h).2 (.inl ⟨rfl, by omega⟩)⟩

private theorem ncard_kFacets_le_swap (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ (kFacets p (Nat.card ι - d - k)).ncard := by
  choose! H' h1 h2 using fun (F : Finset ι × Set (EuclideanSpace ℝ (Fin d)))
    (hF : F ∈ kFacets p k) => (mem_kFacets_swap hp (T := F.1) (H := F.2) hF).2
  refine Set.ncard_le_ncard_of_injOn (fun F => (F.1, H' F)) h2 ?_ (finite_kFacets hp _)
  rintro ⟨T, H⟩ hF ⟨S, G⟩ hG h
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
  obtain rfl : T = S := h3
  refine Prod.ext rfl ?_
  have hT : #T = d := card_of_mem_kFacets hF
  obtain ⟨f, hf, h⟩ := exists_sideForm (pos_of_mem_kFacets hF) hp hT
  have a1 := (mem_kFacets_iff hp hT hf h).1 hF
  have a2 := (mem_kFacets_iff hp hT hf h).1 hG
  have a3 := (mem_kFacets_iff hp hT hf h).1 (h2 _ hF)
  have a4 := h1 _ hF
  have a5 := h1 _ hG
  simp only at h4 a1 a2 a3 a4 a5 ⊢
  rw [← h4] at a5
  rcases a1 with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases a2 with ⟨a2, -⟩ | ⟨a2, -⟩ <;>
    rcases a3 with ⟨a3, -⟩ | ⟨a3, -⟩ <;> simp_all

/-- **Symmetry**: there are as many `k`-facets as `(n - d - k)`-facets. -/
theorem ncard_kFacets_symm (hp : InGeneralPosition p) (hk : k + d ≤ Nat.card ι) :
    (kFacets p (Nat.card ι - d - k)).ncard = (kFacets p k).ncard := by
  refine le_antisymm ?_ (ncard_kFacets_le_swap hp k)
  have h := ncard_kFacets_le_swap hp (Nat.card ι - d - k)
  rwa [show Nat.card ι - d - (Nat.card ι - d - k) = k by omega] at h

/-! ### Halving facets -/

/-- **Halving facets and `k`-facets**: if `n = 2 k + d`, then `T` is a halving facet if and only if
`T` is a `k`-facet with some orientation, and then it is a `k`-facet with both orientations. -/
theorem mem_halvingFacets_iff (hd : 0 < d) (hp : InGeneralPosition p)
    (hk : Nat.card ι = 2 * k + d) : T ∈ halvingFacets p ↔ #T = d ∧
      ∀ H, IsSide (p '' T) H → (T, H) ∈ kFacets p k := by
  constructor
  · rintro ⟨hT, f, hf, h, h1⟩
    rw [finrank_euclideanSpace_fin] at hT
    have h2 := ncard_pos_add_ncard_neg hp hT hf h
    refine ⟨hT, fun H hH => (mem_kFacets_iff hp hT hf h).2 ?_⟩
    rcases (isSide_iff hp hT hf h).1 hH with rfl | rfl
    · exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩
  · rintro ⟨hT, h1⟩
    obtain ⟨f, hf, h⟩ := exists_sideForm hd hp hT
    have h2 := (h1 _ ((isSide_iff hp hT hf h).2 (.inl rfl))).2.2
    have h3 := (h1 _ ((isSide_iff hp hT hf h).2 (.inr rfl))).2.2
    exact ⟨hT.trans finrank_euclideanSpace_fin.symm, f, hf, h, h2.trans h3.symm⟩

theorem mem_halvingFacets_of_mem_kFacets (hp : InGeneralPosition p)
    (hk : Nat.card ι = 2 * k + d) {F : Finset ι × Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ kFacets p k) : F.1 ∈ halvingFacets p := by
  obtain ⟨T, H⟩ := F
  have hT : #T = d := card_of_mem_kFacets hF
  obtain ⟨f, hf, h⟩ := exists_sideForm (pos_of_mem_kFacets hF) hp hT
  have h1 := ncard_pos_add_ncard_neg hp hT hf h
  refine ⟨hF.1, f, hf, h, ?_⟩
  rcases (mem_kFacets_iff hp hT hf h).1 hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-- Halving facets exist only if `n - d` is even and nonnegative. -/
theorem exists_of_mem_halvingFacets (hp : InGeneralPosition p) (hT : T ∈ halvingFacets p) :
    ∃ k, Nat.card ι = 2 * k + d := by
  obtain ⟨hT, f, hf, h, h1⟩ := hT
  rw [finrank_euclideanSpace_fin] at hT
  have h2 := ncard_pos_add_ncard_neg hp hT hf h
  exact ⟨{i | f (p i) < 0}.ncard, by omega⟩

/-- **The number of halving facets** is half of the number of `(n - d) / 2`-facets, since each
halving facet has two orientations. -/
theorem two_mul_ncard_halvingFacets (hp : InGeneralPosition p) (hk : Nat.card ι = 2 * k + d) :
    2 * (halvingFacets p).ncard = (kFacets p k).ncard := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : kFacets p k = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl
    have h2 : halvingFacets p = ∅ := Set.eq_empty_iff_forall_notMem.2 fun T hT => by
      obtain ⟨-, f, hf, -⟩ := hT
      exact hf (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
    simp [h1, h2]
  obtain ⟨F, hF⟩ := exists_forms hd hp
  let U : Set (Finset ι × Set (EuclideanSpace ℝ (Fin d))) :=
    (fun T => (T, {x | 0 < F T x})) '' halvingFacets p
  let W : Set (Finset ι × Set (EuclideanSpace ℝ (Fin d))) :=
    (fun T => (T, {x | F T x < 0})) '' halvingFacets p
  have hc : ∀ T ∈ halvingFacets p, #T = d := fun T hT => hT.1.trans finrank_euclideanSpace_fin
  have h4 : kFacets p k = U ∪ W := by
    ext ⟨T, H⟩
    constructor
    · intro h
      have hT : #T = d := card_of_mem_kFacets h
      have h5 := mem_halvingFacets_of_mem_kFacets hp hk h
      rcases (mem_kFacets_iff hp hT (hF T hT).1 (hF T hT).2).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl ⟨T, h5, rfl⟩, .inr ⟨T, h5, rfl⟩]
    · rintro (⟨S, hS, h⟩ | ⟨S, hS, h⟩) <;> rw [← h]
      · exact ((mem_halvingFacets_iff hd hp hk).1 hS).2 _
          ((isSide_iff hp (hc S hS) (hF S (hc S hS)).1 (hF S (hc S hS)).2).2 (.inl rfl))
      · exact ((mem_halvingFacets_iff hd hp hk).1 hS).2 _
          ((isSide_iff hp (hc S hS) (hF S (hc S hS)).1 (hF S (hc S hS)).2).2 (.inr rfl))
  rw [h4, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ fun S T h => (Prod.ext_iff.1 h).1,
    Set.ncard_image_of_injective _ fun S T h => (Prod.ext_iff.1 h).1, two_mul]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨S, hS, rfl⟩ ⟨T, -, h⟩
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h
  obtain rfl : T = S := h5
  exact setOf_pos_ne_setOf_neg (hF T (hc T hS)).1 h6.symm

end GeneralPosition

end TopComb.KSets
