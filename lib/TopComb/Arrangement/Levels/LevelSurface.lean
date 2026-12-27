module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TopComb.Arrangement.FaceCounts.Perturbation
public import TopComb.Arrangement.Levels.Basic

/-!
# The surface of level `k`

The level `k` of an arrangement of `n` nonvertical hyperplanes, `k < n`, is the boundary of the set
of all points of level at most `k`. It consists of the points `x` such that at most `k` hyperplanes
lie strictly below `x` and more than `k` hyperplanes lie below or pass through `x`. It meets every
vertical line in exactly one point, and it is a union of closed faces. It is the graph of the
function that assigns to a vertical line the `(k + 1)`-st smallest height at which the line meets a
hyperplane; this function is continuous.

In a simple arrangement it is the union of the closed facets, the faces of dimension `d - 1`, whose
level is exactly `k`. For lines in the plane these are the edges of level `k`; two such edges with a
common endpoint lie on different lines, and all levels together have `n ^ 2` edges.

## Main definitions

* `AffineArrangement.levelSurface f u k`: the surface of level `k`.

## Main results

* `AffineArrangement.IsNonvertical.frontier_level_le`: it is the boundary of the region of level at
  most `k`.
* `AffineArrangement.IsNonvertical.existsUnique_mem_levelSurface`: **every vertical line meets it in
  exactly one point**; `AffineArrangement.IsNonvertical.exists_continuous_height`: it is the graph
  of a continuous function.
* `AffineArrangement.IsNonvertical.closedFace_subset_levelSurface`: it is a subcomplex.
* `AffineArrangement.IsGeneralPosition.mem_levelSurface_iff`: for simple arrangements it is the
  union of the closed facets of level `k`.
* `AffineArrangement.IsNonvertical.facet_eq_of_common_ridge`: the turns of the surface.
* `AffineArrangement.sum_ncard_faces_level`,
  `AffineArrangement.IsGeneralPosition.sum_ncard_edges_level`: the number of faces of all levels.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.7 and 6.3.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

/-! ### Order statistics -/

/-- For `n` numbers `a i` and `k < n` there is exactly one number `t` such that at most `k` of the
numbers are smaller than `t` and more than `k` of them are at most `t`. It is the `(k + 1)`-st
smallest number. -/
theorem existsUnique_orderStatistic {ι K : Type*} [Fintype ι] [LinearOrder K] (a : ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : ∃! t, (Finset.univ.filter fun i => a i < t).card ≤ k ∧
      k < (Finset.univ.filter fun i => a i ≤ t).card := by
  classical
  have h1 : (Finset.univ.filter fun i => k < (Finset.univ.filter fun j => a j ≤ a i).card).Nonempty
      := by
    have hne : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_univ]
      omega)
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ a hne
    refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, ?_⟩⟩
    rwa [Finset.filter_true_of_mem hm, Finset.card_univ]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ a h1
  refine ⟨a m, ⟨?_, (Finset.mem_filter.1 hm).2⟩, fun t ht => ?_⟩
  · by_contra! h
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => a i < a m) a
      (Finset.card_pos.1 (by omega))
    refine absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.trans_le ?_⟩))
      (not_le.2 (Finset.mem_filter.1 hj).2)
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hjmax i hi⟩
  · have key : ∀ s t : K, (Finset.univ.filter fun i => a i < t).card ≤ k →
        k < (Finset.univ.filter fun i => a i ≤ s).card → t ≤ s := fun s t h1 h2 => by
      by_contra! h
      refine absurd (h2.trans_le ((Finset.card_le_card fun i hi => ?_).trans h1)) (lt_irrefl k)
      rw [Finset.mem_filter_univ] at hi ⊢
      exact hi.trans_lt h
    have h2 := (Finset.mem_filter.1 hm).2
    refine le_antisymm (key _ _ ht.1 h2) (key _ _ ?_ ht.2)
    by_contra! h
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => a i < a m) a
      (Finset.card_pos.1 (by omega))
    refine absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.trans_le ?_⟩))
      (not_le.2 (Finset.mem_filter.1 hj).2)
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hjmax i hi⟩

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {u x y : V} {σ τ : ι → SignType} {k : ℕ}

/-- **The surface of level `k`**: the points `x` such that at most `k` hyperplanes lie strictly
below `x` and more than `k` hyperplanes lie strictly below `x` or pass through `x`. By
`TopComb.AffineArrangement.IsNonvertical.frontier_level_le` this is the boundary of the set of the
points of level at most `k`. -/
def levelSurface (f : ι → V →ᵃ[K] K) (u : V) (k : ℕ) : Set V :=
  {x | level f u x ≤ k ∧ k < level f u x + (zeroIndices f x).card}

omit [IsStrictOrderedRing K] in
theorem mem_levelSurface :
    x ∈ levelSurface f u k ↔ level f u x ≤ k ∧ k < level f u x + (zeroIndices f x).card := Iff.rfl

namespace IsNonvertical

/-- The number of the hyperplanes below or through the point `x + t • u`. -/
theorem level_add_card_add_smul (hu : IsNonvertical f u) (x : V) (t : K) :
    level f u (x + t • u) + (zeroIndices f (x + t • u)).card =
      (Finset.univ.filter fun i => crossing f u x i ≤ t).card := by
  classical
  rw [level, add_comm, ← Finset.card_union_of_disjoint disjoint_zeroIndices_below]
  congr 1
  ext i
  rw [Finset.mem_union, mem_zeroIndices, hu.apply_add_smul_eq_zero_iff, hu.mem_below_add_smul,
    Finset.mem_filter_univ, le_iff_eq_or_lt, eq_comm]

theorem add_smul_mem_levelSurface (hu : IsNonvertical f u) {t : K} :
    x + t • u ∈ levelSurface f u k ↔ (Finset.univ.filter fun i => crossing f u x i < t).card ≤ k ∧
      k < (Finset.univ.filter fun i => crossing f u x i ≤ t).card := by
  rw [mem_levelSurface, hu.level_add_card_add_smul, hu.level_add_smul]

/-- **Every vertical line meets the surface of level `k < n` in exactly one point.** -/
theorem existsUnique_mem_levelSurface (hu : IsNonvertical f u) (hk : k < Fintype.card ι) (x : V) :
    ∃! t : K, x + t • u ∈ levelSurface f u k := by
  simp only [hu.add_smul_mem_levelSurface]
  exact existsUnique_orderStatistic _ hk

omit [IsStrictOrderedRing K] in
/-- Every point of the surface lies on a hyperplane. -/
theorem _root_.TopComb.AffineArrangement.exists_eq_zero_of_mem_levelSurface
    (hx : x ∈ levelSurface f u k) : ∃ i, f i x = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < (zeroIndices f x).card by
    have := hx.1
    have := hx.2
    omega)
  exact ⟨i, mem_zeroIndices.1 hi⟩

/-- **The surface is a subcomplex**: with a point it contains the closed face of the point. -/
theorem closedFace_subset_levelSurface (hu : IsNonvertical f u) (hx : x ∈ levelSurface f u k) :
    closedFace f (signVector f x) ⊆ levelSurface f u k := fun y hy => by
  have h1 := level_le_faceLevel (u := u) hy
  have h2 := level_le_faceLevel (u := -u) hy
  rw [← level_eq_faceLevel] at h1 h2
  have h3 := hu.level_add_card_add_level x
  have h4 := hu.level_add_card_add_level y
  obtain ⟨h5, h6⟩ := hx
  exact ⟨by omega, by omega⟩

end IsNonvertical

/-! ### Simple arrangements -/

/-- **The surface of level `k` of a simple arrangement** is the union of the closed facets of level
`k`. -/
theorem IsGeneralPosition.mem_levelSurface_iff [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hu : IsNonvertical f u) : x ∈ levelSurface f u k ↔
      ∃ σ ∈ faces f, faceDim f σ + 1 = finrank K V ∧ faceLevel f u σ = k ∧ x ∈ closedFace f σ := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    -- `T`: the hyperplanes through `x` that become lower, `i`: the hyperplane of the facet
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
      (show k - level f u x ≤ (zeroIndices f x).card by omega)
    obtain ⟨i, hi, hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < (zeroIndices f x).card by omega)
    obtain ⟨v, hv⟩ := exists_forall_linear_eq (hf.linearIndepOn (hf.card_le
      (mem_flat_zeroIndices (f := f) (x := x)))) fun j =>
        if j ∈ T then (f j).linear u else if j = i then 0 else -(f j).linear u
    obtain ⟨ε, hε, h3⟩ := exists_pos_signsOn (f := f) (s := (zeroIndices f x)ᶜ) (x := x)
      (fun j hj => by simpa using hj) v
    have h3 := signsOn_eq_iff.1 (h3 ε (abs_of_pos hε).le)
    set y := x + ε • v with hy
    have hyZ : ∀ j ∈ zeroIndices f x, f j y = ε *
        if j ∈ T then (f j).linear u else if j = i then 0 else -(f j).linear u := fun j hj => by
      rw [hy, map_add_smul, mem_zeroIndices.1 hj, zero_add, hv j hj]
    have hyn : ∀ j ∉ zeroIndices f x, SignType.sign (f j y) = SignType.sign (f j x) :=
      fun j hj => h3 j (Finset.mem_compl.2 hj)
    have hz : zeroIndices f y = {i} := by
      ext j
      rw [mem_zeroIndices, Finset.mem_singleton]
      by_cases hj : j ∈ zeroIndices f x
      · rw [hyZ j hj, mul_eq_zero, or_iff_right hε.ne']
        by_cases hjT : j ∈ T
        · rw [ite_eq_left hjT]
          exact iff_of_false (hu j) (ne_of_mem_of_not_mem hjT hiT)
        · rw [ite_eq_right hjT]
          by_cases hji : j = i
          · simp [hji]
          · rw [ite_eq_right hji, neg_eq_zero]
            exact iff_of_false (hu j) hji
      · rw [← sign_eq_zero_iff, hyn j hj, sign_eq_zero_iff, ← mem_zeroIndices]
        exact iff_of_false hj fun h => hj (h ▸ hi)
    have hb : below f u y = below f u x ∪ T := by
      ext j
      rw [Finset.mem_union]
      by_cases hj : j ∈ zeroIndices f x
      · have h4 : j ∉ below f u x := Finset.disjoint_left.1 disjoint_zeroIndices_below hj
        rw [mem_below, hyZ j hj, mul_assoc, mul_pos_iff_of_pos_left hε, or_iff_right h4]
        by_cases hjT : j ∈ T
        · rw [ite_eq_left hjT]
          exact iff_of_true (mul_self_pos.2 (hu j)) hjT
        · rw [ite_eq_right hjT]
          refine iff_of_false (not_lt.2 ?_) hjT
          split_ifs
          · rw [zero_mul]
          · rw [neg_mul, neg_nonpos]
            exact mul_self_nonneg _
      · rw [mem_below, mem_below, mul_pos_iff_sign, mul_pos_iff_sign, hyn j hj,
          or_iff_left fun h => hj (hT h)]
    refine ⟨signVector f y, ⟨y, rfl⟩, ?_, ?_, mem_closedFace_iff.2 fun j hj =>
      (hyn j (by simpa using hj)).symm⟩
    · have h4 := hf.faceDim_add_card (σ := signVector f y) ⟨y, rfl⟩
      have h5 : (Finset.univ.filter fun j => signVector f y j = 0) = zeroIndices f y := by
        ext j
        rw [Finset.mem_filter_univ, signVector_eq_zero_iff, mem_zeroIndices]
      rwa [h5, hz, Finset.card_singleton] at h4
    · rw [← level_eq_faceLevel, level, hb, Finset.card_union_of_disjoint
        (disjoint_zeroIndices_below.symm.mono_right hT), hTc]
      change level f u x + _ = k
      omega
  · rintro ⟨σ, ⟨y, rfl⟩, h1, h2, h3⟩
    refine hu.closedFace_subset_levelSurface (x := y) ?_ h3
    have h4 := hf.faceDim_add_card (σ := signVector f y) ⟨y, rfl⟩
    have h5 : (Finset.univ.filter fun j => signVector f y j = 0) = zeroIndices f y := by
      ext j
      rw [Finset.mem_filter_univ, signVector_eq_zero_iff, mem_zeroIndices]
    rw [h5] at h4
    rw [mem_levelSurface, level_eq_faceLevel]
    omega

omit [IsStrictOrderedRing K] in
/-- **The turns of the surface of level `k`**: let `x` be a point on exactly two hyperplanes, and
let `σ` and `τ` be facets of the same level on the hyperplane `f i = 0` whose closures contain `x`.
Then `σ = τ`. So the surface continues at `x` on the other hyperplane. -/
theorem IsNonvertical.facet_eq_of_common_ridge (hu : IsNonvertical f u)
    (hx : (zeroIndices f x).card = 2) {i : ι}
    (hσ : ∀ j, σ j = 0 ↔ j = i) (hτ : ∀ j, τ j = 0 ↔ j = i) (hσx : x ∈ closedFace f σ)
    (hτx : x ∈ closedFace f τ) (h : faceLevel f u σ = faceLevel f u τ) : σ = τ := by
  classical
  have hi : i ∈ zeroIndices f x := mem_zeroIndices.2 (eq_zero_of_mem_closedFace hσx ((hσ i).2 rfl))
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show ((zeroIndices f x).erase i).card = 1 by
    rw [Finset.card_erase_of_mem hi, hx])
  have hji : j ≠ i := fun h => by
    have := hj.symm ▸ Finset.mem_singleton_self j
    exact (Finset.mem_erase.1 this).1 h
  have hne : ∀ m ≠ j, σ m = τ m := fun m hm => by
    by_cases hmi : m = i
    · rw [(hσ m).2 hmi, (hτ m).2 hmi]
    · have h1 : f m x ≠ 0 := fun h0 => hm (Finset.mem_singleton.1
        (hj ▸ Finset.mem_erase.2 ⟨hmi, mem_zeroIndices.2 h0⟩))
      rw [← mem_closedFace_iff.1 hσx m h1, ← mem_closedFace_iff.1 hτx m h1]
  -- if exactly one of the facets is above the hyperplane `j`, then its level is larger
  have key : ∀ σ τ : ι → SignType, (∀ m ≠ j, σ m = τ m) → σ j ≠ 0 →
      σ j = SignType.sign ((f j).linear u) → τ j ≠ SignType.sign ((f j).linear u) →
        faceLevel f u τ < faceLevel f u σ := fun σ τ hne h0 h1 h2 => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.2 ⟨j, ?_, ?_⟩)
    · rw [Finset.mem_filter_univ] at hm ⊢
      by_cases hmj : m = j
      · rw [hmj] at hm
        exact absurd hm.2 h2
      · rwa [hne m hmj]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, h0, h1⟩
    · exact fun h3 => h2 (Finset.mem_filter.1 h3).2.2
  have hσj : σ j ≠ 0 := mt (hσ j).1 hji
  have hτj : τ j ≠ 0 := mt (hτ j).1 hji
  have hs : SignType.sign ((f j).linear u) ≠ 0 := mt sign_eq_zero_iff.1 (hu j)
  have h3 := mt (key σ τ hne hσj)
  have h4 := mt (key τ σ (fun m hm => (hne m hm).symm) hτj)
  funext m
  by_cases hm : m = j
  swap
  · exact hne m hm
  rw [hm]
  by_cases h5 : σ j = SignType.sign ((f j).linear u)
  · by_cases h6 : τ j = SignType.sign ((f j).linear u)
    · rw [h5, h6]
    · exact absurd h (key σ τ hne hσj h5 h6).ne'
  · by_cases h6 : τ j = SignType.sign ((f j).linear u)
    · exact absurd h (key τ σ (fun m hm => (hne m hm).symm) hτj h6 h5).ne
    · clear h3 h4 key
      generalize σ j = a at *
      generalize τ j = b at *
      generalize SignType.sign ((f j).linear u) = c at *
      revert a b c
      decide

/-! ### The number of facets of all levels -/

omit [IsStrictOrderedRing K] in
/-- A face of dimension less than `d` has a level less than `n`. -/
theorem faceLevel_lt_card (hσ : ∃ i, σ i = 0) : faceLevel f u σ < Fintype.card ι := by
  obtain ⟨i, hi⟩ := hσ
  refine Finset.card_lt_univ_of_notMem (x := i) fun h => (Finset.mem_filter.1 h).2.1 hi

omit [IsStrictOrderedRing K] in
/-- **All levels together**: for `j < d` the numbers of the `j`-faces of level `k`, for `k < n`,
have the number of all `j`-faces as sum. -/
theorem sum_ncard_faces_level (f : ι → V →ᵃ[K] K) (u : V) {j : ℕ} (hj : j < finrank K V) :
    ∑ k ∈ Finset.range (Fintype.card ι),
      {σ ∈ faces f | faceDim f σ = j ∧ faceLevel f u σ = k}.ncard =
        {σ ∈ faces f | faceDim f σ = j}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card' {σ ∈ faces f | faceDim f σ = j},
    Finset.card_eq_sum_card_fiberwise (f := faceLevel f u)
      (t := Finset.range (Fintype.card ι))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp [and_assoc]
  · intro σ hσ
    obtain ⟨-, h1⟩ := Set.mem_toFinset.1 (Finset.mem_coe.1 hσ)
    refine Finset.mem_coe.2 (Finset.mem_range.2 (faceLevel_lt_card ?_))
    by_contra! h
    rw [faceDim, faceSpan, Finset.filter_false_of_mem fun i _ => h i, flat_empty,
      AffineSubspace.direction_top, finrank_top] at h1
    omega

/-- **Edges in the plane**: the levels of a simple arrangement of `n` nonvertical lines have `n ^ 2`
edges altogether. -/
theorem IsGeneralPosition.sum_ncard_edges_level (hd : finrank K V = 2) (hf : IsGeneralPosition f)
    (u : V) : ∑ k ∈ Finset.range (Fintype.card ι),
      {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f u σ = k}.ncard = Fintype.card ι ^ 2 := by
  rw [sum_ncard_faces_level f u (by omega), hf.ncard_faces_dim (by omega), hd]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.reduceSub]
    rw [show 0 + 1 + (Fintype.card ι - 1) = Fintype.card ι by omega, pow_two]

/-- The levels of an arbitrary arrangement of `n` lines in the plane have at most `n ^ 2` edges
altogether. -/
theorem sum_ncard_edges_level_le (hd : finrank K V = 2) (f : ι → V →ᵃ[K] K) (u : V) :
    ∑ k ∈ Finset.range (Fintype.card ι),
      {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f u σ = k}.ncard ≤ Fintype.card ι ^ 2 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  rw [sum_ncard_faces_level f u (by omega)]
  refine (ncard_faces_dim_le f (k := 1) (by omega)).trans (le_of_eq ?_)
  rw [hd]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.reduceSub]
    rw [show 0 + 1 + (Fintype.card ι - 1) = Fintype.card ι by omega, pow_two]

/-! ### Topology -/

section Topology

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : ι → V →ᵃ[ℝ] ℝ} {u : V}

omit [Fintype ι] in
theorem continuous_crossing (f : ι → V →ᵃ[ℝ] ℝ) (u : V) (i : ι) :
    Continuous fun x => crossing f u x i :=
  ((f i).continuous_of_finiteDimensional.neg).div_const _

/-- The points of level at most `k` form a closed set. -/
theorem isClosed_level_le (f : ι → V →ᵃ[ℝ] ℝ) (u : V) (k : ℕ) :
    IsClosed {x | level f u x ≤ k} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ below f u x, i ∈ below f u y :=
    (Finset.eventually_all _).2 fun i hi => by
      have h2 : Continuous fun y => f i y * (f i).linear u :=
        (f i).continuous_of_finiteDimensional.mul_const _
      filter_upwards [h2.continuousAt.eventually_const_lt (mem_below.1 hi)] with y hy
      exact mem_below.2 hy
  filter_upwards [h1] with y hy
  exact fun h => hx ((Finset.card_le_card hy).trans h)

namespace IsNonvertical

/-- **The surface of level `k` is the boundary of the set of the points of level at most `k`.** -/
theorem frontier_level_le (hu : IsNonvertical f u) (k : ℕ) :
    frontier {x | level f u x ≤ k} = levelSurface f u k := by
  classical
  rw [(isClosed_level_le f u k).frontier_eq]
  ext x
  refine and_congr_right fun hx => ?_
  rw [← not_iff_not, not_not, not_lt, mem_interior_iff_mem_nhds]
  constructor
  · -- points slightly above `x` are above all hyperplanes through `x`
    intro h
    have h1 : Continuous fun t : ℝ => x + t • u := by fun_prop
    have h2 := h1.continuousAt.preimage_mem_nhds (x := 0) (by simpa using h)
    obtain ⟨t, ht, ht0⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds h2) (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))
    have ht : level f u (x + t • u) ≤ k := ht
    have h3 := hu.level_add_card_add_smul x 0
    rw [zero_smul, add_zero] at h3
    rw [h3]
    rw [hu.level_add_smul] at ht
    refine (Finset.card_le_card fun i hi => ?_).trans ht
    rw [Finset.mem_filter_univ] at hi ⊢
    exact hi.trans_lt ht0
  · -- close to `x` only the hyperplanes below or through `x` can be below
    intro h
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∉ zeroIndices f x ∪ below f u x, i ∉ below f u y := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i ∈ zeroIndices f x ∪ below f u x
      · exact Eventually.of_forall fun _ h => absurd hi h
      · rw [Finset.mem_union, not_or, mem_zeroIndices, mem_below, not_lt] at hi
        have h2 : Continuous fun y => f i y * (f i).linear u :=
          (f i).continuous_of_finiteDimensional.mul_const _
        have h3 := lt_of_le_of_ne hi.2 (mul_ne_zero hi.1 (hu i))
        filter_upwards [h2.continuousAt.eventually_lt_const h3] with y hy _
        rw [mem_below]
        exact not_lt.2 (le_of_lt hy)
    filter_upwards [h1] with y hy
    refine le_trans (Finset.card_le_card (t := zeroIndices f x ∪ below f u x) fun i hi => ?_) ?_
    · exact by_contra fun h3 => hy i h3 hi
    · rw [Finset.card_union_of_disjoint disjoint_zeroIndices_below, add_comm]
      exact h

/-- **The surface of level `k < n` is the graph of a continuous function** `T`: the point
`x + t • u` lies on the surface if and only if `t = T x`. The value `T x` is one of the numbers `t`
for which `x + t • u` lies on a hyperplane; so `T` is piecewise affine. -/
theorem exists_continuous_height (hu : IsNonvertical f u) {k : ℕ} (hk : k < Fintype.card ι) :
    ∃ T : V → ℝ, Continuous T ∧ (∀ x t, x + t • u ∈ levelSurface f u k ↔ t = T x) ∧
      ∀ x, ∃ i, T x = crossing f u x i := by
  classical
  choose T hT hT' using fun x => hu.existsUnique_mem_levelSurface hk x
  refine ⟨T, ?_, fun x t => ⟨hT' x t, fun h => h ▸ hT x⟩, fun x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨h1, -⟩ := hu.add_smul_mem_levelSurface.1 (hT x)
      have h2 : ∀ᶠ y in 𝓝 x, ∀ i, T x ≤ crossing f u x i → a < crossing f u y i :=
        eventually_all.2 fun i => by
          by_cases hi : T x ≤ crossing f u x i
          · filter_upwards [(continuous_crossing f u i).continuousAt.eventually_const_lt
              (ha.trans_le hi)] with y hy _ using hy
          · exact Eventually.of_forall fun _ h => absurd h hi
      filter_upwards [h2] with y hy
      by_contra! h3
      obtain ⟨-, h4⟩ := hu.add_smul_mem_levelSurface.1 (hT y)
      refine absurd (h4.trans_le ((Finset.card_le_card fun i hi => ?_).trans h1)) (lt_irrefl k)
      rw [Finset.mem_filter_univ] at hi ⊢
      by_contra! h5
      exact absurd (hy i h5) (not_lt.2 (hi.trans h3))
    · obtain ⟨-, h1⟩ := hu.add_smul_mem_levelSurface.1 (hT x)
      have h2 : ∀ᶠ y in 𝓝 x, ∀ i, crossing f u x i ≤ T x → crossing f u y i < a :=
        eventually_all.2 fun i => by
          by_cases hi : crossing f u x i ≤ T x
          · filter_upwards [(continuous_crossing f u i).continuousAt.eventually_lt_const
              (hi.trans_lt ha)] with y hy _ using hy
          · exact Eventually.of_forall fun _ h => absurd h hi
      filter_upwards [h2] with y hy
      by_contra! h3
      obtain ⟨h4, -⟩ := hu.add_smul_mem_levelSurface.1 (hT y)
      refine absurd (h1.trans_le ((Finset.card_le_card fun i hi => ?_).trans h4)) (lt_irrefl k)
      rw [Finset.mem_filter_univ] at hi ⊢
      exact (hy i hi).trans_le h3
  · obtain ⟨i, hi⟩ := exists_eq_zero_of_mem_levelSurface (hT x)
    exact ⟨i, hu.apply_add_smul_eq_zero_iff.1 hi⟩

end IsNonvertical

end Topology

end TopComb.AffineArrangement
