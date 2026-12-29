module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Cuttings.LineCuttings

/-!
# Chapter 4: Simplified levels and the cutting lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.7, pp. 73–75.

A family of nonvertical lines is given by the pairs `l i = (a, b)`: the line `l i` is the graph of
`lineHeight (l i) x = a x + b`. `LinesInGeneralPosition l` says that the slopes are different and
that no three lines have a common point. The level `k` is the graph of the function `lineLevel l k`,
and `turns l k` is the finite set of the abscissas of its turns, that is, of the endpoints of its
edges. If there are `t` turns, then the edges have the numbers `0, …, t` from left to right, and
`IsEdgePoints (turns l k) c` says that `c j` is the abscissa of a point in the interior of the edge
`j`.
-/

public section

open Module TopComb.KSets TopComb.Cuttings

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {l : Fin n → ℝ × ℝ} {k q : ℕ}

/-- **The level `k` as a polygonal line** (pp. 73–74), for `k < n` lines with different slopes. The
point `(x, y)` belongs to the graph of `lineLevel l k` if at most `k` lines lie strictly below it
and more than `k` lines lie below it or pass through it. The function is continuous, it agrees with
one of the lines close to each point that is not a turn, and with no line close to a turn. There are
points in the interiors of the edges. -/
theorem page_74_level_edges (hk : k < n) :
    (∀ x y, lineLevel l k x = y ↔ {i | lineHeight (l i) x < y}.ncard ≤ k ∧
      k < {i | lineHeight (l i) x ≤ y}.ncard) ∧
    Continuous (lineLevel l k) ∧
    (∀ x, x ∉ turns l k ↔ ∃ i, lineLevel l k =ᶠ[nhds x] lineHeight (l i)) ∧
    ∃ c, IsEdgePoints (turns l k) c := by
  have hk' : k < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  refine ⟨fun x y => ?_, continuous_lineLevel hk',
    fun x => ⟨exists_eventuallyEq_of_notMem_turns hk',
    fun ⟨i, hi⟩ h => mem_turns.1 h ⟨_, hi⟩⟩, exists_isEdgePoints _⟩
  rw [lineLevel_eq_iff hk', ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    Finset.coe_filter_univ, Finset.coe_filter_univ]

/-- **The `q`-simplification of a level** (p. 74). Let `P j` be a point in the interior of the edge
`j` of the level `k`, `0 ≤ j ≤ t`. The `q`-simplification is the polygonal line that is inscribed in
the level with the nodes `P 0, P q, P (2 q), …, P t`: it agrees with the level on the left of `P 0`
and on the right of `P t`, and it contains the segment between two consecutive nodes. It has at most
`⌈t / q⌉ + 1` nodes, hence at most `⌈t / q⌉ + 2` edges. -/
theorem page_74_simplification (hk : k < n) (hq : 2 ≤ q) {c : ℕ → ℝ}
    (hc : IsEdgePoints (turns l k) c) :
    (∀ x, x ∈ simplificationNodes c (turns l k).card q ↔
      ∃ j ≤ (turns l k).card, (q ∣ j ∨ j = (turns l k).card) ∧ c j = x) ∧
    (simplificationNodes c (turns l k).card q).card ≤ ((turns l k).card + q - 1) / q + 1 ∧
    Continuous (inscribed (lineLevel l k) (simplificationNodes c (turns l k).card q)) ∧
    (∀ x, x ≤ c 0 ∨ c (turns l k).card ≤ x →
      inscribed (lineLevel l k) (simplificationNodes c (turns l k).card q) x = lineLevel l k x) ∧
    ∀ i j, i < j → j ≤ i + q → q ∣ i → j ≤ (turns l k).card → (q ∣ j ∨ j = (turns l k).card) →
      ∃ ℓ, lineHeight ℓ (c i) = lineLevel l k (c i) ∧ lineHeight ℓ (c j) = lineLevel l k (c j) ∧
        ∀ x ∈ Set.Icc (c i) (c j),
          inscribed (lineLevel l k) (simplificationNodes c (turns l k).card q) x =
            lineHeight ℓ x := by
  have hk' : k < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hmono : ∀ i j, i ≤ j → j ≤ (turns l k).card → c i ≤ c j := fun i j hij hj => by
    rcases hij.eq_or_lt with rfl | h
    exacts [le_rfl, (hc.lt h hj).le]
  refine ⟨fun x => mem_simplificationNodes, card_simplificationNodes_le c _ (by omega),
    continuous_inscribed_lineLevel hk' _, fun x hx => ?_, fun i j hij hjq hi hj hj' => ?_⟩
  · rcases hx with hx | hx
    · refine inscribed_of_forall_le fun y hy => ?_
      obtain ⟨j, hj, -, rfl⟩ := mem_simplificationNodes.1 hy
      exact hx.trans (hmono 0 j (Nat.zero_le _) hj)
    · refine inscribed_of_forall_ge fun y hy => ?_
      obtain ⟨j, hj, -, rfl⟩ := mem_simplificationNodes.1 hy
      exact (hmono j _ hj le_rfl).trans hx
  · refine IsConsecutive.exists_inscribed_eq ⟨mem_simplificationNodes.2 ⟨i, by omega, .inl hi, rfl⟩,
      mem_simplificationNodes.2 ⟨j, hj, hj', rfl⟩, hc.lt hij hj, fun y hy h => ?_⟩ _
    obtain ⟨m, hm, hm', rfl⟩ := mem_simplificationNodes.1 hy
    have him : i < m := by
      by_contra! h1
      exact absurd (hmono m i h1 (by omega)) (not_le.2 h)
    refine hmono j m ?_ hm
    rcases hm' with hm' | rfl
    · have h1 := Nat.le_of_dvd (by omega) (Nat.dvd_sub hm' hi)
      omega
    · exact hj

/-- **Lemma 4.7.1** (p. 74). Let `n` lines in general position be given, `k < n`, and `q ≥ 2`, and
let `P j`, `0 ≤ j ≤ t`, be points in the interiors of the edges of the level `k`, with the abscissas
`c j`.

(i) The part of the level between `P j` and `P (j + q)` meets at most `q + 1` lines.

(ii) The segment between `P j` and `P (j + q)` meets at most `q + 1` lines.

(iii) The `q`-simplification of the level `k` lies between the levels `k - ⌈q / 2⌉` and
`k + ⌈q / 2⌉`, if these exist. For all `k`, at most `k + ⌈q / 2⌉` lines lie strictly below a point
of the simplification, and more than `k - ⌈q / 2⌉` lines lie below it or pass through it. -/
theorem lemma_4_7_1 (hl : LinesInGeneralPosition l) (hk : k < n) (hq : 2 ≤ q) {c : ℕ → ℝ}
    (hc : IsEdgePoints (turns l k) c) :
    (∀ j, j + q ≤ (turns l k).card → {i | ∃ x ∈ Set.Icc (c j) (c (j + q)),
      lineHeight (l i) x = lineLevel l k x}.ncard ≤ q + 1) ∧
    (∀ j, j + q ≤ (turns l k).card → {i | ∃ p ∈ segment ℝ (c j, lineLevel l k (c j))
      (c (j + q), lineLevel l k (c (j + q))), lineHeight (l i) p.1 = p.2}.ncard ≤ q + 1) ∧
    ∀ x, let y := inscribed (lineLevel l k) (simplificationNodes c (turns l k).card q) x
      (⌈(q : ℝ) / 2⌉₊ ≤ k → lineLevel l (k - ⌈(q : ℝ) / 2⌉₊) x ≤ y) ∧
      (k + ⌈(q : ℝ) / 2⌉₊ < n → y ≤ lineLevel l (k + ⌈(q : ℝ) / 2⌉₊) x) ∧
      {i | lineHeight (l i) x < y}.ncard ≤ k + ⌈(q : ℝ) / 2⌉₊ ∧
      k < {i | lineHeight (l i) x ≤ y}.ncard + ⌈(q : ℝ) / 2⌉₊ := by
  have hk' : k < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hN := hc.isNodeSet (q := q) (by omega)
  have hceil : ⌈(q : ℝ) / 2⌉₊ = (q + 1) / 2 := by
    rw [Nat.ceil_eq_iff (by omega)]
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1) / 2 = m := by omega
      rw [h1, Nat.cast_sub (by omega)]
      push_cast
      constructor <;> linarith
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1]
      push_cast
      constructor <;> linarith
  rw [hceil]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun x => ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩⟩
  · have h1 := card_touching_level_le_of_isEdgePoints hl hk' hc (Nat.le_add_right j q) hj
    rwa [Nat.add_sub_cancel_left] at h1
  · have h1 := card_segment_le_of_isEdgePoints hl hk' hc (Nat.le_add_right j q) hj
    rwa [Nat.add_sub_cancel_left] at h1
  · exact lineLevel_le_inscribed hl hk' hN h x
  · exact inscribed_le_lineLevel hl hN (by rwa [Fintype.card_fin]) x
  · have h1 := card_below_inscribed_le hl hk' hN x
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ] at h1
  · have h1 := lt_card_inscribed hl hk' hN x
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ] at h1

/-- **The trapezoids between simplified levels** (pp. 74–75). Let `n` lines in general position be
given, `q ≥ 2` and `i < q`, and let the level `j q + i` be replaced by its `q`-simplification, for
each `j` with `j q + i < n`. The polygonal lines are disjoint. The regions of their vertical
decomposition are generalized trapezoids with disjoint interiors that cover the plane, and the
interior of each of them meets at most `4 q + 2` lines. For some `i < q` the levels `j q + i` have
together at most `n (n - 1) / q` turns, and then there are at most `2 (n / q)² + 5 n / q + 6`
trapezoids. -/
theorem page_75_trapezoids (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) {c : ℕ → ℕ → ℝ}
    (hc : ∀ k, IsEdgePoints (turns l k) (c k)) :
    let P : ℕ → ℝ → ℝ := fun k =>
      inscribed (lineLevel l k) (simplificationNodes (c k) (turns l k).card q)
    (∀ k j, k + q ≤ j → j < n → ∀ x, P k x < P j x) ∧
    ∀ i < q, ∃ C : ChainSystem, C.m = numChains n q i ∧ (∀ j, C.φ j = P (j * q + i)) ∧
      (∀ j, C.N j = simplificationNodes (c (j * q + i)) (turns l (j * q + i)).card q) ∧
      (∀ Δ ∈ C.decomposition, (∃ L R g h, Δ = trapezoid L R g h ∧
          (openTrapezoid L R g h).Nonempty) ∧
        {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard ≤ 4 * q + 2) ∧
      (∀ p, ∃ Δ ∈ C.decomposition, p ∈ Δ) ∧ C.decomposition.PairwiseDisjoint interior ∧
      (q * ∑ j ∈ Finset.range (numChains n q i), (turns l (j * q + i)).card ≤ n * (n - 1) →
        (C.decomposition.ncard : ℝ) ≤ 2 * ((n : ℝ) / q) ^ 2 + 5 * ((n : ℝ) / q) + 6) := by
  have hN : ∀ k < Fintype.card (Fin n), IsNodeSet (turns l k)
      (simplificationNodes (c k) (turns l k).card q) q := fun k _ => (hc k).isNodeSet (by omega)
  refine ⟨fun k j hkj hj x => ?_, fun i hi => ⟨simplifiedChains hl hq hi hN, ?_, fun _ => rfl,
    fun _ => rfl, fun Δ hΔ => ⟨?_, card_meeting_le hl hq hi hN hΔ⟩,
    ChainSystem.exists_mem_decomposition _, ChainSystem.pairwiseDisjoint_decomposition _,
    fun h => ?_⟩⟩
  · have hj' : j < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
    exact inscribed_lt_inscribed hl hq hkj hj' (hN k (by omega)) (hN j hj') x
  · change numChains (Fintype.card (Fin n)) q i = _
    rw [Fintype.card_fin]
  · obtain ⟨-, -, L, R, g, h, h1, -, h2, -⟩ := ChainSystem.exists_eq_trapezoid hΔ
    exact ⟨L, R, g, h, h1, h2⟩
  · have h1 := ncard_simplifiedChains_le hl hq hi hN
      (fun k _ => card_simplificationNodes_le (c k) _ (by omega)) (by rwa [Fintype.card_fin])
    rwa [Fintype.card_fin] at h1

/-- **A group with few edges** (p. 74): for `n` different lines and `q ≥ 1` there is a residue `i <
q` such that the levels `j q + i` have together at most `n (n - 1) / q` turns. -/
theorem page_74_group (hl : Function.Injective l) (hq : 1 ≤ q) : ∃ i < q,
    q * ∑ j ∈ Finset.range (numChains n q i), (turns l (j * q + i)).card ≤ n * (n - 1) := by
  have h1 := exists_residue hl hq
  rwa [Fintype.card_fin] at h1

/-- **The cutting lemma for lines in general position** (pp. 74–75), with explicit constants. For
`n` nonvertical lines in general position and `r ≥ 1` the plane is divided into at most `256 r²`
generalized trapezoids with disjoint interiors, each of which meets at most `n / r` lines in its
interior, and there is a `1/r`-cutting with at most `512 r²` generalized triangles. -/
theorem page_75_cutting_general_position (hl : LinesInGeneralPosition l) {r : ℝ} (hr : 1 ≤ r) :
    (∃ 𝒯 : Set (Set (ℝ × ℝ)), 𝒯.Finite ∧ (𝒯.ncard : ℝ) ≤ 256 * r ^ 2 ∧
      (∀ Δ ∈ 𝒯, ∃ L R g h, Δ = trapezoid L R g h ∧ (openTrapezoid L R g h).Nonempty) ∧
      (∀ p, ∃ Δ ∈ 𝒯, p ∈ Δ) ∧ 𝒯.PairwiseDisjoint interior ∧
      ∀ Δ ∈ 𝒯, ({i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard : ℝ) ≤ n / r) ∧
    ∃ 𝒞 : Finset (Set (ℝ × ℝ)), IsCutting (lineSet l) Finset.univ r 𝒞 ∧
      (𝒞.card : ℝ) ≤ 512 * r ^ 2 ∧ (𝒞 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
  refine ⟨?_, exists_isCutting_of_linesInGeneralPosition hl hr⟩
  obtain ⟨𝒯, h1, h2, h3, h4, h5, h6⟩ := exists_trapezoids_of_linesInGeneralPosition hl hr
  refine ⟨𝒯, h1, h2, h3, h4, h5, fun Δ hΔ => ?_⟩
  have h7 := h6 Δ hΔ
  rwa [← Set.ncard_coe_finset, coe_lineConflicts, Fintype.card_fin] at h7

/-- **The reduction to general position** (p. 73). If for every family of `n` nonvertical lines in
general position there is a `1/r`-cutting with at most `N` generalized triangles and disjoint
interiors, then the same holds for every set of `n` lines in the plane. The lines may be parallel or
vertical, and more than two lines may pass through a point. -/
theorem page_73_reduction_to_general_position {r : ℝ} {N : ℕ}
    (H : ∀ l : Fin n → ℝ × ℝ, LinesInGeneralPosition l → ∃ 𝒞 : Finset (Set (ℝ × ℝ)),
      IsCutting (lineSet l) Finset.univ r 𝒞 ∧ 𝒞.card ≤ N ∧
        (𝒞 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior)
    (h : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ i, finrank ℝ (h i).direction = 1) :
    ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      IsCutting (fun i => (h i : Set (EuclideanSpace ℝ (Fin 2)))) Finset.univ r 𝒞 ∧ 𝒞.card ≤ N ∧
        (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior := by
  classical
  obtain ⟨g, hg⟩ := exists_forms_of_lines finrank_euclideanSpace_fin (Finset.univ.image h)
    fun ℓ hℓ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hℓ
      exact hh i
  have hg' := fun i => hg (h i) (Finset.mem_image_of_mem h (Finset.mem_univ i))
  obtain ⟨𝒞, h1, h2⟩ := exists_isCutting_of_forall_linesInGeneralPosition H
    finrank_euclideanSpace_fin (fun i => g (h i)) fun i => (hg' i).1
  exact ⟨𝒞, h1.congr_sets fun i _ => (hg' i).2, h2⟩

/-- **The cutting lemma 4.5.3 with an explicit constant** (pp. 66 and 73–75), by the proof with
simplified levels: for every set of `n` lines in the plane and every `r ≥ 1` there is a
`1/r`-cutting with at most `512 r²` generalized triangles, whose interiors are disjoint. -/
theorem lemma_4_5_3_explicit (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      IsCutting (fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) =>
        (ℓ : Set (EuclideanSpace ℝ (Fin 2)))) L r 𝒞 ∧ (𝒞.card : ℝ) ≤ 512 * r ^ 2 ∧
      (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior := by
  obtain ⟨g, hg⟩ := exists_forms_of_lines finrank_euclideanSpace_fin L hL
  obtain ⟨𝒞, h1, h2⟩ := exists_isCutting_lines finrank_euclideanSpace_fin g L
    (fun ℓ hℓ => (hg ℓ hℓ).1) hr
  exact ⟨𝒞, h1.congr_sets fun ℓ hℓ => (hg ℓ hℓ).2, h2⟩

end LecturesOnDiscreteGeometry
