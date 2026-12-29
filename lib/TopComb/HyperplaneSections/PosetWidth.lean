module

public import Mathlib.Combinatorics.KatonaCircle
public import TopComb.HyperplaneSections.CubeLevels
public import TopComb.HyperplaneSections.ONeilPoset

/-!
# The width of O'Neil's poset and its largest antichains

A numbering of the coordinates gives a maximal increasing path in the `d`-cube, and an antichain in
the extended poset of O'Neil contains at most one vertex or edge of the path. Counting the paths
through each vertex and each edge gives the width of the poset and the largest antichains.

* `TopComb.HyperplaneSections.edgeLevel d i`: the edges whose upper ends have `i` entries one.
* `TopComb.HyperplaneSections.isGreatest_ncard_antichain`: **the width is
  `⌈d / 2⌉ binom d ⌊d / 2⌋`**, for `d ≥ 1`.
* `TopComb.HyperplaneSections.antichain_odd_iff`: for odd `d ≥ 3` the only largest antichain
  consists of the edges between the two middle levels.
* `TopComb.HyperplaneSections.antichain_even_iff`: for even `d ≥ 4` the largest antichains are given
  by the sets `U` of vertices of the middle level: they consist of the edges that go up from the
  vertices in `U` and the edges that go down from the other vertices of the middle level.
* `TopComb.HyperplaneSections.isGreatest_ncard_antichain_slicingPoset`: the width of the slicing
  poset of the cube for a functional without zero coefficients.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Lemma 5.7.
* P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Math. 1 (1971), 193–195.
-/

@[expose] public section

open Finset Nat

namespace TopComb.HyperplaneSections

variable {d m : ℕ} {S : Finset (Fin d)} {i j : Fin d} {f : Numbering (Fin d)} {p q : ONeilPoset d}
  {A : Set (ONeilPoset d)}

/-! ### Numberings and prefixes -/

private theorem isPrefix_insert_iff (hf : f.IsPrefix S) (hi : i ∉ S) :
    f.IsPrefix (insert i S) ↔ (f i : ℕ) = #S := by
  have h1 : ¬ (f i : ℕ) < #S := fun h => hi ((hf i).2 h)
  constructor
  · intro h
    have h2 := (h i).1 (mem_insert_self i S)
    rw [card_insert_of_notMem hi] at h2
    omega
  · intro h x
    rw [card_insert_of_notMem hi, mem_insert, hf x]
    by_cases hx : x = i
    · subst hx
      simp [h]
    · have h2 : (f x : ℕ) ≠ #S := fun h2 => hx (f.injective (Fin.ext (h2.trans h.symm)))
      simp only [hx, false_or]
      omega

private theorem eq_of_isPrefix {T : Finset (Fin d)} (hS : f.IsPrefix S) (hT : f.IsPrefix T)
    (h : #S = #T) : S = T :=
  (hS.subset_of_card_le_card hT h.le).antisymm (hT.subset_of_card_le_card hS h.ge)

private theorem card_fiber_eq (hi : i ∉ S) (hj : j ∉ S) :
    #{f ∈ Numbering.prefixed S | (f i : ℕ) = #S} =
      #{f ∈ Numbering.prefixed S | (f j : ℕ) = #S} := by
  have key {i j : Fin d} (hi : i ∉ S) (hj : j ∉ S) (f : Numbering (Fin d))
      (hf : f ∈ ({f ∈ Numbering.prefixed S | (f i : ℕ) = #S} : Finset _)) :
      (Equiv.swap i j).trans f ∈ ({f ∈ Numbering.prefixed S | (f j : ℕ) = #S} : Finset _) := by
    rw [mem_filter, Numbering.mem_prefixed] at hf ⊢
    refine ⟨fun x => ?_, by simpa using hf.2⟩
    rw [Equiv.trans_apply, ← hf.1]
    by_cases hx : x = i
    · subst hx; simp [hi, hj]
    by_cases hx' : x = j
    · subst hx'; simp [hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  refine card_nbij' (fun f => (Equiv.swap i j).trans f) (fun f => (Equiv.swap i j).trans f)
    (key hi hj) (fun f hf => ?_) (fun f _ => ?_) fun f _ => ?_
  · rw [Equiv.swap_comm]
    exact key hj hi f hf
  · ext x
    simp
  · ext x
    simp

/-- The numberings whose paths contain a given edge. -/
private theorem card_prefixed_inter (hi : i ∉ S) :
    #(Numbering.prefixed S ∩ Numbering.prefixed (insert i S)) = (#S)! * (d - 1 - #S)! := by
  have h0 : #S < d := by
    simpa using card_lt_univ_of_notMem hi
  have h1 : Numbering.prefixed S ∩ Numbering.prefixed (insert i S) =
      {f ∈ Numbering.prefixed S | (f i : ℕ) = #S} := by
    ext f
    rw [mem_inter, mem_filter, Numbering.mem_prefixed, Numbering.mem_prefixed]
    exact and_congr_right fun hf => isPrefix_insert_iff hf hi
  have h2 : #S < Fintype.card (Fin d) := by simpa using h0
  have h3 : #(Numbering.prefixed S) =
      ∑ j ∈ Sᶜ, #{f ∈ Numbering.prefixed S | f.symm ⟨#S, h2⟩ = j} := by
    refine card_eq_sum_card_fiberwise fun f hf => ?_
    have hf := Numbering.mem_prefixed.1 hf
    simp only [coe_compl, Set.mem_compl_iff, mem_coe]
    rw [hf]
    simp
  have h4 : ∀ j ∈ Sᶜ, #{f ∈ Numbering.prefixed S | f.symm ⟨#S, h2⟩ = j} =
      #(Numbering.prefixed S ∩ Numbering.prefixed (insert i S)) := by
    intro j hj
    rw [h1, card_fiber_eq hi (mem_compl.1 hj)]
    congr 1
    refine filter_congr fun f _ => ?_
    rw [Equiv.symm_apply_eq, Fin.ext_iff, eq_comm]
  rw [sum_congr rfl h4, sum_const, card_compl, Numbering.card_prefixed, smul_eq_mul] at h3
  simp only [Fintype.card_fin] at h3
  obtain ⟨k, hk⟩ : ∃ k, d - #S = k + 1 := ⟨d - #S - 1, by omega⟩
  rw [show d - 1 - #S = k by omega]
  rw [hk, factorial_succ] at h3
  refine Nat.eq_of_mul_eq_mul_left (succ_pos k) ?_
  rw [Nat.succ_eq_add_one, ← h3]
  ring

/-- The numberings whose paths contain the vertex or the edge `p`. -/
private def through (p : ONeilPoset d) : Finset (Numbering (Fin d)) :=
  Numbering.prefixed p.lower ∩ Numbering.prefixed p.upper

private theorem mem_through : f ∈ through p ↔ f.IsPrefix p.lower ∧ f.IsPrefix p.upper := by
  rw [through, mem_inter, Numbering.mem_prefixed, Numbering.mem_prefixed]

private theorem card_upper_of_covBy (h : p.lower ⋖ p.upper) : #p.upper = #p.lower + 1 := by
  obtain ⟨i, hi, h⟩ := Finset.covBy_iff_exists_insert.1 h
  rw [← h, card_insert_of_notMem hi]

private theorem comparable (hp : f ∈ through p) (hq : f ∈ through q) : p ≤ q ∨ q ≤ p := by
  rw [mem_through] at hp hq
  by_cases h1 : #p.upper ≤ #q.lower
  · exact Or.inl (Or.inr (hp.2.subset_of_card_le_card hq.1 h1))
  by_cases h2 : #q.upper ≤ #p.lower
  · exact Or.inr (Or.inr (hq.2.subset_of_card_le_card hp.1 h2))
  left
  left
  have h3 : #p.upper = #p.lower ∨ #p.upper = #p.lower + 1 :=
    p.eq_or_covBy.imp (fun h => by rw [h]) card_upper_of_covBy
  have h4 : #q.upper = #q.lower ∨ #q.upper = #q.lower + 1 :=
    q.eq_or_covBy.imp (fun h => by rw [h]) card_upper_of_covBy
  exact ONeilPoset.ext (eq_of_isPrefix hp.1 hq.1 (by omega)) (eq_of_isPrefix hp.2 hq.2 (by omega))

/-! ### The number of paths through a vertex or an edge -/

private theorem choose_lt_choose_middle {n k : ℕ} (hk : k ≤ n) (h1 : k ≠ n / 2)
    (h2 : k ≠ (n + 1) / 2) : n.choose k < n.choose (n / 2) := by
  have key {k : ℕ} (hk : k + 1 ≤ n / 2) : n.choose k < n.choose (n / 2) := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_middle (k + 1) _)
    have h3 := Nat.choose_succ_right_eq n k
    have h4 : 0 < n.choose k := Nat.choose_pos (by omega)
    by_contra! h5
    have h6 := Nat.mul_le_mul_right (k + 1) h5
    rw [h3] at h6
    have h7 := Nat.le_of_mul_le_mul_left h6 h4
    omega
  rcases lt_or_ge k (n / 2) with h | h
  · exact key h
  · rw [← Nat.choose_symm hk]
    exact key (by omega)

private theorem card_through_edge (h : p.lower ⋖ p.upper) :
    #(through p) * (d * (d - 1).choose #p.lower) = d ! := by
  obtain ⟨i, hi, h⟩ := Finset.covBy_iff_exists_insert.1 h
  have h0 : #p.lower < d := by simpa using card_lt_univ_of_notMem hi
  rw [through, ← h, card_prefixed_inter hi]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, factorial_succ,
    ← Nat.choose_mul_factorial_mul_factorial (by omega : #p.lower ≤ n)]
  ring

private theorem card_through_vertex (h : p.lower = p.upper) :
    #(through p) * d.choose #p.lower = d ! := by
  rw [through, ← h, inter_self, Numbering.card_prefixed, Fintype.card_fin,
    ← Nat.choose_mul_factorial_mul_factorial (show #p.lower ≤ d by
      simpa using card_le_univ p.lower)]
  ring

/-- **The edges at the level `i`**, denoted by `E_i` in arXiv:2412.12419, Lemma 5.7: the edges whose
upper ends have `i` entries one. -/
def edgeLevel (d i : ℕ) : Set (ONeilPoset d) := {p | #p.lower + 1 = i ∧ #p.upper = i}

private theorem covBy_of_mem_edgeLevel {i : ℕ} (h : p ∈ edgeLevel d i) : p.lower ⋖ p.upper :=
  p.eq_or_covBy.resolve_left fun h1 => by
    have h2 := h.1
    have h3 := h.2
    rw [← h1] at h3
    omega

private theorem maxCubeCut_eq (hd : 1 ≤ d) :
    maxCubeCut d = d * (d - 1).choose ((d - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact maxCubeCut_succ n

private theorem card_through_central {i : ℕ} (hp : p ∈ edgeLevel d i)
    (hi : i = (d + 1) / 2 ∨ i = d / 2 + 1) : #(through p) * maxCubeCut d = d ! := by
  have h := covBy_of_mem_edgeLevel hp
  have h0 : #p.upper ≤ d := by simpa using card_le_univ p.upper
  have h1 := hp.1
  have h2 := hp.2
  rw [← card_through_edge h, maxCubeCut_eq (by omega)]
  congr 2
  rcases hi with hi | hi
  · congr 1
    omega
  · rw [← Nat.choose_symm (by omega : #p.lower ≤ d - 1)]
    congr 1
    omega

/-- Every vertex and every edge is contained in at least as many paths as an edge at a central
level. For `d ≥ 3` this is strict for the vertices and the other edges. -/
private theorem le_card_through (hd : 1 ≤ d) (p : ONeilPoset d) :
    d ! ≤ #(through p) * maxCubeCut d ∧ (3 ≤ d → #(through p) * maxCubeCut d = d ! →
      p ∈ edgeLevel d ((d + 1) / 2) ∪ edgeLevel d (d / 2 + 1)) := by
  have hpos : 0 < #(through p) := by
    refine Nat.pos_of_ne_zero fun h => (factorial_pos d).ne' ?_
    rcases p.eq_or_covBy with h1 | h1
    · rw [← card_through_vertex h1, h, zero_mul]
    · rw [← card_through_edge h1, h, zero_mul]
  rcases p.eq_or_covBy with h | h
  · rw [← card_through_vertex h, maxCubeCut_eq hd]
    have h1 : d.choose #p.lower ≤ 2 * (d - 1).choose ((d - 1) / 2) := by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      cases #p.lower with
      | zero =>
        have : 0 < n.choose (n / 2) := Nat.choose_pos (by omega)
        rw [Nat.choose_zero_right]
        omega
      | succ k =>
        have h1 := Nat.choose_le_middle k n
        have h2 := Nat.choose_le_middle (k + 1) n
        rw [Nat.choose_succ_succ']
        omega
    constructor
    · refine Nat.mul_le_mul_left _ ?_
      rcases hd.eq_or_lt with rfl | hd
      · have h2 : #p.lower ≤ 1 := by simpa using card_le_univ p.lower
        interval_cases #p.lower <;> simp
      · exact h1.trans (Nat.mul_le_mul_right _ hd)
    · intro hd h2
      have h3 := Nat.eq_of_mul_eq_mul_left hpos h2
      have h4 : 0 < (d - 1).choose ((d - 1) / 2) := Nat.choose_pos (by omega)
      have h5 := Nat.mul_le_mul_right ((d - 1).choose ((d - 1) / 2)) hd
      omega
  · have h0 := card_upper_of_covBy h
    have h1 : #p.upper ≤ d := by simpa using card_le_univ p.upper
    rw [← card_through_edge h, maxCubeCut_eq hd]
    refine ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)),
      fun _ h2 => ?_⟩
    have h3 := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.eq_of_mul_eq_mul_left hpos h2)
    by_contra h4
    refine (choose_lt_choose_middle (n := d - 1) (k := #p.lower) (by omega) ?_ ?_).ne h3.symm
    · exact fun h5 => h4 (Or.inl ⟨by omega, by omega⟩)
    · exact fun h5 => h4 (Or.inr ⟨by omega, by omega⟩)

/-! ### Antichains -/

private theorem sum_card_through (hA : IsAntichain (· ≤ ·) A) :
    ∑ p ∈ A.toFinite.toFinset, #(through p) = #(A.toFinite.toFinset.biUnion through) := by
  refine (card_biUnion fun p hp q hq hpq => ?_).symm
  rw [mem_coe, Set.Finite.mem_toFinset] at hp hq
  refine disjoint_left.2 fun f h1 h2 => ?_
  exact (comparable h1 h2).elim (hA hp hq hpq) (hA hq hp hpq.symm)

private theorem card_univ_numbering : #(univ : Finset (Numbering (Fin d))) = d ! := by
  rw [Finset.card_univ, Fintype.card_numbering, Fintype.card_fin]

/-- **The bound for antichains.** -/
theorem ncard_le_maxCubeCut_of_isAntichain (hd : 1 ≤ d) (hA : IsAntichain (· ≤ ·) A) :
    A.ncard ≤ maxCubeCut d := by
  rw [Set.ncard_eq_toFinset_card A]
  refine Nat.le_of_mul_le_mul_right ?_ (factorial_pos d)
  calc #A.toFinite.toFinset * d ! ≤ ∑ p ∈ A.toFinite.toFinset, #(through p) * maxCubeCut d := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun p _ => (le_card_through hd p).1
    _ ≤ maxCubeCut d * d ! := by
        rw [← sum_mul, sum_card_through hA, mul_comm]
        exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq
          (Finset.card_univ.symm.trans card_univ_numbering))

private theorem of_ncard_eq (hd : 3 ≤ d) (hA : IsAntichain (· ≤ ·) A)
    (h : A.ncard = maxCubeCut d) :
    A ⊆ edgeLevel d ((d + 1) / 2) ∪ edgeLevel d (d / 2 + 1) ∧ ∀ f, ∃ p ∈ A, f ∈ through p := by
  rw [Set.ncard_eq_toFinset_card A] at h
  have h1 : ∑ _p ∈ A.toFinite.toFinset, d ! ≤
      ∑ p ∈ A.toFinite.toFinset, #(through p) * maxCubeCut d :=
    sum_le_sum fun p _ => (le_card_through (by omega) p).1
  have h2 : #(A.toFinite.toFinset.biUnion through) ≤ d ! :=
    (card_le_univ _).trans_eq (Finset.card_univ.symm.trans card_univ_numbering)
  have h3 : ∑ p ∈ A.toFinite.toFinset, #(through p) * maxCubeCut d =
      #(A.toFinite.toFinset.biUnion through) * maxCubeCut d := by
    rw [← sum_mul, sum_card_through hA]
  have h4 : ∑ _p ∈ A.toFinite.toFinset, d ! = d ! * maxCubeCut d := by
    rw [sum_const, smul_eq_mul, h, mul_comm]
  have h5 : 0 < maxCubeCut d := by
    rw [maxCubeCut_eq (by omega)]
    exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have h6 : #(A.toFinite.toFinset.biUnion through) = d ! := by
    refine le_antisymm h2 (Nat.le_of_mul_le_mul_right ?_ h5)
    rw [← h3, ← h4]
    exact h1
  constructor
  · intro p hp
    refine (le_card_through (by omega) p).2 hd ?_
    have h7 : ∑ _p ∈ A.toFinite.toFinset, d ! =
        ∑ p ∈ A.toFinite.toFinset, #(through p) * maxCubeCut d := by rw [h3, h4, h6]
    exact ((sum_eq_sum_iff_of_le fun p _ => (le_card_through (by omega) p).1).1 h7 p
      (by simpa using hp)).symm
  · intro f
    have h7 := eq_univ_of_card _ (h6.trans (card_univ_numbering.symm.trans Finset.card_univ))
    simpa using h7.symm.subset (mem_univ f)

private theorem ncard_eq_of_forall (hA : IsAntichain (· ≤ ·) A)
    (h1 : A ⊆ edgeLevel d ((d + 1) / 2) ∪ edgeLevel d (d / 2 + 1))
    (h2 : ∀ f, ∃ p ∈ A, f ∈ through p) : A.ncard = maxCubeCut d := by
  have h3 : ∑ p ∈ A.toFinite.toFinset, #(through p) * maxCubeCut d =
      ∑ _p ∈ A.toFinite.toFinset, d ! := by
    refine sum_congr rfl fun p hp => ?_
    rcases h1 ((Set.Finite.mem_toFinset _).1 hp) with h | h
    · exact card_through_central h (Or.inl rfl)
    · exact card_through_central h (Or.inr rfl)
  have h4 : A.toFinite.toFinset.biUnion through = univ := eq_univ_of_forall fun f => by
    simpa using h2 f
  rw [← sum_mul, sum_card_through hA, h4, card_univ_numbering, sum_const, smul_eq_mul,
    mul_comm] at h3
  rw [Set.ncard_eq_toFinset_card A]
  exact (Nat.eq_of_mul_eq_mul_right (factorial_pos d) h3).symm

/-- The edge of the path of a numbering at a given level. -/
private theorem exists_mem_edgeLevel (f : Numbering (Fin d)) {k : ℕ} (hk : k < d) :
    ∃ p ∈ edgeLevel d (k + 1), f ∈ through p := by
  have hcard {j : ℕ} (hj : j ≤ d) : #{x | (f x : ℕ) < j} = j := by
    rw [← card_map f.toEmbedding]
    have h1 : (univ.filter fun x => (f x : ℕ) < j).map f.toEmbedding =
        univ.filter fun y : Fin (Fintype.card (Fin d)) => (y : ℕ) < j := by
      ext y
      simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    rw [h1, Fin.card_filter_val_lt, Fintype.card_fin]
    omega
  have hpre {j : ℕ} (hj : j ≤ d) : f.IsPrefix {x | (f x : ℕ) < j} := fun x => by
    rw [hcard hj]
    simp
  have h1 : (univ.filter fun x => (f x : ℕ) < k) ⋖ univ.filter fun x => (f x : ℕ) < k + 1 := by
    refine Finset.covBy_iff_exists_insert.2 ⟨f.symm ⟨k, by simpa using hk⟩, by simp, ?_⟩
    ext x
    simp only [mem_insert, mem_filter, mem_univ, true_and, Equiv.eq_symm_apply, Fin.ext_iff]
    omega
  exact ⟨⟨(_, _), h1.wcovBy⟩, ⟨congrArg (· + 1) (hcard hk.le), hcard hk⟩,
    mem_through.2 ⟨hpre hk.le, hpre hk⟩⟩

private theorem eq_of_mem_edgeLevel {i : ℕ} (hp : p ∈ edgeLevel d i) (hq : q ∈ edgeLevel d i)
    (h1 : f ∈ through p) (h2 : f ∈ through q) : p = q := by
  rw [mem_through] at h1 h2
  have h3 := hp.1
  have h4 := hq.1
  exact ONeilPoset.ext (eq_of_isPrefix h1.1 h2.1 (by omega))
    (eq_of_isPrefix h1.2 h2.2 (hp.2.trans hq.2.symm))

private theorem through_nonempty (h : p.lower ⋖ p.upper) : (through p).Nonempty := by
  rw [← card_pos]
  refine Nat.pos_of_ne_zero fun h1 => (factorial_pos d).ne' ?_
  rw [← card_through_edge h, h1, zero_mul]

theorem isAntichain_edgeLevel (d i : ℕ) : IsAntichain (· ≤ ·) (edgeLevel d i) := by
  rintro p hp q hq hpq (h | h)
  · exact hpq h
  · have h1 := card_le_card h
    have h2 := hp.2
    have h3 := hq.1
    omega

/-- **The largest antichains for odd `d`** (arXiv:2412.12419, Lemma 5.7): for `d = 2 m + 1 ≥ 3` the
only largest antichain consists of the edges at the level `m + 1 = ⌈d / 2⌉`. -/
theorem antichain_odd_iff (hm : 1 ≤ m) {A : Set (ONeilPoset (2 * m + 1))} :
    IsAntichain (· ≤ ·) A ∧ A.ncard = maxCubeCut (2 * m + 1) ↔
      A = edgeLevel (2 * m + 1) (m + 1) := by
  have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have e2 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  constructor
  · rintro ⟨hA, h⟩
    obtain ⟨h1, h2⟩ := of_ncard_eq (by omega) hA h
    rw [e1, e2, Set.union_self] at h1
    refine h1.antisymm fun p hp => ?_
    obtain ⟨f, hf⟩ := through_nonempty (covBy_of_mem_edgeLevel hp)
    obtain ⟨q, hq, hfq⟩ := h2 f
    rwa [eq_of_mem_edgeLevel hp (h1 hq) hf hfq]
  · rintro rfl
    refine ⟨isAntichain_edgeLevel _ _, ncard_eq_of_forall (isAntichain_edgeLevel _ _)
      (by rw [e1, e2, Set.union_self]) fun f => exists_mem_edgeLevel f (by omega)⟩

/-- Let `d = 2 m` and let `U` be a set of vertices. The **central antichain** consists of the edges
that go up from the vertices in `U` at the level `m` and the edges that go down from the other
vertices at this level. -/
def centralAntichain (m : ℕ) (U : Set (Finset (Fin (2 * m)))) : Set (ONeilPoset (2 * m)) :=
  {p ∈ edgeLevel (2 * m) m | p.upper ∉ U} ∪ {p ∈ edgeLevel (2 * m) (m + 1) | p.lower ∈ U}

theorem isAntichain_centralAntichain (m : ℕ) (U : Set (Finset (Fin (2 * m)))) :
    IsAntichain (· ≤ ·) (centralAntichain m U) := by
  rintro p hp q hq hpq (h | h)
  · exact hpq h
  · have h1 := card_le_card h
    rcases hp with ⟨⟨h2, h3⟩, h4⟩ | ⟨⟨h2, h3⟩, h4⟩ <;>
      rcases hq with ⟨⟨h5, h6⟩, h7⟩ | ⟨⟨h5, h6⟩, h7⟩
    · omega
    · exact h4 (eq_of_subset_of_card_le h (by omega) ▸ h7)
    · omega
    · omega

/-- The central antichains have the maximal number of elements. -/
theorem ncard_centralAntichain (hm : 1 ≤ m) (U : Set (Finset (Fin (2 * m)))) :
    (centralAntichain m U).ncard = maxCubeCut (2 * m) := by
  have e1 : (2 * m + 1) / 2 = m := by omega
  have e2 : 2 * m / 2 + 1 = m + 1 := by omega
  refine ncard_eq_of_forall (isAntichain_centralAntichain m U) ?_ fun f => ?_
  · rw [e1, e2]
    exact Set.union_subset_union (Set.sep_subset _ _) (Set.sep_subset _ _)
  · obtain ⟨p, hp, hfp⟩ := exists_mem_edgeLevel f (k := m) (by omega)
    by_cases h : p.lower ∈ U
    · exact ⟨p, Or.inr ⟨hp, h⟩, hfp⟩
    · obtain ⟨q, hq, hfq⟩ := exists_mem_edgeLevel f (k := m - 1) (by omega)
      rw [Nat.sub_add_cancel hm] at hq
      refine ⟨q, Or.inl ⟨hq, ?_⟩, hfq⟩
      have h1 := hp.1
      rwa [eq_of_isPrefix (mem_through.1 hfq).2 (mem_through.1 hfp).1 (hq.2.trans (by omega))]

/-- **The largest antichains for even `d`** (arXiv:2412.12419, Lemma 5.7): for `d = 2 m ≥ 4` the
largest antichains are the central antichains. In particular they consist of edges at the levels `m`
and `m + 1`. For `d = 2` also the two vertices of the middle level form a largest antichain. -/
theorem antichain_even_iff (hm : 2 ≤ m) {A : Set (ONeilPoset (2 * m))} :
    IsAntichain (· ≤ ·) A ∧ A.ncard = maxCubeCut (2 * m) ↔ ∃ U, A = centralAntichain m U := by
  have e1 : (2 * m + 1) / 2 = m := by omega
  have e2 : 2 * m / 2 + 1 = m + 1 := by omega
  constructor
  · rintro ⟨hA, h⟩
    obtain ⟨h1, h2⟩ := of_ncard_eq (by omega) hA h
    rw [e1, e2] at h1
    -- an edge that ends at the middle level and an edge that begins there
    have key {p q : ONeilPoset (2 * m)} (hp : p ∈ A) (hq : q ∈ A)
        (hp' : p ∈ edgeLevel (2 * m) m) (hq' : q ∈ edgeLevel (2 * m) (m + 1)) :
        p.upper ≠ q.lower := fun h3 => by
      refine hA hp hq ?_ (Or.inr h3.le)
      rintro rfl
      have h4 := hp'.2.symm.trans hq'.2
      omega
    refine ⟨{v | ∃ q ∈ A, q ∈ edgeLevel (2 * m) (m + 1) ∧ q.lower = v}, Set.Subset.antisymm ?_ ?_⟩
    · intro p hp
      rcases h1 hp with h3 | h3
      · refine Or.inl ⟨h3, ?_⟩
        rintro ⟨q, hq, hq', h4⟩
        exact key hp hq h3 hq' h4.symm
      · exact Or.inr ⟨h3, p, hp, h3, rfl⟩
    · rintro p (⟨hp, hpU⟩ | ⟨hp, hpU⟩)
      · obtain ⟨f, hf⟩ := through_nonempty (covBy_of_mem_edgeLevel hp)
        obtain ⟨q, hq, hfq⟩ := h2 f
        rcases h1 hq with h3 | h3
        · rwa [eq_of_mem_edgeLevel hp h3 hf hfq]
        · refine absurd ⟨q, hq, h3, ?_⟩ hpU
          have h4 := hp.2
          have h5 := h3.1
          exact eq_of_isPrefix (mem_through.1 hfq).1 (mem_through.1 hf).2 (by omega)
      · obtain ⟨f, hf⟩ := through_nonempty (covBy_of_mem_edgeLevel hp)
        obtain ⟨q, hq, hfq⟩ := h2 f
        rcases h1 hq with h3 | h3
        · obtain ⟨r, hr, hr', h4⟩ := hpU
          refine absurd ?_ (key hq hr h3 hr')
          rw [h4]
          have h5 := hp.1
          have h6 := h3.2
          exact eq_of_isPrefix (mem_through.1 hfq).2 (mem_through.1 hf).1 (by omega)
        · rwa [eq_of_mem_edgeLevel hp h3 hf hfq]
  · rintro ⟨U, rfl⟩
    exact ⟨isAntichain_centralAntichain m U, ncard_centralAntichain (by omega) U⟩

/-- **The width of O'Neil's poset** (arXiv:2412.12419, Lemma 5.7) is `⌈d / 2⌉ binom d ⌊d / 2⌋`. -/
theorem isGreatest_ncard_antichain (hd : 1 ≤ d) :
    IsGreatest {n | ∃ A : Set (ONeilPoset d), IsAntichain (· ≤ ·) A ∧ A.ncard = n}
      (maxCubeCut d) := by
  constructor
  · rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · exact ⟨_, isAntichain_centralAntichain m ∅, ncard_centralAntichain (by omega) ∅⟩
    · refine ⟨_, isAntichain_edgeLevel _ (m + 1), ncard_eq_of_forall
        (isAntichain_edgeLevel _ _) ?_ fun f => exists_mem_edgeLevel f (by omega)⟩
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      exact Set.subset_union_left
  · rintro n ⟨A, hA, rfl⟩
    exact ncard_le_maxCubeCut_of_isAntichain hd hA

/-- **The width of the slicing poset of the cube** for a functional without zero coefficients, for
example the sum of the coordinates (arXiv:2412.12419, Lemma 5.7). -/
theorem isGreatest_ncard_antichain_slicingPoset (hd : 1 ≤ d) {l : (Fin d → ℝ) →ₗ[ℝ] ℝ}
    (hl : ∀ i, l (Pi.single i 1) ≠ 0) :
    IsGreatest {n | ∃ A : Set (SlicingPoset (Set.Icc (0 : Fin d → ℝ) 1) l),
      IsAntichain (· ≤ ·) A ∧ A.ncard = n} (maxCubeCut d) := by
  convert isGreatest_ncard_antichain hd using 1
  ext n
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, hA.image_iso (oneilIso l hl).symm, Set.ncard_image_of_injective _
      (oneilIso l hl).symm.injective⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, hA.image_iso (oneilIso l hl), Set.ncard_image_of_injective _
      (oneilIso l hl).injective⟩

end TopComb.HyperplaneSections
