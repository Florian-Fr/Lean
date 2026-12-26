module

public import TopComb.Subdivisions.TamariLattice

/-!
# Loday's coordinates and the Tamari order as an order from a linear functional

`TopComb.Polytopes.triangulationEquiv` assigns to each triangulation of the polygon with the
vertices `0, …, m + 1` a vertex of Loday's associahedron in `ℝᵐ`.

* `triangulationEquiv_apply`: **Loday's coordinates**. For `1 ≤ j ≤ m` let `(l, j, r)` be the
  triangle of the triangulation with `l < j < r`. The coordinate with the number `j` is
  `(j - l) (r - j)`.
* `isUpFlip_iff_lt`: **the Tamari order comes from a linear functional**. Let
  `c 0 > c 1 > ⋯ > c (m - 1)`. For the two ends of an edge of the associahedron, the functional
  `∑ c i x i` is larger at `N` than at `M` if and only if `N` is obtained from `M` by a flip that
  goes up in the Tamari order.
* `le_iff_reflTransGen_lt`: `M ≤ N` holds in the Tamari lattice if and only if there is a path of
  edges from `M` to `N` on which the functional increases.

## References

* J.-L. Loday, *Realization of the Stasheff polytope*.
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset TopComb.Polytopes

namespace TopComb.Subdivisions

variable {m : ℕ}

/-! ### The number of intervals -/

/-- The sum of the lower bounds that belong to a chord `(a, b)` is `(b - a) (b - a - 1) / 2`. -/
theorem tubeBound_intervals {a b : ℕ} (hab : a < b) (hb : b ≤ m + 1) :
    tubeBound (intervals m) (chordInterval m (a, b)) = ((b : ℝ) - a) * (b - a - 1) / 2 := by
  classical
  have h1 : #((intervals m).filter (· ⊆ chordInterval m (a, b))) =
      #((Finset.range (b - a)).sigma fun k => Finset.range k) := by
    symm
    refine card_bij (fun p _ => chordInterval m (a + p.2, a + p.1 + 1)) (fun p hp => ?_)
      (fun p hp q hq h => ?_) fun I hI => ?_
    · simp only [mem_sigma, Finset.mem_range] at hp
      refine mem_filter.2 ⟨chordInterval_mem_intervals (by simp only; omega) (by simp only; omega),
        fun i hi => ?_⟩
      rw [mem_chordInterval] at hi ⊢
      simp only at hi ⊢
      omega
    · simp only [mem_sigma, Finset.mem_range] at hp hq
      have h := chordInterval_injective (by simp only; omega) (by simp only; omega)
          (by simp only; omega)
        (by simp only; omega) h
      have h2 := congrArg Prod.fst h
      have h3 := congrArg Prod.snd h
      simp only at h2 h3
      obtain ⟨k, l⟩ := p
      obtain ⟨k', l'⟩ := q
      simp only at h2 h3
      obtain rfl : k = k' := by omega
      obtain rfl : l = l' := by omega
      rfl
    · obtain ⟨hI1, hI2⟩ := mem_filter.1 hI
      obtain ⟨p, hp1, hp2, rfl⟩ : ∃ p : ℕ × ℕ, p.1 + 2 ≤ p.2 ∧ p.2 < m + 2 ∧ chordInterval m p = I := by
        by_cases h : I = univ
        · refine ⟨(0, m + 1), ?_, by simp only; omega, h ▸ chordInterval_root⟩
          obtain ⟨i, -⟩ := (mem_intervals.1 hI1).1
          have := i.2
          simp only
          omega
        · obtain ⟨p, hp⟩ := (diagonalEquivTube m).surjective ⟨I, hI1, h⟩
          exact ⟨p.1, p.2.1, p.2.2.1, (coe_diagonalEquivTube p).symm.trans (congrArg Subtype.val hp)⟩
      have h1 := mem_chordInterval.1 (hI2 (mem_chordInterval.2 ⟨le_rfl, hp1⟩ :
        (⟨p.1, by omega⟩ : Fin m) ∈ chordInterval m p))
      have h2 := mem_chordInterval.1 (hI2 (mem_chordInterval.2
          ⟨by simp only; omega, by simp only; omega⟩ :
        (⟨p.2 - 2, by omega⟩ : Fin m) ∈ chordInterval m p))
      simp only at h1 h2
      refine ⟨⟨p.2 - a - 1, p.1 - a⟩, by simp only [mem_sigma, Finset.mem_range]; omega, ?_⟩
      congr 1
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  rw [tubeBound, h1, card_sigma]
  simp only [card_range]
  have h2 := sum_range_id_mul_two (b - a)
  have h3 : ((∑ i ∈ Finset.range (b - a), i : ℕ) : ℝ) * 2 = ((b - a : ℕ) : ℝ) *
      ((b - a - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [Nat.cast_sub (by omega : 1 ≤ b - a), Nat.cast_sub hab.le] at h3
  push_cast at h3 ⊢
  linarith

/-! ### The left ends of the triangles -/

namespace BracketVector

variable (r : BracketVector m) {a b c d j : ℕ}

/-- The left end of the triangle of the triangulation that has the vertex `j` as its middle vertex.
-/
def leftEnd (j : ℕ) : ℕ := Nat.findGreatest (fun i => i < j ∧ j < r i) j

variable {r}

theorem leftEnd_spec (hj : j ≠ 0) (hjm : j ≤ m) : r.leftEnd j < j ∧ j < r (r.leftEnd j) :=
  Nat.findGreatest_spec (P := fun i => i < j ∧ j < r i) (Nat.zero_le j)
    ⟨Nat.pos_of_ne_zero hj, by rw [r.zero]; omega⟩

theorem apply_le_of_leftEnd_lt {i : ℕ} (hi : r.leftEnd j < i) (hij : i < j) : r i ≤ j := by
  by_contra H
  exact (Nat.le_findGreatest (P := fun i => i < j ∧ j < r i) hij.le ⟨hij, not_le.1 H⟩).not_gt hi

theorem leftEnd_eq (ha : a < j) (haj : j < r a) (h : ∀ i, a < i → i < j → r i ≤ j) : r.leftEnd j =
    a := by
  refine le_antisymm ?_ (Nat.le_findGreatest ha.le ⟨ha, haj⟩)
  have h1 := Nat.findGreatest_spec (P := fun i => i < j ∧ j < r i) ha.le ⟨ha, haj⟩
  by_contra H
  exact h1.2.not_ge (h _ (not_le.1 H) h1.1)

theorem isChord_leftEnd (hj : j ≠ 0) (hjm : j ≤ m) : r.IsChord (r.leftEnd j) j :=
  ⟨(leftEnd_spec hj hjm).1, (leftEnd_spec hj hjm).2.le, fun _ => apply_le_of_leftEnd_lt⟩

theorem isChord_leftEnd_apply (hj : j ≠ 0) (hjm : j ≤ m) : r.IsChord (r.leftEnd j) (r j) := by
  obtain ⟨h1, h2⟩ := leftEnd_spec (r := r) hj hjm
  refine ⟨h1.trans (r.lt j), r.nested h1 h2, fun k hk hkj => ?_⟩
  rcases lt_trichotomy k j with h | rfl | h
  · exact (apply_le_of_leftEnd_lt hk h).trans (r.lt j).le
  · exact le_rfl
  · exact r.nested h hkj

variable (r)

/-- **Loday's coordinates** of a triangulation, in terms of its bracket vector. -/
noncomputable def lodayPoint (i : Fin m) : ℝ :=
  (((i : ℕ) + 1 : ℕ) - r.leftEnd (i + 1) : ℝ) * (r (i + 1) - ((i : ℕ) + 1 : ℕ))

end BracketVector

/-! ### The vertices of the associahedron -/

variable {M N : Triangulation m} {a b : ℕ}

private theorem sum_triangulationEquiv (hm : 1 ≤ m) (h : (bracket M).IsChord a b) (hb : b ≤ m + 1) :
    ∑ i ∈ chordInterval m (a, b), (triangulationEquiv hm M : Fin m → ℝ) i =
      ((b : ℝ) - a) * (b - a - 1) / 2 := by
  classical
  have hv : (triangulationEquiv hm M : Fin m → ℝ) ∈ dissectionFace M.1 := by
    rw [dissectionFace_triangulation hm M]
    rfl
  rw [← tubeBound_intervals h.1 hb]
  rcases isArc_iff.2 h with rfl | ⟨rfl, rfl⟩ | ⟨p, hp, hp'⟩
  · have : chordInterval m (a, a + 1) = ∅ := by
      ext i
      rw [mem_chordInterval]
      simp only [notMem_empty, iff_false]
      omega
    rw [this, tubeBound, sum_empty]
    symm
    rw [Nat.cast_eq_zero, card_eq_zero]
    refine filter_eq_empty_iff.2 fun I hI hI' => ?_
    exact (mem_intervals.1 hI).1.ne_empty (subset_empty.1 hI')
  · rw [chordInterval_root, tubeBound, filter_true_of_mem fun I _ => subset_univ I]
    exact sum_of_mem_nestohedron hv.1
  · have := hv.2 p hp
    change coordSum (chordInterval m p.1) _ = tubeBound (intervals m) (chordInterval m p.1) at this
    rwa [coordSum_apply, hp'] at this

/-- **Loday's coordinates**: the vertex of the associahedron that belongs to a triangulation has the
coordinate `(j - l) (r - j)` with the number `j`, where `(l, j, r)` is the triangle with the middle
vertex `j`. -/
theorem triangulationEquiv_apply (hm : 1 ≤ m) (M : Triangulation m) :
    (triangulationEquiv hm M : Fin m → ℝ) = (bracket M).lodayPoint := by
  classical
  ext i
  set r := bracket M
  set j : ℕ := i + 1 with hj
  have hj0 : j ≠ 0 := by omega
  have hjm : j ≤ m := i.2
  obtain ⟨h1, -⟩ := BracketVector.leftEnd_spec (r := r) hj0 hjm
  have hjr := r.lt j
  have hrm := r.le hjm
  have e1 := sum_triangulationEquiv hm (BracketVector.isChord_leftEnd (r := r) hj0 hjm) (by omega)
  have e2 := sum_triangulationEquiv hm (r.isChord_apply j) hrm
  have e3 := sum_triangulationEquiv hm (BracketVector.isChord_leftEnd_apply (r := r) hj0 hjm) hrm
  have hsplit : chordInterval m (r.leftEnd j, r j) =
      insert i (chordInterval m (r.leftEnd j, j) ∪ chordInterval m (j, r j)) := by
    ext k
    rw [mem_insert, mem_union, mem_chordInterval, mem_chordInterval, mem_chordInterval, Fin.ext_iff]
    simp only
    omega
  have hdisj : Disjoint (chordInterval m (r.leftEnd j, j)) (chordInterval m (j, r j)) := by
    refine disjoint_left.2 fun k hk hk' => ?_
    rw [mem_chordInterval] at hk hk'
    simp only at hk hk'
    omega
  have hi : i ∉ chordInterval m (r.leftEnd j, j) ∪ chordInterval m (j, r j) := by
    rw [mem_union, mem_chordInterval, mem_chordInterval]
    simp only
    omega
  rw [hsplit, sum_insert hi, sum_union hdisj, e1, e2] at e3
  rw [BracketVector.lodayPoint, ← hj]
  linarith

/-! ### The linear functional -/

/-- **A flip changes two coordinates** of the vertex, by opposite amounts. -/
theorem IsUpFlip.exists_sub (hm : 1 ≤ m) (h : IsUpFlip M N) : ∃ (i k : Fin m) (t : ℝ), i < k ∧ 0 < t ∧
    (triangulationEquiv hm N : Fin m → ℝ) =
      (triangulationEquiv hm M : Fin m → ℝ) + Pi.single i t - Pi.single k t := by
  classical
  obtain ⟨a, b, c, d, hab, hbc, hcd, -, -, h1, h2, h3, h4⟩ := IsUpFlip.exists_bracket h
  have hbm : b ≤ m := by
    by_contra H
    have h5 := (bracket M).eq_succ (not_le.1 H)
    have h6 := (bracket N).eq_succ (not_le.1 H)
    omega
  have hdm : d ≤ m + 1 := h3 ▸ (bracket N).le hbm
  have hc' : bracket N c = d := (h4 c hbc.ne').trans h2
  have hleft (j : ℕ) (hj : j ≠ 0) (hjm : j ≤ m) (hjc : j ≠ c) :
      (bracket N).leftEnd j = (bracket M).leftEnd j := by
    obtain ⟨h5, h6⟩ := BracketVector.leftEnd_spec (r := bracket M) hj hjm
    refine BracketVector.leftEnd_eq h5 ?_ fun i hi hij => ?_
    · by_cases hb : (bracket M).leftEnd j = b
      · rw [hb, h1] at h6
        rw [hb, h3]
        omega
      · rwa [h4 _ hb]
    · have h7 := BracketVector.apply_le_of_leftEnd_lt hi hij
      by_cases hib : i = b
      · subst hib
        rw [h3]
        by_contra H
        have h8 := BracketVector.apply_le_of_leftEnd_lt (r := bracket M) (hi.trans hbc)
          (by omega : c < j)
        omega
      · rwa [h4 i hib]
  let i : Fin m := ⟨b - 1, by omega⟩
  let k : Fin m := ⟨c - 1, by omega⟩
  have hib : (i : ℕ) + 1 = b := by change b - 1 + 1 = b; omega
  have hkc : (k : ℕ) + 1 = c := by change c - 1 + 1 = c; omega
  have hik : i < k := by change b - 1 < c - 1; omega
  set x := (triangulationEquiv hm M : Fin m → ℝ) with hx
  set y := (triangulationEquiv hm N : Fin m → ℝ) with hy
  obtain ⟨t, ht⟩ : ∃ t, t = y i - x i := ⟨_, rfl⟩
  have hother (l : Fin m) (hli : l ≠ i) (hlk : l ≠ k) : y l = x l := by
    have h5 : (l : ℕ) + 1 ≠ b := fun h => hli (Fin.ext (by omega))
    have h6 : (l : ℕ) + 1 ≠ c := fun h => hlk (Fin.ext (by omega))
    rw [hx, hy, triangulationEquiv_apply, triangulationEquiv_apply, BracketVector.lodayPoint,
      BracketVector.lodayPoint, hleft _ (by omega) l.2 h6, h4 _ h5]
  have hsum : ∑ l, y l = ∑ l, x l := by
    have h5 (K : Triangulation m) : ∑ l, (triangulationEquiv hm K : Fin m → ℝ) l = #(intervals m) := by
      have hv : (triangulationEquiv hm K : Fin m → ℝ) ∈ dissectionFace K.1 := by
        rw [dissectionFace_triangulation hm K]
        rfl
      exact sum_of_mem_nestohedron hv.1
    rw [hx, hy, h5, h5]
  have hk : y k - x k = -t := by
    have h5 : ∑ l, (y l - x l) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
    rw [← sum_subset (subset_univ {i, k}) fun l _ hl => by
      simp only [mem_insert, mem_singleton, not_or] at hl
      rw [hother l hl.1 hl.2, sub_self], sum_pair hik.ne, ← ht] at h5
    linarith
  refine ⟨i, k, t, hik, ?_, ?_⟩
  · have h5 := (BracketVector.leftEnd_spec (r := bracket M) (j := b) (by omega) hbm).1
    rw [ht, hx, hy, triangulationEquiv_apply, triangulationEquiv_apply, BracketVector.lodayPoint,
      BracketVector.lodayPoint, hib, hleft b (by omega) hbm hbc.ne, h1, h3, ← mul_sub]
    have h6 : ((bracket M).leftEnd b : ℝ) < b := by exact_mod_cast h5
    have h7 : (c : ℝ) < d := by exact_mod_cast hcd
    exact mul_pos (by linarith) (by linarith)
  · ext l
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hli : l = i
    · subst hli
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hik.ne]
      linarith
    · by_cases hlk : l = k
      · subst hlk
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hik.ne']
        linarith
      · rw [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlk, hother l hli hlk]
        ring

/-- A functional with decreasing coefficients increases along the flips that go up. -/
theorem IsUpFlip.sum_mul_lt (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : StrictAnti c) (h : IsUpFlip M N) :
    ∑ i, c i * (triangulationEquiv hm M : Fin m → ℝ) i <
      ∑ i, c i * (triangulationEquiv hm N : Fin m → ℝ) i := by
  classical
  obtain ⟨i, k, t, hik, ht, h⟩ := IsUpFlip.exists_sub hm h
  rw [h]
  simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have h1 (l : Fin m) : ∑ j, c j * (Pi.single l t : Fin m → ℝ) j = c l * t := by
    simp [Pi.single_apply]
  rw [h1, h1]
  have := mul_lt_mul_of_pos_right (hc hik) ht
  linarith

/-- **The edges of the associahedron, oriented by a linear functional with decreasing coefficients,
are the flips that go up in the Tamari order.** -/
theorem isUpFlip_iff_lt (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : StrictAnti c) :
    IsUpFlip M N ↔
      (graph (associahedron m)).Adj (triangulationEquiv hm M) (triangulationEquiv hm N) ∧
        ∑ i, c i * (triangulationEquiv hm M : Fin m → ℝ) i <
          ∑ i, c i * (triangulationEquiv hm N : Fin m → ℝ) i := by
  rw [graph_associahedron_adj_iff]
  constructor
  · exact fun h => ⟨.inl h, IsUpFlip.sum_mul_lt hm hc h⟩
  · rintro ⟨h | h, hlt⟩
    · exact h
    · exact (lt_asymm hlt (IsUpFlip.sum_mul_lt hm hc h)).elim

/-- **The Tamari order from a linear functional**: `M ≤ N` if and only if there is a path of edges
of the associahedron from `M` to `N` on which the functional increases. -/
theorem le_iff_reflTransGen_lt (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : StrictAnti c) :
    M ≤ N ↔ Relation.ReflTransGen (fun M N : Triangulation m =>
      (graph (associahedron m)).Adj (triangulationEquiv hm M) (triangulationEquiv hm N) ∧
        ∑ i, c i * (triangulationEquiv hm M : Fin m → ℝ) i <
          ∑ i, c i * (triangulationEquiv hm N : Fin m → ℝ) i) M N := by
  rw [Triangulation.le_iff]
  have : (IsUpFlip : Triangulation m → Triangulation m → Prop) = _ :=
    funext fun M => funext fun N => propext (isUpFlip_iff_lt hm hc)
  rw [this]

end TopComb.Subdivisions
