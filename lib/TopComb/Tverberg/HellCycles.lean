module

public import TopComb.Tverberg.GraphTverberg

/-!
# Hell's connectivity lemma for cycles

S. Hell, *Tverberg's theorem with constraints* (arXiv:0704.2713), Lemma "conn-constr-comp-cycle",
used for Theorem 3.3 of arXiv:1710.09434: for a graph `G` of maximum degree at most two (a disjoint
union of paths and cycles) on `n` vertices and `q ≥ 5`, the independence complex of `G □ K_q` is
`(n - 2)`-connected.

Hell's proof applies the nerve theorem to a decomposition of the complex. Here the proof uses the
level step of Engström's induction (`TopComb.IndCx.boxConn_level`), as for paths in
`TopComb.Tverberg.HellPaths`, with the invariant `TopComb.IndCx.CycleInv`, and treats all cycle
lengths alike. Call a remaining vertex an end if it has one remaining neighbour, and
weak if it has a remaining neighbour and at most two copies.
* Every remaining vertex has a copy, every vertex with a remaining neighbour has two copies, and
  every vertex with two remaining neighbours has four.
* A vertex with two remaining neighbours and at most four copies is next to an end, so it does not
  lie on a remaining cycle.
* There is at most one weak vertex; every other vertex with a remaining neighbour has three
  copies.

If some vertex has at most one remaining neighbour, the step is taken there (at the weak vertex,
if there is one), as for paths. Otherwise every remaining vertex lies on a cycle and has five
copies; the step at any vertex `v` removes `v` (its neighbours become ends with three copies) or
a neighbour `w` of `v` (`v` and the other neighbour of `w` become ends with four copies, and the
other neighbour of `v` keeps four copies next to the end `v`).
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex Finset

namespace TopComb

namespace IndCx

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}

variable (G) in
/-- The invariant for graphs of maximum degree two: every remaining vertex has a copy; a vertex
with a remaining neighbour has at least two copies, and one with two remaining neighbours at
least four; a vertex with two remaining neighbours and fewer than five copies has a neighbour with
at most one remaining neighbour; and if a vertex with a remaining neighbour has at most two
copies, every other vertex with a remaining neighbour has at least three. -/
def CycleInv (U : Finset V) (S : Finset (Σ _ : V, Fin q)) : Prop :=
  (∀ z ∈ U, 0 < copies S z) ∧
  (∀ z ∈ U, 1 ≤ (nbr G U z).card → 2 ≤ copies S z) ∧
  (∀ z ∈ U, 2 ≤ (nbr G U z).card → 4 ≤ copies S z) ∧
  (∀ z ∈ U, 2 ≤ (nbr G U z).card → copies S z < 5 →
    ∃ y ∈ nbr G U z, (nbr G U y).card ≤ 1) ∧
  (∀ z ∈ U, ∀ z' ∈ U, z ≠ z' → 1 ≤ (nbr G U z).card → 1 ≤ (nbr G U z').card →
    copies S z ≤ 2 → 3 ≤ copies S z')

/-- The copies that the link of a blocking copy `y = ⟨w, i⟩` keeps: all but at most one, and all
if `z` is adjacent neither to `v` nor to `w`. -/
theorem copies_blockLink {S T : Finset (Σ _ : V, Fin q)} {v : V} {i : Fin q}
    (hrem : ∀ y ∈ S, y ∉ T → G.Adj v y.1 ∧ y.2 = i) {y : Σ _ : V, Fin q} (hyi : y.2 = i)
    {z : V} (hzw : z ≠ y.1) :
    copies S z ≤ copies (boxLink G q T y) z + 1 ∧
      (¬ G.Adj v z → ¬ G.Adj y.1 z → copies S z ≤ copies (boxLink G q T y) z) := by
  refine ⟨?_, fun hvz hwz => ?_⟩
  · have h := copies_le_copies_add (T := boxLink G q T y) (S := S) {i} fun c hcS hcL =>
      mem_singleton.2 (miss_of_mem_blockLink hrem hyi hzw hcS hcL).1
    simpa using h
  · have h := copies_le_copies_add (T := boxLink G q T y) (S := S) ∅ fun c hcS hcL =>
      ((miss_of_mem_blockLink hrem hyi hzw hcS hcL).2.elim hvz hwz).elim
    simpa using h

/-- The copies that the link of a copy `⟨v, j⟩` keeps once the blocking copies of colour `i` are
removed: all but at most two, and all if `z` is not adjacent to `v`. -/
theorem copies_copyLink {S : Finset (Σ _ : V, Fin q)} {v z : V} {i j : Fin q} (hzv : z ≠ v) :
    copies S z ≤
        copies (boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) z + 2 ∧
      (¬ G.Adj v z → copies S z ≤
        copies (boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) z) := by
  refine ⟨?_, fun hvz => ?_⟩
  · have h := copies_le_copies_add (S := S)
      (T := boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) {i, j}
      fun c hcS hcL => (miss_of_mem_copyLink hzv hcS hcL).1
    have : ({i, j} : Finset (Fin q)).card ≤ 2 := card_le_two
    omega
  · have h := copies_le_copies_add (S := S)
      (T := boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) ∅
      fun c hcS hcL => (hvz (miss_of_mem_copyLink hzv hcS hcL).2).elim
    simpa using h

/-- Removing a vertex `w` lowers the number of remaining neighbours of a neighbour of `w` by
one. -/
theorem card_nbr_erase_of_adj' {U : Finset V} {w z : V} (hw : w ∈ U) (h : G.Adj w z) :
    (nbr G (U.erase w) z).card + 1 = (nbr G U z).card :=
  card_nbr_erase_of_adj hw (G.adj_symm h)

/-- Removing a vertex `w` keeps the number of remaining neighbours of a vertex not adjacent to
`w`. -/
theorem card_nbr_erase_of_not_adj' {U : Finset V} {w z : V} (h : ¬ G.Adj w z) :
    (nbr G (U.erase w) z).card = (nbr G U z).card :=
  card_nbr_erase_of_not_adj fun h' => h (G.adj_symm h')

/-- A neighbour other than the removed vertex remains a neighbour. -/
theorem mem_nbr_erase {U : Finset V} {w y z : V} (hy : y ∈ nbr G U z) (hyw : y ≠ w) :
    y ∈ nbr G (U.erase w) z := by
  rw [nbr_erase]
  exact mem_erase.2 ⟨hyw, hy⟩

/-- The invariant after removing the neighbour `w` of a vertex `v` with at most one remaining
neighbour, when every vertex other than `v` with a remaining neighbour has three copies. -/
theorem cycleInv_erase_nbr_of_leaf {U : Finset V} (hdeg : ∀ z, (nbr G U z).card ≤ 2)
    {S S' : Finset (Σ _ : V, Fin q)} {v w : V} (hinv : CycleInv G U S) (hwU : w ∈ U)
    (hvw : G.Adj v w) (hP : ∀ z ∈ U, z ≠ v → 1 ≤ (nbr G U z).card → 3 ≤ copies S z)
    (h1 : ∀ z ∈ U.erase w, copies S z ≤ copies S' z + 1)
    (h0 : ∀ z ∈ U.erase w, ¬ G.Adj w z → copies S z ≤ copies S' z) :
    CycleInv G (U.erase w) S' := by
  obtain ⟨ha, hb, hc, hd, -⟩ := hinv
  have hw1 : ∀ z, G.Adj w z → 1 ≤ (nbr G U z).card := fun z h =>
    card_pos.2 ⟨w, mem_nbr.2 ⟨hwU, G.adj_symm h⟩⟩
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz h => ?_, fun z hz h h5 => ?_,
    fun z hz z' _ _ h _ h2 => ?_⟩ <;> have hzU := (mem_erase.1 hz).2
  · by_cases hwz : G.Adj w z
    · have := hb z hzU (hw1 z hwz)
      have := h1 z hz
      omega
    · have := ha z hzU
      have := h0 z hz hwz
      omega
  · by_cases hwz : G.Adj w z
    · have := card_nbr_erase_of_adj' hwU hwz
      have := hc z hzU (by omega)
      have := h1 z hz
      omega
    · have := card_nbr_erase_of_not_adj' (U := U) hwz
      have := hb z hzU (by omega)
      have := h0 z hz hwz
      omega
  · by_cases hwz : G.Adj w z
    · have := card_nbr_erase_of_adj' hwU hwz
      have := hdeg z
      omega
    · have := card_nbr_erase_of_not_adj' (U := U) hwz
      have := hc z hzU (by omega)
      have := h0 z hz hwz
      omega
  · have hwz : ¬ G.Adj w z := fun hwz => by
      have := card_nbr_erase_of_adj' hwU hwz
      have := hdeg z
      omega
    have := card_nbr_erase_of_not_adj' (U := U) hwz
    have := h0 z hz hwz
    obtain ⟨y, hy, hy1⟩ := hd z hzU (by omega) (by omega)
    have hyw : y ≠ w := by
      rintro rfl
      exact hwz (G.adj_symm (mem_nbr.1 hy).2)
    exact ⟨y, mem_nbr_erase hy hyw, (card_nbr_erase_le U w y).trans hy1⟩
  · exfalso
    by_cases hwz : G.Adj w z
    · have := card_nbr_erase_of_adj' hwU hwz
      have := hc z hzU (by omega)
      have := h1 z hz
      omega
    · have hzv : z ≠ v := by
        rintro rfl
        exact hwz (G.adj_symm hvw)
      have := card_nbr_erase_of_not_adj' (U := U) hwz
      have := hP z hzU hzv (by omega)
      have := h0 z hz hwz
      omega

/-- The invariant after removing a vertex `v` with at most one remaining neighbour, when every
other vertex with a remaining neighbour has three copies. -/
theorem cycleInv_erase_leaf {U : Finset V} (hdeg : ∀ z, (nbr G U z).card ≤ 2)
    {S S' : Finset (Σ _ : V, Fin q)} {v : V} (hinv : CycleInv G U S) (hvU : v ∈ U)
    (hdv : (nbr G U v).card ≤ 1)
    (hP : ∀ z ∈ U, z ≠ v → 1 ≤ (nbr G U z).card → 3 ≤ copies S z)
    (h2 : ∀ z ∈ U.erase v, copies S z ≤ copies S' z + 2)
    (h0 : ∀ z ∈ U.erase v, ¬ G.Adj v z → copies S z ≤ copies S' z) :
    CycleInv G (U.erase v) S' := by
  obtain ⟨ha, hb, hc, hd, -⟩ := hinv
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz h => ?_, fun z hz h h5 => ?_,
    fun z hz z' hz' hzz' h h' h2' => ?_⟩ <;>
    obtain ⟨hzv, hzU⟩ := mem_erase.1 hz
  · by_cases hvz : G.Adj v z
    · have := hP z hzU hzv (card_pos.2 ⟨v, mem_nbr.2 ⟨hvU, G.adj_symm hvz⟩⟩)
      have := h2 z hz
      omega
    · have := ha z hzU
      have := h0 z hz hvz
      omega
  · by_cases hvz : G.Adj v z
    · have := card_nbr_erase_of_adj' hvU hvz
      have := hc z hzU (by omega)
      have := h2 z hz
      omega
    · have := card_nbr_erase_of_not_adj' (U := U) hvz
      have := hb z hzU (by omega)
      have := h0 z hz hvz
      omega
  · by_cases hvz : G.Adj v z
    · have := card_nbr_erase_of_adj' hvU hvz
      have := hdeg z
      omega
    · have := card_nbr_erase_of_not_adj' (U := U) hvz
      have := hc z hzU (by omega)
      have := h0 z hz hvz
      omega
  · have hvz : ¬ G.Adj v z := fun hvz => by
      have := card_nbr_erase_of_adj' hvU hvz
      have := hdeg z
      omega
    have := card_nbr_erase_of_not_adj' (U := U) hvz
    have := h0 z hz hvz
    obtain ⟨y, hy, hy1⟩ := hd z hzU (by omega) (by omega)
    have hyv : y ≠ v := by
      rintro rfl
      exact hvz (G.adj_symm (mem_nbr.1 hy).2)
    exact ⟨y, mem_nbr_erase hy hyv, (card_nbr_erase_le U v y).trans hy1⟩
  · obtain ⟨hz'v, hz'U⟩ := mem_erase.1 hz'
    by_cases hvz' : G.Adj v z'
    · have hvz : ¬ G.Adj v z := fun hvz => hzz' (eq_of_mem_nbr hdv hzU hz'U hvz hvz')
      have := card_nbr_erase_of_not_adj' (U := U) hvz
      have := hP z hzU hzv (by omega)
      have := h0 z hz hvz
      omega
    · have := card_nbr_erase_of_not_adj' (U := U) hvz'
      have := hP z' hz'U hz'v (by omega)
      have := h0 z' hz' hvz'
      omega

/-- The invariant after removing the neighbour `w` of a vertex `v`, when every remaining vertex
has five copies. -/
theorem cycleInv_erase_nbr_of_five {U : Finset V} (hdeg : ∀ z, (nbr G U z).card ≤ 2)
    {S S' : Finset (Σ _ : V, Fin q)} {v w : V} (h5 : ∀ z ∈ U, 5 ≤ copies S z) (hvU : v ∈ U)
    (hwU : w ∈ U) (hvw : G.Adj v w)
    (h1 : ∀ z ∈ U.erase w, copies S z ≤ copies S' z + 1)
    (h0 : ∀ z ∈ U.erase w, ¬ G.Adj v z → ¬ G.Adj w z → copies S z ≤ copies S' z) :
    CycleInv G (U.erase w) S' := by
  have h4 : ∀ z ∈ U.erase w, 4 ≤ copies S' z := fun z hz => by
    have := h5 z (mem_erase.1 hz).2
    have := h1 z hz
    omega
  refine ⟨fun z hz => ?_, fun z hz _ => ?_, fun z hz _ => h4 z hz, fun z hz h h4' => ?_,
    fun z hz _ _ _ _ _ h2 => ?_⟩
  · have := h4 z hz
    omega
  · have := h4 z hz
    omega
  · have hwz : ¬ G.Adj w z := fun hwz => by
      have := card_nbr_erase_of_adj' hwU hwz
      have := hdeg z
      omega
    have hvz : G.Adj v z := by
      by_contra hvz
      have := h0 z hz hvz hwz
      have := h5 z (mem_erase.1 hz).2
      omega
    have hvw' : v ≠ w := fun h => G.loopless.irrefl v (h ▸ hvw)
    refine ⟨v, mem_nbr.2 ⟨mem_erase.2 ⟨hvw', hvU⟩, G.adj_symm hvz⟩, ?_⟩
    have := card_nbr_erase_of_adj hwU hvw
    have := hdeg v
    omega
  · have := h4 z hz
    omega

/-- The invariant after removing a vertex `v`, when every remaining vertex has five copies. -/
theorem cycleInv_erase_of_five {U : Finset V} (hdeg : ∀ z, (nbr G U z).card ≤ 2)
    {S S' : Finset (Σ _ : V, Fin q)} {v : V} (h5 : ∀ z ∈ U, 5 ≤ copies S z) (hvU : v ∈ U)
    (h2 : ∀ z ∈ U.erase v, copies S z ≤ copies S' z + 2)
    (h0 : ∀ z ∈ U.erase v, ¬ G.Adj v z → copies S z ≤ copies S' z) :
    CycleInv G (U.erase v) S' := by
  have h3 : ∀ z ∈ U.erase v, 3 ≤ copies S' z := fun z hz => by
    have := h5 z (mem_erase.1 hz).2
    have := h2 z hz
    omega
  have hfar : ∀ z ∈ U.erase v, 2 ≤ (nbr G (U.erase v) z).card → 5 ≤ copies S' z := by
    intro z hz h
    have hvz : ¬ G.Adj v z := fun hvz => by
      have := card_nbr_erase_of_adj' hvU hvz
      have := hdeg z
      omega
    have := h5 z (mem_erase.1 hz).2
    have := h0 z hz hvz
    omega
  refine ⟨fun z hz => ?_, fun z hz _ => ?_, fun z hz h => ?_, fun z hz h h5' => ?_,
    fun z hz _ _ _ _ _ h2' => ?_⟩
  · have := h3 z hz
    omega
  · have := h3 z hz
    omega
  · have := hfar z hz h
    omega
  · have := hfar z hz h
    omega
  · have := h3 z hz
    omega

/-- **Hell's lemma for cycles** for induced subcomplexes: for a graph whose induced subgraphs have
maximum degree at most two, if the copies in `S` belong to the `n + 1` vertices of `U` and satisfy
the invariant `CycleInv`, the independence complex of `G □ K_q` on `S` is `(n - 1)`-connected. -/
theorem boxConn_of_cycleInv (hdeg : ∀ (U : Finset V) z, (nbr G U z).card ≤ 2) :
    ∀ (n : ℕ) (U : Finset V) (S : Finset (Σ _ : V, Fin q)), U.card = n + 1 →
      (∀ y ∈ S, y.1 ∈ U) → CycleInv G U S → BoxConn G q n S := by
  intro n
  induction n with
  | zero =>
    intro U S hU _ hinv
    obtain ⟨z, rfl⟩ := card_eq_one.1 hU
    obtain ⟨i, hi⟩ := exists_mem_of_copies_pos (hinv.1 z (mem_singleton_self z))
    exact boxConn_zero hi
  | succ n ih =>
    intro U S hU hsupp hinv
    -- the recursive calls for the two kinds of links
    have hblock : ∀ (T : Finset (Σ _ : V, Fin q)) (y : Σ _ : V, Fin q), T ⊆ S → y ∈ T →
        CycleInv G (U.erase y.1) (boxLink G q T y) → BoxConn G q n (boxLink G q T y) := by
      intro T y hTS hyT h
      have hwU : y.1 ∈ U := hsupp y (hTS hyT)
      exact ih (U.erase y.1) _ (by rw [card_erase_of_mem hwU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (hTS (mem_filter.1 hz).1)⟩) h
    have hcopy : ∀ (v : V) (i j : Fin q), v ∈ U →
        CycleInv G (U.erase v)
          (boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) →
        BoxConn G q n
          (boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩) := by
      intro v i j hvU h
      exact ih (U.erase v) _ (by rw [card_erase_of_mem hvU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (mem_filter.1 (mem_filter.1 hz).1).1⟩) h
    by_cases hA : ∃ v ∈ U, (nbr G U v).card ≤ 1
    · -- a vertex with at most one remaining neighbour: the weak vertex if there is one
      obtain ⟨v, hvU, hdv, hP⟩ : ∃ v ∈ U, (nbr G U v).card ≤ 1 ∧
          ∀ z ∈ U, z ≠ v → 1 ≤ (nbr G U z).card → 3 ≤ copies S z := by
        by_cases hw : ∃ z ∈ U, 1 ≤ (nbr G U z).card ∧ copies S z ≤ 2
        · obtain ⟨v, hvU, h1, h2⟩ := hw
          refine ⟨v, hvU, ?_, fun z hz hzv h => hinv.2.2.2.2 v hvU z hz (Ne.symm hzv) h1 h h2⟩
          by_contra h
          have := hinv.2.2.1 v hvU (by omega)
          omega
        · obtain ⟨v, hvU, hdv⟩ := hA
          refine ⟨v, hvU, hdv, fun z hz _ h => ?_⟩
          by_contra h'
          exact hw ⟨z, hz, h, by omega⟩
      obtain ⟨i, hvi⟩ := exists_mem_of_copies_pos (hinv.1 v hvU)
      refine boxConn_level hvi ?_ ?_
      · intro T hTS hrem y hyT hvy hyi
        have hwU : y.1 ∈ U := hsupp y (hTS hyT)
        refine hblock T y hTS hyT (cycleInv_erase_nbr_of_leaf (hdeg U) hinv hwU hvy hP
          (fun z hz => (copies_blockLink hrem hyi (mem_erase.1 hz).1).1)
          fun z hz hwz => (copies_blockLink hrem hyi (mem_erase.1 hz).1).2 (fun hvz => ?_) hwz)
        exact (mem_erase.1 hz).1 (eq_of_mem_nbr hdv (mem_erase.1 hz).2 hwU hvz hvy)
      · intro j _ _
        exact hcopy v i j hvU (cycleInv_erase_leaf (hdeg U) hinv hvU hdv hP
          (fun z hz => (copies_copyLink (mem_erase.1 hz).1).1)
          fun z hz => (copies_copyLink (mem_erase.1 hz).1).2)
    · -- every remaining vertex lies on a cycle and has five copies
      simp only [not_exists, not_and, not_le] at hA
      have h5 : ∀ z ∈ U, 5 ≤ copies S z := by
        intro z hz
        by_contra h
        obtain ⟨y, hy, hy1⟩ := hinv.2.2.2.1 z hz (hA z hz) (by omega)
        have := hA y (mem_nbr.1 hy).1
        omega
      obtain ⟨v, hvU⟩ : U.Nonempty := card_pos.1 (by omega)
      obtain ⟨i, hvi⟩ := exists_mem_of_copies_pos (by have := h5 v hvU; omega : 0 < copies S v)
      refine boxConn_level hvi ?_ ?_
      · intro T hTS hrem y hyT hvy hyi
        have hwU : y.1 ∈ U := hsupp y (hTS hyT)
        exact hblock T y hTS hyT (cycleInv_erase_nbr_of_five (hdeg U) h5 hvU hwU hvy
          (fun z hz => (copies_blockLink hrem hyi (mem_erase.1 hz).1).1)
          fun z hz => (copies_blockLink hrem hyi (mem_erase.1 hz).1).2)
      · intro j _ _
        exact hcopy v i j hvU (cycleInv_erase_of_five (hdeg U) h5 hvU
          (fun z hz => (copies_copyLink (mem_erase.1 hz).1).1)
          fun z hz => (copies_copyLink (mem_erase.1 hz).1).2)

/-- **Hell's lemma for cycles** (arXiv:0704.2713, Lemma "conn-constr-comp-cycle"; Theorem 3.3 of
arXiv:1710.09434): for a graph `G` of maximum degree at most two (a disjoint union of paths and
cycles) on `n` vertices and `q ≥ 5`, the independence complex of `G □ K_q` is
`(n - 2)`-connected. -/
theorem isConnBelow_indCx_boxGraph_of_maxDeg_two [Fintype V] [Nonempty V] (hq : 5 ≤ q)
    (hdeg : ∀ z, (nbr G univ z).card ≤ 2) :
    IsConnBelow (Fintype.card V - 1) (indCx (boxGraph G q)).Realization := by
  have hcard : (univ : Finset V).card = Fintype.card V - 1 + 1 := by
    rw [card_univ]
    have := Fintype.card_pos (α := V)
    omega
  have hdeg' : ∀ (U : Finset V) z, (nbr G U z).card ≤ 2 := fun U z =>
    (card_le_card (filter_subset_filter _ (subset_univ U))).trans (hdeg z)
  refine boxConn_univ_iff.1 (boxConn_of_cycleInv hdeg' _ univ univ hcard
    (fun _ _ => mem_univ _) ⟨fun z _ => ?_, fun z _ _ => ?_, fun z _ _ => ?_,
      fun z _ _ h => ?_, fun z _ _ _ _ _ _ h => ?_⟩) <;>
    rw [copies_univ] at * <;> omega

end IndCx

open IndCx

variable {r N d : ℕ}

/-- **Hell's theorem for paths and cycles**, Theorem 3.3 of arXiv:1710.09434: for a prime power
`r ≥ 5` and a graph `G` of maximum degree at most two (a disjoint union of paths and cycles) on
the vertices of `Δ_N`, forbidding the edges of `G` preserves the Tverberg property of every
simplex of dimension at least `(r - 1) * (d + 1)`. -/
theorem tverbergCx_avoidMaxDegTwo_of_five_le (hpp : IsPrimePow r) (hr : 5 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hdeg : ∀ v, (nbr G univ v).card ≤ 2) : TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_avoidGraph hpp hN G ?_
  simpa using isConnBelow_indCx_boxGraph_of_maxDeg_two (q := r) hr hdeg

/-- Hell's theorem for paths and cycles (Theorem 3.3 of arXiv:1710.09434) with the maximum degree
of `G` stated by `SimpleGraph.degree`. -/
theorem tverbergCx_avoidDegreeTwo (hpp : IsPrimePow r) (hr : 5 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) : TverbergCx r d (Cx.avoidEdges G) :=
  tverbergCx_avoidMaxDegTwo_of_five_le hpp hr hN G fun v => by
    rw [nbr_univ_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v

end TopComb
