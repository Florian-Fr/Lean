module

public import TopComb.Tverberg.Engstrom

/-!
# Hell's connectivity lemma for paths

S. Hell, *Tverberg's theorem with constraints* (arXiv:0704.2713), Lemma "conn-constr-comp-path",
used for Theorem 3.3 of arXiv:1710.09434: for a disjoint union of paths `G` on `n` vertices and
`q ≥ 4`, the independence complex of `G □ K_q` is `(n - 2)`-connected.

The proof uses the level step of Engström's induction (`TopComb.IndCx.boxConn_level`) at an end
vertex of a path. The invariant `TopComb.IndCx.HellInv` allows one vertex with fewer than four
copies among the vertices with a neighbour: it has at most one neighbour and at least two copies.
Taking a link at an end vertex `v` removes `v` (its neighbour loses at most two copies and becomes
an end vertex) or removes the neighbour `w` of `v` (`v` becomes isolated, and the other neighbour
of `w` loses one copy and becomes an end vertex). Isolated vertices only need one copy.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex Finset

namespace TopComb

namespace IndCx

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}

variable (G) in
/-- Hell's invariant for disjoint unions of paths: every remaining vertex has a copy; among the
vertices with a remaining neighbour at most one has fewer than four copies, and that one has
one remaining neighbour and at least two copies. -/
def HellInv (U : Finset V) (S : Finset (Σ _ : V, Fin q)) : Prop :=
  (∀ z ∈ U, 0 < copies S z) ∧
  (∀ z ∈ U, 1 ≤ (nbr G U z).card → copies S z < 4 →
    (nbr G U z).card ≤ 1 ∧ 2 ≤ copies S z) ∧
  (∀ z ∈ U, ∀ z' ∈ U, z ≠ z' → 1 ≤ (nbr G U z).card → 1 ≤ (nbr G U z').card →
    copies S z < 4 → 4 ≤ copies S z')

omit [DecidableEq V] in
theorem eq_of_mem_nbr {U : Finset V} {v w w' : V} (hv : (nbr G U v).card ≤ 1)
    (hw : w ∈ U) (hw' : w' ∈ U) (h : G.Adj v w) (h' : G.Adj v w') : w = w' :=
  card_le_one.1 hv w (mem_filter.2 ⟨hw, h⟩) w' (mem_filter.2 ⟨hw', h'⟩)

theorem card_nbr_erase_of_not_adj {U : Finset V} {w z : V} (h : ¬ G.Adj z w) :
    (nbr G (U.erase w) z).card = (nbr G U z).card := by
  rw [nbr_erase, erase_eq_of_notMem (s := nbr G U z) fun hw => h (mem_filter.1 hw).2]

/-- **Hell's lemma for paths** for induced subcomplexes: for a graph whose induced subgraphs have
maximum degree at most two and a vertex of degree at most one (a disjoint union of paths), if the
copies in `S` belong to the `n + 1` vertices of `U` and satisfy Hell's invariant, the
independence complex of `G □ K_q` on `S` is `(n - 1)`-connected. -/
theorem boxConn_of_hellInv (hdeg : ∀ (U : Finset V) z, (nbr G U z).card ≤ 2)
    (hleaf : ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, (nbr G U v).card ≤ 1) :
    ∀ (n : ℕ) (U : Finset V) (S : Finset (Σ _ : V, Fin q)), U.card = n + 1 →
      (∀ y ∈ S, y.1 ∈ U) → HellInv G U S → BoxConn G q n S := by
  intro n
  induction n with
  | zero =>
    intro U S hU _ hinv
    obtain ⟨z, rfl⟩ := card_eq_one.1 hU
    obtain ⟨i, hi⟩ := exists_mem_of_copies_pos (hinv.1 z (mem_singleton_self z))
    exact boxConn_zero hi
  | succ n ih =>
    intro U S hU hsupp hinv
    obtain ⟨ha, hb, hc⟩ := hinv
    -- the end vertex `v`: the weak vertex if there is one, otherwise any vertex of degree `≤ 1`
    obtain ⟨v, hvU, hdv, hP⟩ : ∃ v ∈ U, (nbr G U v).card ≤ 1 ∧
        ∀ z ∈ U, z ≠ v → 1 ≤ (nbr G U z).card → 4 ≤ copies S z := by
      by_cases hw : ∃ z ∈ U, 1 ≤ (nbr G U z).card ∧ copies S z < 4
      · obtain ⟨v, hvU, h1, h2⟩ := hw
        exact ⟨v, hvU, (hb v hvU h1 h2).1,
          fun z hz hzv h => hc v hvU z hz (Ne.symm hzv) h1 h h2⟩
      · obtain ⟨v, hvU, hdv⟩ := hleaf U (card_pos.1 (by omega))
        exact ⟨v, hvU, hdv, fun z hz _ h => by
          by_contra h'
          exact hw ⟨z, hz, h, by omega⟩⟩
    obtain ⟨i, hvi⟩ := exists_mem_of_copies_pos (ha v hvU)
    refine boxConn_level hvi ?_ ?_
    · intro T hTS hrem y hyT hvy hyi
      set w := y.1 with hw
      have hwU : w ∈ U := hsupp y (hTS hyT)
      have hwv : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hvy)
      refine ih (U.erase w) _ (by rw [card_erase_of_mem hwU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (hTS (mem_filter.1 hz).1)⟩) ?_
      -- copies after the link
      have hle : ∀ z, copies (boxLink G q T y) z ≤ copies S z := fun z =>
        copies_mono ((filter_subset _ T).trans hTS) z
      have hge : ∀ z ∈ U.erase w, ¬ G.Adj w z → copies S z ≤ copies (boxLink G q T y) z := by
        intro z hz hwz
        have h2 := copies_le_copies_add (T := boxLink G q T y) (S := S) ∅ fun c hcS hcL => by
          obtain ⟨-, h⟩ := miss_of_mem_blockLink hrem hyi (mem_erase.1 hz).1 hcS hcL
          rcases h with h | h
          · exact ((mem_erase.1 hz).1 (eq_of_mem_nbr hdv (mem_erase.1 hz).2 hwU h hvy)).elim
          · exact (hwz h).elim
        simpa using h2
      have hge1 : ∀ z ∈ U.erase w, copies S z ≤ copies (boxLink G q T y) z + 1 := by
        intro z hz
        have h2 := copies_le_copies_add (T := boxLink G q T y) (S := S) {i} fun c hcS hcL =>
          mem_singleton.2 (miss_of_mem_blockLink hrem hyi (mem_erase.1 hz).1 hcS hcL).1
        simpa using h2
      have hdv' : (nbr G (U.erase w) v).card = 0 := by
        have := card_nbr_erase_of_adj hwU hvy
        omega
      have hv2 : 2 ≤ copies S v := by
        have h1 : 1 ≤ (nbr G U v).card := card_pos.2 ⟨w, mem_filter.2 ⟨hwU, hvy⟩⟩
        by_cases h : copies S v < 4
        · exact (hb v hvU h1 h).2
        · omega
      -- a vertex of `U.erase w` with a remaining neighbour and few copies is a neighbour of `w`
      have hweak : ∀ z ∈ U.erase w, 1 ≤ (nbr G (U.erase w) z).card →
          copies (boxLink G q T y) z < 4 → G.Adj w z ∧ z ≠ v := by
        intro z hz h1 h2
        have hzv : z ≠ v := by
          rintro rfl
          omega
        refine ⟨?_, hzv⟩
        by_contra hwz
        have := hge z hz hwz
        have := hP z (mem_erase.1 hz).2 hzv (h1.trans (card_nbr_erase_le U w z))
        omega
      refine ⟨fun z hz => ?_, fun z hz h1 h2 => ?_, fun z hz z' hz' hzz' h1 h1' h2 => ?_⟩
      · by_cases hwz : G.Adj w z
        · by_cases hzv : z = v
          · subst hzv
            have := hge1 z hz
            omega
          · have := hP z (mem_erase.1 hz).2 hzv
              (card_pos.2 ⟨w, mem_filter.2 ⟨hwU, G.adj_symm hwz⟩⟩)
            have := hge1 z hz
            omega
        · have := hge z hz hwz
          have := ha z (mem_erase.1 hz).2
          omega
      · obtain ⟨hwz, hzv⟩ := hweak z hz h1 h2
        have h3 := card_nbr_erase_of_adj hwU (G.adj_symm hwz) (U := U)
        have h4 := hdeg U z
        have h5 := hP z (mem_erase.1 hz).2 hzv (by omega)
        have h6 := hge1 z hz
        omega
      · obtain ⟨hwz, hzv⟩ := hweak z hz h1 h2
        have hz'v : z' ≠ v := by
          rintro rfl
          omega
        have hwz' : ¬ G.Adj w z' := by
          intro hwz'
          have hsub : ({v, z, z'} : Finset V) ⊆ nbr G U w := by
            intro u hu
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact mem_filter.2 ⟨hvU, G.adj_symm hvy⟩
            · exact mem_filter.2 ⟨(mem_erase.1 hz).2, hwz⟩
            · exact mem_filter.2 ⟨(mem_erase.1 hz').2, hwz'⟩
          have h3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [Ne.symm hzv, Ne.symm hz'v]),
            card_insert_of_notMem (by simpa using hzz'), card_singleton] at h3
          have := hdeg U w
          omega
        have := hge z' hz' hwz'
        have := hP z' (mem_erase.1 hz').2 hz'v (h1'.trans (card_nbr_erase_le U w z'))
        omega
    · intro j hji hvj
      set S₀ := S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)
      refine ih (U.erase v) _ (by rw [card_erase_of_mem hvU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (mem_filter.1 (mem_filter.1 hz).1).1⟩) ?_
      have hle : ∀ z, copies (boxLink G q S₀ ⟨v, j⟩) z ≤ copies S z := fun z =>
        copies_mono ((filter_subset _ _).trans (filter_subset _ S)) z
      have hge : ∀ z ∈ U.erase v, ¬ G.Adj v z → copies S z ≤ copies (boxLink G q S₀ ⟨v, j⟩) z := by
        intro z hz hvz
        have h2 := copies_le_copies_add (T := boxLink G q S₀ ⟨v, j⟩) (S := S) ∅
          fun c hcS hcL => (hvz (miss_of_mem_copyLink (mem_erase.1 hz).1 hcS hcL).2).elim
        simpa using h2
      have hge2 : ∀ z ∈ U.erase v, copies S z ≤ copies (boxLink G q S₀ ⟨v, j⟩) z + 2 := by
        intro z hz
        have h2 := copies_le_copies_add (T := boxLink G q S₀ ⟨v, j⟩) (S := S) {i, j}
          fun c hcS hcL => (miss_of_mem_copyLink (mem_erase.1 hz).1 hcS hcL).1
        have h3 : ({i, j} : Finset (Fin q)).card ≤ 2 := card_le_two
        omega
      have hweak : ∀ z ∈ U.erase v, 1 ≤ (nbr G (U.erase v) z).card →
          copies (boxLink G q S₀ ⟨v, j⟩) z < 4 → G.Adj v z := by
        intro z hz h1 h2
        by_contra hvz
        have := hge z hz hvz
        have := hP z (mem_erase.1 hz).2 (mem_erase.1 hz).1
          (h1.trans (card_nbr_erase_le U v z))
        omega
      refine ⟨fun z hz => ?_, fun z hz h1 h2 => ?_, fun z hz z' hz' hzz' h1 h1' h2 => ?_⟩
      · by_cases hvz : G.Adj v z
        · have := hP z (mem_erase.1 hz).2 (mem_erase.1 hz).1
            (card_pos.2 ⟨v, mem_filter.2 ⟨hvU, G.adj_symm hvz⟩⟩)
          have := hge2 z hz
          omega
        · have := hge z hz hvz
          have := ha z (mem_erase.1 hz).2
          omega
      · have hvz := hweak z hz h1 h2
        have h3 := card_nbr_erase_of_adj hvU (G.adj_symm hvz) (U := U)
        have h4 := hdeg U z
        have h5 := hP z (mem_erase.1 hz).2 (mem_erase.1 hz).1 (by omega)
        have h6 := hge2 z hz
        omega
      · have hvz := hweak z hz h1 h2
        have hvz' : ¬ G.Adj v z' := fun h =>
          hzz' (eq_of_mem_nbr hdv (mem_erase.1 hz).2 (mem_erase.1 hz').2 hvz h)
        have := hge z' hz' hvz'
        have := hP z' (mem_erase.1 hz').2 (mem_erase.1 hz').1
          (h1'.trans (card_nbr_erase_le U v z'))
        omega

/-- **Hell's lemma for paths** (arXiv:0704.2713, Lemma "conn-constr-comp-path"; Theorem 3.3 of
arXiv:1710.09434): for a graph `G` on `n` vertices whose induced subgraphs have maximum degree at
most two and a vertex of degree at most one (a disjoint union of paths) and `q ≥ 4`, the
independence complex of `G □ K_q` is `(n - 2)`-connected. -/
theorem isConnBelow_indCx_boxGraph_of_paths [Fintype V] [Nonempty V] (hq : 4 ≤ q)
    (hdeg : ∀ (U : Finset V) z, (nbr G U z).card ≤ 2)
    (hleaf : ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, (nbr G U v).card ≤ 1) :
    IsConnBelow (Fintype.card V - 1) (indCx (boxGraph G q)).Realization := by
  have hcard : (univ : Finset V).card = Fintype.card V - 1 + 1 := by
    rw [card_univ]
    have := Fintype.card_pos (α := V)
    omega
  refine boxConn_univ_iff.1 (boxConn_of_hellInv hdeg hleaf _ univ univ hcard
    (fun _ _ => mem_univ _) ⟨fun z _ => ?_, fun z _ _ h => ?_, fun z _ _ _ _ _ _ h => ?_⟩) <;>
    rw [copies_univ] at * <;> omega

omit [DecidableEq V] in
/-- A graph with an injective rank in which every vertex has at most one neighbour of larger rank
and at most one of smaller rank is a disjoint union of paths: every induced subgraph has maximum
degree at most two, and its vertex of largest rank has degree at most one. -/
theorem pathConditions_of_rank (φ : V → ℕ) (hφ : Function.Injective φ)
    (hup : ∀ x y z, G.Adj x y → G.Adj x z → φ x < φ y → φ x < φ z → y = z)
    (hdown : ∀ x y z, G.Adj x y → G.Adj x z → φ y < φ x → φ z < φ x → y = z) :
    (∀ (U : Finset V) z, (nbr G U z).card ≤ 2) ∧
      ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, (nbr G U v).card ≤ 1 := by
  have hne : ∀ x y, G.Adj x y → φ x ≠ φ y := fun x y h e => G.loopless.irrefl x (hφ e ▸ h)
  have hdn : ∀ (U : Finset V) z, ((nbr G U z).filter fun y => φ y < φ z).card ≤ 1 :=
    fun U z => card_le_one.2 fun y hy y' hy' => hdown z y y' (mem_filter.1 (mem_filter.1 hy).1).2
      (mem_filter.1 (mem_filter.1 hy').1).2 (mem_filter.1 hy).2 (mem_filter.1 hy').2
  refine ⟨fun U z => ?_, fun U hU => ?_⟩
  · have hupc : ((nbr G U z).filter fun y => ¬ φ y < φ z).card ≤ 1 := by
      refine card_le_one.2 fun y hy y' hy' => ?_
      have h1 := (mem_filter.1 (mem_filter.1 hy).1).2
      have h2 := (mem_filter.1 (mem_filter.1 hy').1).2
      have := hne z y h1
      have := hne z y' h2
      have := (mem_filter.1 hy).2
      have := (mem_filter.1 hy').2
      exact hup z y y' h1 h2 (by omega) (by omega)
    have := card_filter_add_card_filter_not (s := nbr G U z) (fun y => φ y < φ z)
    have := hdn U z
    omega
  · obtain ⟨v, hv, hmax⟩ := U.exists_max_image φ hU
    refine ⟨v, hv, le_trans (card_le_card fun y hy => mem_filter.2 ⟨hy, ?_⟩) (hdn U v)⟩
    have := hmax y (mem_filter.1 hy).1
    have := hne v y (mem_filter.1 hy).2
    omega

end IndCx

end TopComb
