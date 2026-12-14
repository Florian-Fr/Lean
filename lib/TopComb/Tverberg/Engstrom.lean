module

public import TopComb.Tverberg.GraphConstraint

/-!
# Engström's local criterion for the connectivity of `Ind(G □ K_q)`

A. Engström, *A local criterion for Tverberg graphs* (arXiv:1002.3447), Theorem 4.8 of
arXiv:1710.09434: if every vertex `v` of `G` satisfies `2|N(v)| + |N²(v)| < q`, where `N²(v)` is
the set of vertices at distance two from `v`, then the independence complex of `G □ K_q` is
`(n - 2)`-connected, `n` the number of vertices of `G`.

The proof follows Engström's squid induction. One level (`TopComb.IndCx.boxConn_level`) picks a
copy `⟨v, i⟩`, removes the blocking copies `⟨w, i⟩` of the neighbours of `v` with reduction 1 and
then applies reduction 2 at `⟨v, i⟩`. Every link removes one vertex of `G`; a vertex `z` loses
at most two copies for each removed neighbour and at most one copy for each removed vertex at
distance two (a blocking copy `⟨z, i⟩` removed for a neighbour `v` of `z` and a neighbour `w` of
`v` whose link is taken). The invariant `TopComb.IndCx.EngInv` records this count: the number of
copies of `z` exceeds twice the number of its remaining neighbours plus the number of remaining
vertices at distance two.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex Finset

namespace TopComb

namespace IndCx

variable {V : Type} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

/-- The neighbours of `z` in `U`. -/
def nbr (U : Finset V) (z : V) : Finset V :=
  U.filter (G.Adj z)

/-- The vertices of `U` at distance two from `z` through a vertex of `U`. -/
def nbr2 (U : Finset V) (z : V) : Finset V :=
  U.filter fun u => u ≠ z ∧ ¬ G.Adj z u ∧ ∃ v ∈ U, G.Adj z v ∧ G.Adj v u

variable {G}

omit [DecidableEq V] in
theorem mem_nbr {U : Finset V} {z u : V} : u ∈ nbr G U z ↔ u ∈ U ∧ G.Adj z u := mem_filter

theorem mem_nbr2 {U : Finset V} {z u : V} : u ∈ nbr2 G U z ↔
    u ∈ U ∧ u ≠ z ∧ ¬ G.Adj z u ∧ ∃ v ∈ U, G.Adj z v ∧ G.Adj v u := mem_filter

theorem nbr_erase (U : Finset V) (w z : V) : nbr G (U.erase w) z = (nbr G U z).erase w := by
  ext u
  simp only [nbr, mem_filter, mem_erase]
  tauto

theorem card_nbr_erase_le (U : Finset V) (w z : V) :
    (nbr G (U.erase w) z).card ≤ (nbr G U z).card := by
  rw [nbr_erase]
  exact card_erase_le

theorem card_nbr_erase_of_adj {U : Finset V} {w z : V} (hw : w ∈ U) (h : G.Adj z w) :
    (nbr G (U.erase w) z).card + 1 = (nbr G U z).card := by
  rw [nbr_erase]
  exact card_erase_add_one (mem_filter.2 ⟨hw, h⟩)

theorem nbr2_erase_subset (U : Finset V) (w z : V) :
    nbr2 G (U.erase w) z ⊆ (nbr2 G U z).erase w := by
  intro u hu
  simp only [nbr2, mem_filter, mem_erase] at hu ⊢
  obtain ⟨⟨huw, huU⟩, hz, hadj, v, hv, h1, h2⟩ := hu
  exact ⟨huw, huU, hz, hadj, v, hv.2, h1, h2⟩

theorem card_nbr2_erase_le (U : Finset V) (w z : V) :
    (nbr2 G (U.erase w) z).card ≤ (nbr2 G U z).card :=
  (card_le_card (nbr2_erase_subset (G := G) U w z)).trans card_erase_le

theorem card_nbr2_erase_of_mem {U : Finset V} {w z : V} (h : w ∈ nbr2 G U z) :
    (nbr2 G (U.erase w) z).card + 1 ≤ (nbr2 G U z).card := by
  have := card_le_card (nbr2_erase_subset (G := G) U w z)
  rw [card_erase_of_mem h] at this
  have : 0 < (nbr2 G U z).card := card_pos.2 ⟨w, h⟩
  omega

variable {q : ℕ}

variable (G) in
/-- Engström's invariant: every remaining vertex of `G` has more copies than twice the number of
its remaining neighbours plus the number of remaining vertices at distance two. -/
def EngInv (U : Finset V) (S : Finset (Σ _ : V, Fin q)) : Prop :=
  ∀ z ∈ U, 2 * (nbr G U z).card + (nbr2 G U z).card < copies S z

/-- Engström's theorem for induced subcomplexes: if the copies in `S` belong to the `n + 1`
vertices of `U` and satisfy Engström's invariant, the independence complex of `G □ K_q` on `S`
is `(n - 1)`-connected. -/
theorem boxConn_of_engInv :
    ∀ (n : ℕ) (U : Finset V) (S : Finset (Σ _ : V, Fin q)), U.card = n + 1 →
      (∀ y ∈ S, y.1 ∈ U) → EngInv G U S → BoxConn G q n S := by
  intro n
  induction n with
  | zero =>
    intro U S hU _ hinv
    obtain ⟨z, rfl⟩ := card_eq_one.1 hU
    obtain ⟨i, hi⟩ := exists_mem_of_copies_pos
      (lt_of_le_of_lt (Nat.zero_le _) (hinv z (mem_singleton_self z)))
    exact boxConn_zero hi
  | succ n ih =>
    intro U S hU hsupp hinv
    obtain ⟨v, hvU⟩ : U.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, hvi⟩ := exists_mem_of_copies_pos
      (lt_of_le_of_lt (Nat.zero_le _) (hinv v hvU))
    refine boxConn_level hvi ?_ ?_
    · intro T hTS hrem y hyT hvy hyi
      have hwU : y.1 ∈ U := hsupp y (hTS hyT)
      refine ih (U.erase y.1) _ (by rw [card_erase_of_mem hwU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (hTS (mem_filter.1 hz).1)⟩) ?_
      intro z hz
      obtain ⟨hzw, hzU⟩ := mem_erase.1 hz
      have hmiss : ∀ c, (⟨z, c⟩ : Σ _ : V, Fin q) ∈ S →
          (⟨z, c⟩ : Σ _ : V, Fin q) ∉ boxLink G q T y → c = i ∧ (G.Adj v z ∨ G.Adj y.1 z) :=
        fun c hcS hcL => miss_of_mem_blockLink hrem hyi hzw hcS hcL
      have hd := card_nbr_erase_le (G := G) U y.1 z
      have he := card_nbr2_erase_le (G := G) U y.1 z
      have hz' := hinv z hzU
      by_cases hwz : G.Adj y.1 z
      · have h1 := card_nbr_erase_of_adj hwU (G.adj_symm hwz)
        have h2 := copies_le_copies_add {i} fun c hcS hcL =>
          mem_singleton.2 (hmiss c hcS hcL).1
        rw [card_singleton] at h2
        omega
      · by_cases hvz : G.Adj v z
        · have hmem : y.1 ∈ nbr2 G U z := mem_filter.2 ⟨hwU, Ne.symm hzw,
            fun h => hwz (G.adj_symm h), v, hvU, G.adj_symm hvz, hvy⟩
          have h1 := card_nbr2_erase_of_mem hmem
          have h2 := copies_le_copies_add {i} fun c hcS hcL =>
            mem_singleton.2 (hmiss c hcS hcL).1
          rw [card_singleton] at h2
          omega
        · have h2 := copies_le_copies_add ∅ fun c hcS hcL =>
            ((hmiss c hcS hcL).2.elim hvz hwz).elim
          rw [card_empty] at h2
          omega
    · intro j hji hvj
      refine ih (U.erase v) _ (by rw [card_erase_of_mem hvU, hU]; rfl)
        (fun z hz => mem_erase.2 ⟨fst_ne_of_mem_boxLink hz,
          hsupp z (mem_filter.1 (mem_filter.1 hz).1).1⟩) ?_
      intro z hz
      obtain ⟨hzv, hzU⟩ := mem_erase.1 hz
      have hmiss : ∀ c, (⟨z, c⟩ : Σ _ : V, Fin q) ∈ S →
          (⟨z, c⟩ : Σ _ : V, Fin q) ∉
            boxLink G q (S.filter fun y => ¬ (G.Adj v y.1 ∧ y.2 = i)) ⟨v, j⟩ →
          c ∈ ({i, j} : Finset (Fin q)) ∧ G.Adj v z :=
        fun c hcS hcL => miss_of_mem_copyLink hzv hcS hcL
      have hd := card_nbr_erase_le (G := G) U v z
      have he := card_nbr2_erase_le (G := G) U v z
      have hz' := hinv z hzU
      by_cases hvz : G.Adj v z
      · have h1 := card_nbr_erase_of_adj hvU (G.adj_symm hvz)
        have h2 := copies_le_copies_add {i, j} fun c hcS hcL => (hmiss c hcS hcL).1
        have h3 : ({i, j} : Finset (Fin q)).card ≤ 2 := card_le_two
        omega
      · have h2 := copies_le_copies_add ∅ fun c hcS hcL => (hvz (hmiss c hcS hcL).2).elim
        rw [card_empty] at h2
        omega

/-- **Engström's theorem** (arXiv:1002.3447, Theorem 4.8 of arXiv:1710.09434), connectivity
part: if `2|N(v)| + |N²(v)| < q` for every vertex `v` of a graph `G` on `n` vertices, the
independence complex of `G □ K_q` is `(n - 2)`-connected. -/
theorem isConnBelow_indCx_boxGraph_of_engstrom [Fintype V] [Nonempty V]
    (h : ∀ z, 2 * (nbr G univ z).card + (nbr2 G univ z).card < q) :
    IsConnBelow (Fintype.card V - 1) (indCx (boxGraph G q)).Realization := by
  have hcard : (univ : Finset V).card = Fintype.card V - 1 + 1 := by
    rw [card_univ]
    have := Fintype.card_pos (α := V)
    omega
  have := boxConn_of_engInv (G := G) (q := q) _ univ univ hcard (fun _ _ => mem_univ _)
    (fun z _ => (copies_univ z).symm ▸ h z)
  exact boxConn_univ_iff.1 this

end IndCx

end TopComb
