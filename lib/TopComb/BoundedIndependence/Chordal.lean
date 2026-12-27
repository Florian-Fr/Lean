module

public import TopComb.BoundedIndependence.Basic
public import TopComb.MonomialIdeals.Chordal

/-!
# Chordal graphs and bounded independence number

For a chordal graph `G` the complex `Iₙ(G)` of the sets of vertices without an independent set of
size `n` is `(n - 1)`-collapsible
(`TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal`), and its
collapsibility number is `n - 1` if `G` has an independent set with `n` elements
(`TopComb.BoundedIndependence.collapsibilityNumber_boundedIndepComplex_eq_of_isChordal`).

The proof is by induction on the number of vertices. A vertex `v` is simplicial if its neighbours
form a clique. For a simplicial vertex the link of `v` in `Iₙ(G)` is the join of the simplex on the
neighbours of `v` with the complex `Iₙ₋₁` of the graph without `v` and its neighbours.

* `TopComb.BoundedIndependence.exists_isClique_filter_adj`: in a chordal graph every nonempty finite
  set `W` of vertices has an element whose neighbours in `W` form a clique (Lekkerkerker and
  Boland). The proof shows more: for `a ∈ W` that is not adjacent to all other elements of `W` there
  is such an element that is not adjacent to `a`.
* `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isClique_neighborSet`: the step
  for a simplicial vertex.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 4.
* C. Lekkerkerker, J. Boland, *Representation of a finite graph by a set of intervals on the real
  line*, Fund. Math. 51 (1962), 45–64.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.MonomialIdeals TopComb.SetChain

namespace TopComb.BoundedIndependence

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-! ### Simplicial vertices -/

/-- Let `x` and `y` be different neighbours of `a` in a chordal graph that are joined by a walk
whose other vertices are in a set `C` that contains no neighbour of `a`, and `a ∉ C`. Then `x` and
`y` are adjacent. -/
theorem adj_of_isChordal_of_reflTransGen (hG : IsChordal G) {C : Finset V} {a x y : V}
    (haC : a ∉ C) (hC : ∀ c ∈ C, ¬ G.Adj a c) (hx : G.Adj a x) (hy : G.Adj a y) (hxy : x ≠ y)
    (h : Relation.ReflTransGen (fun u w => G.Adj u w ∧ (u ∈ C ∨ u = x ∨ u = y) ∧
      (w ∈ C ∨ w = x ∨ w = y)) x y) : G.Adj x y := by
  classical
  have : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have hN : ∀ z, z ∈ ({x, y} : Finset V) ↔ z ∈ insert a (insert x (insert y C)) ∧ G.Adj a z := by
    intro z
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.inr (.inl rfl), hx⟩
      · exact ⟨.inr (.inr (.inl rfl)), hy⟩
    · rintro ⟨rfl | rfl | rfl | hz, hz'⟩
      · exact absurd hz' (G.irrefl)
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd hz' (hC z hz)
  have hmem : ∀ u, (u ∈ C ∨ u = x ∨ u = y) → u ∈ (insert a (insert x (insert y C))).erase a := by
    rintro u (hu | rfl | rfl)
    · exact mem_erase.2 ⟨fun h => haC (h ▸ hu), by simp [hu]⟩
    · exact mem_erase.2 ⟨hx.ne', by simp⟩
    · exact mem_erase.2 ⟨hy.ne', by simp⟩
  have h1 := hG.reach_neighbors hN (by simp) (by simp)
    (Relation.ReflTransGen.mono (fun u w huw => ⟨huw.1, hmem u huw.2.1, hmem w huw.2.2⟩) _ _ h)
  -- a walk in `{x, y}` from `x` to `y` uses the edge `{x, y}`
  by_contra hadj
  have h2 : ∀ z, Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ cliqueFaces G {x, y}) x z →
      z = x := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      have h3 : c ∈ ({b, y} : Finset V) := hbc.1 (by simp)
      rcases mem_insert.1 h3 with rfl | h3
      · rfl
      · obtain rfl := mem_singleton.1 h3
        exact absurd (hbc.2 (by simp) (by simp) hxy) hadj
  exact hxy (h2 y h1).symm

/-- In a chordal graph let `a` and `b` be different nonadjacent elements of a finite set `W` of
vertices. Then some element of `W` that is different from `a` and not adjacent to `a` has the
property that its neighbours in `W` form a clique. -/
theorem exists_isClique_of_not_adj (hG : IsChordal G) (W : Finset V) {a b : V} (ha : a ∈ W)
    (hb : b ∈ W) (hab : b ≠ a) (hadj : ¬ G.Adj a b) :
    ∃ z ∈ W, z ≠ a ∧ ¬ G.Adj a z ∧ G.IsClique {x | x ∈ W ∧ G.Adj z x} := by
  classical
  induction W using Finset.strongInduction generalizing a b with
  | H W ih =>
  -- the component `C` of `b` in the set of the elements that are not adjacent to `a`
  let r : V → V → Prop := fun u w => G.Adj u w ∧ (u ∈ W ∧ u ≠ a ∧ ¬ G.Adj a u) ∧
    (w ∈ W ∧ w ≠ a ∧ ¬ G.Adj a w)
  have : Std.Symm r := ⟨fun u w h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  have hsymm : ∀ u w, Relation.ReflTransGen r u w → Relation.ReflTransGen r w u := fun u w h =>
    Std.Symm.symm u w h
  let C : Finset V := W.filter fun x => Relation.ReflTransGen r b x
  have hCprop : ∀ x ∈ C, x ∈ W ∧ x ≠ a ∧ ¬ G.Adj a x := fun x hx => by
    have h1 := (mem_filter.1 hx).2
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨y, -, hy⟩
    · exact ⟨hb, hab, hadj⟩
    · exact hy.2.2
  have hbC : b ∈ C := mem_filter.2 ⟨hb, .refl⟩
  -- the neighbours of `a` with a neighbour in `C`
  let S : Finset V := W.filter fun x => G.Adj a x ∧ ∃ c ∈ C, G.Adj c x
  have hclosed : ∀ c ∈ C, ∀ x ∈ W, G.Adj c x → x ∈ C ∪ S := by
    intro c hc x hx hcx
    by_cases hax : G.Adj a x
    · exact mem_union_right _ (mem_filter.2 ⟨hx, hax, c, hc, hcx⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨hx, ?_⟩)
      have hxa : x ≠ a := by
        rintro rfl
        exact (hCprop c hc).2.2 hcx.symm
      exact (mem_filter.1 hc).2.tail ⟨hcx, hCprop c hc, hx, hxa, hax⟩
  have hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨-, hax, c, hc, hcx⟩ := mem_filter.1 hx
    obtain ⟨-, hay, c', hc', hcy⟩ := mem_filter.1 hy
    refine adj_of_isChordal_of_reflTransGen hG (C := C) (fun h => (hCprop a h).2.1 rfl)
      (fun c hc => (hCprop c hc).2.2) hax hay hxy ?_
    have h1 : Relation.ReflTransGen r c c' :=
      (hsymm _ _ (mem_filter.1 hc).2).trans (mem_filter.1 hc').2
    have h2 : ∀ z, Relation.ReflTransGen r c z → z ∈ C ∧
        Relation.ReflTransGen (fun u w => G.Adj u w ∧ (u ∈ C ∨ u = x ∨ u = y) ∧
          (w ∈ C ∨ w = x ∨ w = y)) c z := by
      intro z hz
      induction hz with
      | refl => exact ⟨hc, .refl⟩
      | @tail u w _ huw ih =>
        have h3 : w ∈ C := mem_filter.2 ⟨huw.2.2.1, (mem_filter.1 ih.1).2.tail huw⟩
        exact ⟨h3, ih.2.tail ⟨huw.1, .inl ih.1, .inl h3⟩⟩
    exact (Relation.ReflTransGen.head ⟨hcx.symm, .inr (.inl rfl), .inl hc⟩ (h2 c' h1).2).tail
      ⟨hcy, .inl hc', .inr (.inr rfl)⟩
  have hsub : C ∪ S ⊂ W := by
    refine (ssubset_iff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))).2
      ⟨a, ha, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · exact (hCprop a h).2.1 rfl
    · exact G.irrefl (mem_filter.1 h).2.1
  -- it suffices to find a suitable element of `C` for the set `C ∪ S`
  suffices key : ∃ z ∈ C, G.IsClique {x | x ∈ C ∪ S ∧ G.Adj z x} by
    obtain ⟨z, hz, hz'⟩ := key
    obtain ⟨h1, h2, h3⟩ := hCprop z hz
    exact ⟨z, h1, h2, h3, fun x hx y hy hxy =>
      hz' ⟨hclosed z hz x hx.1 hx.2, hx.2⟩ ⟨hclosed z hz y hy.1 hy.2, hy.2⟩ hxy⟩
  by_cases hs : ∃ s ∈ S, ∃ t ∈ C ∪ S, t ≠ s ∧ ¬ G.Adj s t
  · obtain ⟨s, hs, t, ht, hts, hst⟩ := hs
    obtain ⟨z, hz, hzs, hsz, hz'⟩ := ih _ hsub (mem_union_right _ hs) ht hts hst
    exact ⟨z, (mem_union.1 hz).resolve_right fun h => hsz (hS s hs z h hzs.symm), hz'⟩
  · push Not at hs
    by_cases hc : ∃ c ∈ C, ∃ t ∈ C ∪ S, t ≠ c ∧ ¬ G.Adj c t
    · obtain ⟨c, hc, t, ht, htc, hct⟩ := hc
      obtain ⟨z, hz, hzc, hcz, hz'⟩ := ih _ hsub (mem_union_left _ hc) ht htc hct
      exact ⟨z, (mem_union.1 hz).resolve_right fun h =>
        hcz (hs z h c (mem_union_left _ hc) hzc.symm).symm, hz'⟩
    · push Not at hc
      refine ⟨b, hbC, fun x hx y hy hxy => ?_⟩
      rcases mem_union.1 hx.1 with h | h
      · exact hc x h y hy.1 hxy.symm
      · exact hs x h y hy.1 hxy.symm

/-- **Simplicial vertices** (Lekkerkerker and Boland; Theorem 2.6 of arXiv:1912.12605). In a chordal
graph every nonempty finite set `W` of vertices has an element whose neighbours in `W` form a
clique. -/
theorem exists_isClique_filter_adj (hG : IsChordal G) {W : Finset V} (hW : W.Nonempty) :
    ∃ z ∈ W, G.IsClique {x | x ∈ W ∧ G.Adj z x} := by
  by_cases h : ∃ a ∈ W, ∃ b ∈ W, b ≠ a ∧ ¬ G.Adj a b
  · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h
    obtain ⟨z, hz, -, -, hz'⟩ := exists_isClique_of_not_adj hG W ha hb hab hadj
    exact ⟨z, hz, hz'⟩
  · push Not at h
    obtain ⟨a, ha⟩ := hW
    exact ⟨a, ha, fun x hx y hy hxy => h x hx.1 y hy.1 hxy.symm⟩

/-! ### The step for a simplicial vertex -/

/-- The link of a simplicial vertex `v` of the graph induced on `W`: a set `s` without `v` is in the
link of `v` in `Iₘ₊₁` if and only if its elements that are not adjacent to `v` form a set in `Iₘ`.
-/
theorem mem_link_boundedIndepComplex_iff [DecidableEq V] {W : Finset V} {v : V} (hv : v ∈ W)
    (hW : G.IsClique {x | x ∈ W ∧ G.Adj v x}) {N : Finset V} (hN : ∀ x, x ∈ N ↔ x ∈ W ∧ G.Adj v x)
    {m : ℕ} {s : Finset V} :
    s ∈ link (induced (boundedIndepComplex G (m + 1)) W) {v} ↔
      s ⊆ W.erase v ∧ s \ N ∈ boundedIndepComplex G m := by
  rw [mem_link, disjoint_singleton_right, union_comm, ← insert_eq, mem_induced, insert_subset_iff,
    subset_erase]
  constructor
  · rintro ⟨hvs, h, -, hsW⟩
    refine ⟨⟨hsW, hvs⟩, fun I hI hI' => ?_⟩
    have hvI : v ∉ I := fun h' => hvs (mem_sdiff.1 (hI h')).1
    have h1 := h (insert v I) (insert_subset_insert v (hI.trans sdiff_subset)) (by
      rw [coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      refine ⟨hI', fun x hx _ => ?_⟩
      obtain ⟨hxs, hxN⟩ := mem_sdiff.1 (hI hx)
      have h2 : ¬ G.Adj v x := fun h' => hxN ((hN x).2 ⟨hsW hxs, h'⟩)
      exact ⟨h2, fun h' => h2 h'.symm⟩)
    rw [card_insert_of_notMem hvI] at h1
    omega
  · rintro ⟨⟨hsW, hvs⟩, h⟩
    refine ⟨hvs, fun I hI hI' => ?_, hv, hsW⟩
    -- an independent set has at most one element in the closed neighbourhood of `v`
    have h1 : #(I \ (s \ N)) ≤ 1 := by
      refine card_le_one.2 fun x hx y hy => ?_
      by_contra hxy
      have hcl : ∀ z ∈ I \ (s \ N), z = v ∨ z ∈ W ∧ G.Adj v z := fun z hz => by
        obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
        refine (mem_insert.1 (hI hz1)).imp_right fun hzs => (hN z).1 ?_
        by_contra hzN
        exact hz2 (mem_sdiff.2 ⟨hzs, hzN⟩)
      have hxI := (mem_sdiff.1 hx).1
      have hyI := (mem_sdiff.1 hy).1
      rcases hcl x hx with rfl | hx' <;> rcases hcl y hy with rfl | hy'
      · exact hxy rfl
      · exact hI' hxI hyI hxy hy'.2
      · exact hI' hxI hyI hxy hx'.2.symm
      · exact hI' hxI hyI hxy (hW hx' hy' hxy)
    have h2 := h (I ∩ (s \ N)) inter_subset_right (isIndepSet_mono inter_subset_left hI')
    have h3 := card_sdiff_add_card_inter I (s \ N)
    omega

/-- **The step for a simplicial vertex** (Lemma 4.1 of arXiv:1912.12605), for the graph induced on
the finite set `W`. Let the neighbours of `v ∈ W` in `W` form a clique, and let `U` be the set of
the elements of `W ∖ {v}` that are not adjacent to `v`. If `C(Iₘ₊₁(G[W ∖ v])) ≤ d` and
`C(Iₘ(G[U])) + 1 ≤ d`, then `C(Iₘ₊₁(G[W])) ≤ d`. -/
theorem isCollapsible_induced_of_isClique [DecidableEq V] {W U : Finset V} {v : V} (hv : v ∈ W)
    (hW : G.IsClique {x | x ∈ W ∧ G.Adj v x})
    (hU : ∀ x, x ∈ U ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x) {m d k : ℕ} (hkd : k + 1 ≤ d)
    (h1 : IsCollapsible d (induced (boundedIndepComplex G (m + 1)) (W.erase v)))
    (h2 : IsCollapsible k (induced (boundedIndepComplex G m) U)) :
    IsCollapsible d (induced (boundedIndepComplex G (m + 1)) W) := by
  classical
  have hL := isLowerSet_induced (isLowerSet_boundedIndepComplex G (m + 1)) W
  refine .of_vertexDeletion_of_link hL (v := v) hkd (by
    rwa [← deletion_singleton, deletion_induced, sdiff_singleton_eq_erase]) ?_
  let N : Finset V := W.filter (G.Adj v)
  have hN : ∀ x, x ∈ N ↔ x ∈ W ∧ G.Adj v x := fun x => mem_filter
  have hlk : ∀ s, s ∈ link (induced (boundedIndepComplex G (m + 1)) W) {v} ↔ _ := fun s =>
    mem_link_boundedIndepComplex_iff hv hW hN
  rw [isCollapsible_iff_deletion (U := N) (isLowerSet_link hL {v}) fun s hs => ?_]
  · convert h2 using 1
    ext s
    rw [mem_deletion, hlk, mem_induced]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      rw [sdiff_eq_self_of_disjoint h5] at h4
      refine ⟨h4, fun x hx => ?_⟩
      obtain ⟨h6, h7⟩ := mem_erase.1 (h3 hx)
      exact (hU x).2 ⟨h7, h6, fun h => disjoint_left.1 h5 hx ((hN x).2 ⟨h7, h⟩)⟩
    · rintro ⟨h3, h4⟩
      have h5 : Disjoint s N := disjoint_left.2 fun x hx hxN =>
        ((hU x).1 (h4 hx)).2.2 ((hN x).1 hxN).2
      refine ⟨⟨fun x hx => ?_, by rwa [sdiff_eq_self_of_disjoint h5]⟩, h5⟩
      obtain ⟨h6, h7, -⟩ := (hU x).1 (h4 hx)
      exact mem_erase.2 ⟨h7, h6⟩
  · rw [hlk] at hs ⊢
    refine ⟨fun x hx => ?_, by simpa using hs.2⟩
    by_cases hxN : x ∈ N
    · obtain ⟨h3, h4⟩ := (hN x).1 hxN
      exact mem_erase.2 ⟨h4.ne', h3⟩
    · exact hs.1 (mem_sdiff.2 ⟨hx, hxN⟩)

/-! ### Chordal graphs -/

/-- The bound for the induced subgraphs of a chordal graph. -/
theorem isCollapsible_induced_boundedIndepComplex_of_isChordal (hG : IsChordal G) (n : ℕ)
    (W : Finset V) : IsCollapsible (n - 1) (induced (boundedIndepComplex G n) W) := by
  classical
  induction W using Finset.strongInduction generalizing n with
  | H W ih =>
  match n with
  | 0 =>
    rw [boundedIndepComplex_zero,
      Set.eq_empty_of_forall_notMem fun s (hs : s ∈ induced ∅ W) => hs.1]
    exact isCollapsible_empty _
  | 1 =>
    refine isCollapsible_of_card_le (finite_induced _ _) fun s hs => ?_
    have h1 := hs.1
    rw [boundedIndepComplex_one, Set.mem_singleton_iff] at h1
    simp [h1]
  | m + 2 =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · refine isCollapsible_of_card_le (finite_induced _ _) fun s hs => ?_
      simp [subset_empty.1 hs.2]
    obtain ⟨v, hv, hv'⟩ := exists_isClique_filter_adj hG hW
    let U : Finset V := (W.erase v).filter (¬ G.Adj v ·)
    refine isCollapsible_induced_of_isClique (U := U) (k := m) hv hv' (fun x => ?_) (by omega)
      (ih _ (erase_ssubset hv) (m + 2))
      (ih U ((filter_subset _ _).trans_ssubset (erase_ssubset hv)) (m + 1))
    simp only [U, mem_filter, mem_erase]
    tauto

/-- **Chordal graphs** (Theorem 1.5 of arXiv:1912.12605): for a finite chordal graph `G` the complex
`Iₙ(G)` is `(n - 1)`-collapsible, that is, `C(Iₙ(G)) ≤ n - 1`. -/
theorem isCollapsible_boundedIndepComplex_of_isChordal [Finite V] (hG : IsChordal G) (n : ℕ) :
    IsCollapsible (n - 1) (boundedIndepComplex G n) := by
  have := Fintype.ofFinite V
  have h := isCollapsible_induced_boundedIndepComplex_of_isChordal hG n univ
  rwa [show induced (boundedIndepComplex G n) univ = boundedIndepComplex G n from
    Set.ext fun s => and_iff_left (subset_univ s)] at h

/-- **Equality for chordal graphs** (Section 4 of arXiv:1912.12605): if the finite chordal graph `G`
has an independent set with `n` elements, then `C(Iₙ(G)) = n - 1`. -/
theorem collapsibilityNumber_boundedIndepComplex_eq_of_isChordal [Finite V] (hG : IsChordal G)
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) (hn : #A = n) :
    collapsibilityNumber (boundedIndepComplex G n) = ((n - 1 : ℕ) : ℕ∞) :=
  (isCollapsible_boundedIndepComplex_of_isChordal hG n).collapsibilityNumber_le.antisymm
    (le_collapsibilityNumber_boundedIndepComplex hA hn)

/-- In a finite chordal graph every family of `n ≥ 1` independent sets with `n` elements has a
rainbow independent set with `n` elements: `f_G(n) ≤ n` (Theorem 1.5 and Proposition 1.2 of
arXiv:1912.12605). -/
theorem rainbowIndepNumber_le_of_isChordal [Finite V] (hG : IsChordal G) (hn : 1 ≤ n) :
    rainbowIndepNumber G n ≤ n := by
  have h := rainbowIndepNumber_le_of_isCollapsible
    (isCollapsible_boundedIndepComplex_of_isChordal hG n)
  rwa [Nat.sub_add_cancel hn] at h

end TopComb.BoundedIndependence
