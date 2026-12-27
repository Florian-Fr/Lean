module

public import TopComb.ColorfulCaratheodory.OrientedMatroidVectors

/-!
# A colorful Carathéodory theorem for three classes of three points

Let the nine points `(i, j)`, `i, j ∈ {0, 1, 2}`, be divided into the three classes `U i` of the
points with the first coordinate `i`. Delete the three edges between `(i, k)` and `(j, k)` with
`{i, j, k} = {0, 1, 2}` from the join `U 0 * U 1 * U 2`, together with the faces that contain them.
If every class contains a positive circuit of an oriented matroid of rank at most `2`, then some
face of the remaining complex contains a positive circuit.

* `OrientedMatroid.threeClassAdj`, `OrientedMatroid.threeClassComplex`: the graph and the complex.
* `OrientedMatroid.exists_mem_threeClassComplex_containsPosCircuit`: the theorem for oriented
  matroids.
* `OrientedMatroid.exists_mem_threeClassComplex_zero_mem_convexHull`: the theorem for nine vectors
  in a space of dimension at most `2` over an ordered field.

The proof verifies the conditions of `Leray.IsNearPredLeray.exists_notMem`: the complex is
homologically `1`-connected, and every induced subcomplex that has a vertex in each class is
connected. For the first statement the vertices are added one at a time in an order for which the
link of each vertex is empty or connected in the preceding part.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

open Finset TopComb.SetChain

namespace TopComb.OrientedMatroid

/-- The graph of the complex `threeClassComplex` on the points `(i, j)`: two points are adjacent if
their first coordinates are different, except for the pairs `(i, k)`, `(j, k)` with
`{i, j, k} = {0, 1, 2}`. -/
def threeClassAdj (x y : Fin 3 × Fin 3) : Prop :=
  x.1 ≠ y.1 ∧ ¬(x.2 = y.2 ∧ x.1 ≠ x.2 ∧ y.1 ≠ y.2)

instance : DecidableRel threeClassAdj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The complex that remains of the join of the three classes `{(i, j) | j}` after the deletion of
the edges `{(1, 0), (2, 0)}`, `{(2, 1), (0, 1)}`, `{(0, 2), (1, 2)}` and of the faces that contain
them. -/
def threeClassComplex : Set (Finset (Fin 3 × Fin 3)) :=
  {s | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → threeClassAdj x y}

theorem isLowerSet_threeClassComplex : IsLowerSet threeClassComplex :=
  fun _ _ hts hs x hx y hy => hs x (hts hx) y (hts hy)

/-- The faces of the complex are the sets with at most one point of each class that contain none of
the three deleted edges. -/
theorem mem_threeClassComplex_iff {s : Finset (Fin 3 × Fin 3)} : s ∈ threeClassComplex ↔
    Set.InjOn Prod.fst (s : Set (Fin 3 × Fin 3)) ∧ ¬{(1, 0), (2, 0)} ⊆ s ∧ ¬{(2, 1), (0, 1)} ⊆ s ∧
      ¬{(0, 2), (1, 2)} ⊆ s := by
  simp only [insert_subset_iff, singleton_subset_iff]
  constructor
  · refine fun h => ⟨fun x hx y hy hxy => ?_, ?_, ?_, ?_⟩
    · by_contra hne
      exact (h x hx y hy hne).1 hxy
    all_goals exact fun h' => absurd (h _ h'.1 _ h'.2 (by decide)) (by decide)
  · rintro ⟨h, h0, h1, h2⟩ x hx y hy hxy
    refine ⟨fun h' => hxy (h hx hy h'), fun h' => ?_⟩
    have key : ∀ x y : Fin 3 × Fin 3, x ≠ y → (x.2 = y.2 ∧ x.1 ≠ x.2 ∧ y.1 ≠ y.2) → x.1 ≠ y.1 →
        ((x = (1, 0) ∧ y = (2, 0)) ∨ (y = (1, 0) ∧ x = (2, 0))) ∨
        ((x = (2, 1) ∧ y = (0, 1)) ∨ (y = (2, 1) ∧ x = (0, 1))) ∨
        ((x = (0, 2) ∧ y = (1, 2)) ∨ (y = (0, 2) ∧ x = (1, 2))) := by decide
    rcases key x y hxy h' fun h' => hxy (h hx hy h') with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h0 ⟨hx, hy⟩, h0 ⟨hy, hx⟩, h1 ⟨hx, hy⟩, h1 ⟨hy, hx⟩, h2 ⟨hx, hy⟩, h2 ⟨hy, hx⟩]

private theorem adj_symm : ∀ x y, threeClassAdj x y → threeClassAdj y x := by decide

private theorem adj_of_not_adj : ∀ x y : Fin 3 × Fin 3, x.1 ≠ y.1 → ¬threeClassAdj x y →
    ∀ w : Fin 3 × Fin 3, w.1 ≠ x.1 → w.1 ≠ y.1 → threeClassAdj x w ∧ threeClassAdj w y := by
  decide

/-- The graph induced on a set with a point of every class is connected. -/
private theorem reach_of_forall_class {W : Finset (Fin 3 × Fin 3)} (hW : ∀ i, ∃ x ∈ W, x.1 = i) :
    ∀ x ∈ W, ∀ y ∈ W,
      Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ threeClassAdj a b) x y := by
  -- points of different classes
  have h3 : ∀ x ∈ W, ∀ y ∈ W, x.1 ≠ y.1 →
      Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ threeClassAdj a b) x y := by
    intro x hx y hy hxy
    by_cases h : threeClassAdj x y
    · exact .single ⟨hx, hy, h⟩
    have key : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hk1, hk2⟩ := key _ _ hxy
    obtain ⟨w, hw, rfl⟩ := hW k
    obtain ⟨h4, h5⟩ := adj_of_not_adj x y hxy h w hk1 hk2
    exact .tail (.single ⟨hx, hw, h4⟩) ⟨hw, hy, h5⟩
  intro r hr v hv
  by_cases h : r.1 = v.1
  · obtain ⟨i, hi⟩ : ∃ i, i ≠ r.1 := exists_ne r.1
    obtain ⟨w, hw, rfl⟩ := hW i
    exact (h3 r hr w hw hi.symm).trans (h3 w hw v hv (h ▸ hi))
  · exact h3 r hr v hv h

/-! ### Cliques of a graph -/

section Cliques

variable {P : Type*} [LinearOrder P] {adj : P → P → Prop} {R : Type*} [CommRing R]

omit [LinearOrder P] in
private theorem isLowerSet_cliques :
    IsLowerSet {s : Finset P | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y} :=
  fun _ _ hts hs x hx y hy => hs x (hts hx) y (hts hy)

private theorem pair_mem (hadj : ∀ x y, adj x y → adj y x) {x y : P} (h : adj x y) :
    {x, y} ∈ {s : Finset P | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y} := by
  intro a ha b hb hab
  rw [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, h, hadj _ _ h, absurd rfl hab]

/-- The complex of the cliques of a connected graph is connected. -/
private theorem acyc_cliques_of_reach [Fintype P] (hadj : ∀ x y, adj x y → adj y x) {W : Finset P}
    {r : P} (hr : r ∈ W)
    (h : ∀ v ∈ W, Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ adj a b) r v) :
    ∀ m < 2, Acyc R (Leray.induced {s | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y} W) m := by
  intro m hm
  interval_cases m
  · exact acyc_zero R (w := r) ⟨fun a ha b hb hab => absurd ((mem_singleton.1 ha).trans
      (mem_singleton.1 hb).symm) hab, singleton_subset_iff.2 hr⟩
  · refine acyc_one_of_reach R (r := r) fun v hv => ?_
    exact Relation.ReflTransGen.mono (fun a b h => ⟨pair_mem hadj h.2.2,
      insert_subset h.1 (singleton_subset_iff.2 h.2.1)⟩) _ _ (h v (singleton_subset_iff.1 hv.2))

/-- The step of the induction: a vertex whose link in the preceding part is connected or empty. -/
private theorem acyc_cliques_insert [Fintype P] (hadj : ∀ x y, adj x y → adj y x) {W W' : Finset P}
    (e r : P) (he : e ∉ W) (hW' : ∀ x, x ∈ W' ↔ x = e ∨ x ∈ W)
    (h : Acyc R (Leray.induced {s | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y} W) 2)
    (hr : ∀ v ∈ W, adj v e → Relation.ReflTransGen
      (fun a b => (a ∈ W ∧ adj a e) ∧ (b ∈ W ∧ adj b e) ∧ adj a b) r v) :
    Acyc R (Leray.induced {s | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y} W') 2 := by
  obtain rfl : W' = insert e W := by
    ext x
    rw [hW', mem_insert]
  refine Leray.acyc_of_boundsIn (v := e) (Leray.isLowerSet_induced isLowerSet_cliques _)
    ?_ (Leray.Acyc.boundsIn ?_ _)
  · rwa [Leray.vertexDeletion_induced, erase_insert he]
  rw [Leray.vertexLink_induced_insert]
  refine acyc_one_of_reach R (r := r) fun v hv => ?_
  have hvW : v ∈ W := singleton_subset_iff.1 hv.2
  have hve : adj v e := hv.1.2 v (by simp) e (by simp) fun h => he (h ▸ hvW)
  refine Relation.ReflTransGen.mono ?_ _ _ (hr v hvW hve)
  rintro x y ⟨⟨hx, hxe⟩, ⟨hy, hye⟩, hxy⟩
  have h1 : e ∉ ({x, y} : Finset P) := fun h => by
    rcases mem_insert.1 h with rfl | h
    · exact he hx
    · exact he (mem_singleton.1 h ▸ hy)
  refine ⟨⟨h1, ?_⟩, insert_subset hx (singleton_subset_iff.2 hy)⟩
  intro a ha b hb hab
  rw [mem_insert, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [absurd rfl hab, hadj _ _ hxe, hadj _ _ hye, hxe, absurd rfl hab, hxy, hye,
    hadj _ _ hxy, absurd rfl hab]

end Cliques

/-- The vertex `e` is not in `W`, and `r` is connected to every neighbor of `e` in `W` by a path of
length at most `2` in the set `L` of these neighbors. -/
private def LinkStep (e r : Fin 3 × Fin 3) (W : Finset (Fin 3 × Fin 3)) : Prop :=
  e ∉ W ∧ let L := W.filter (threeClassAdj · e)
    ∀ v ∈ L, r = v ∨ r ∈ L ∧ (threeClassAdj r v ∨ ∃ w ∈ L, threeClassAdj r w ∧ threeClassAdj w v)

private instance (e r : Fin 3 × Fin 3) (W : Finset (Fin 3 × Fin 3)) : Decidable (LinkStep e r W) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem linkStep₁ : LinkStep (0, 0) (0, 0) ∅ := by decide

private theorem linkStep₂ : LinkStep (1, 0) (0, 0) {(0, 0)} := by decide

private theorem linkStep₃ : LinkStep (0, 1) (1, 0) {(1, 0), (0, 0)} := by decide

private theorem linkStep₄ : LinkStep (0, 2) (1, 0) {(0, 1), (1, 0), (0, 0)} := by decide

private theorem linkStep₅ : LinkStep (2, 1) (1, 0) {(0, 2), (0, 1), (1, 0), (0, 0)} := by decide

private theorem linkStep₆ : LinkStep (2, 2) (1, 0) {(2, 1), (0, 2), (0, 1), (1, 0), (0, 0)} := by
  decide

private theorem linkStep₇ :
    LinkStep (1, 1) (0, 0) {(2, 2), (2, 1), (0, 2), (0, 1), (1, 0), (0, 0)} := by
  decide

private theorem linkStep₈ :
    LinkStep (1, 2) (0, 0) {(1, 1), (2, 2), (2, 1), (0, 2), (0, 1), (1, 0), (0, 0)} := by
  decide

private theorem linkStep₉ :
    LinkStep (2, 0) (0, 0) {(1, 2), (1, 1), (2, 2), (2, 1), (0, 2), (0, 1), (1, 0), (0, 0)} := by
  decide

private theorem insert_eq_univ : ({(2, 0), (1, 2), (1, 1), (2, 2), (2, 1), (0, 2), (0, 1), (1, 0),
    (0, 0)} : Finset (Fin 3 × Fin 3)) = univ := by
  decide

/-- The step of the induction for a vertex with the property `LinkStep`. -/
private theorem acyc_threeClassComplex_insert (_ : LinearOrder (Fin 3 × Fin 3)) {R : Type*}
    [CommRing R] {W : Finset (Fin 3 × Fin 3)} (e r : Fin 3 × Fin 3)
    (h : Acyc R (Leray.induced threeClassComplex W) 2)
    (hr : LinkStep e r W) : Acyc R (Leray.induced threeClassComplex (insert e W)) 2 := by
  refine acyc_cliques_insert adj_symm e r hr.1 (fun x => mem_insert) h fun v hv hve => ?_
  rcases hr.2 v (mem_filter.2 ⟨hv, hve⟩) with rfl | ⟨h1, h2 | ⟨w, hw, h3, h4⟩⟩
  · exact .refl
  · exact .single ⟨mem_filter.1 h1, ⟨hv, hve⟩, h2⟩
  · exact .tail (.single ⟨mem_filter.1 h1, (mem_filter (p := (threeClassAdj · e))).1 hw, h3⟩)
      ⟨(mem_filter (p := (threeClassAdj · e))).1 hw, ⟨hv, hve⟩, h4⟩

/-- The complex has no homology in degree `1`. -/
private theorem acyc_threeClassComplex_two (o : LinearOrder (Fin 3 × Fin 3)) {R : Type*}
    [CommRing R] : Acyc R threeClassComplex 2 := by
  have h0 : Acyc R (Leray.induced threeClassComplex ∅) 2 := Leray.acyc_of_card_ne fun s hs h => by
    rw [Finset.subset_empty.1 hs.2] at h
    simp at h
  have h1 := acyc_threeClassComplex_insert o _ _ h0 linkStep₁
  have h2 := acyc_threeClassComplex_insert o _ _ h1 linkStep₂
  have h3 := acyc_threeClassComplex_insert o _ _ h2 linkStep₃
  have h4 := acyc_threeClassComplex_insert o _ _ h3 linkStep₄
  have h5 := acyc_threeClassComplex_insert o _ _ h4 linkStep₅
  have h6 := acyc_threeClassComplex_insert o _ _ h5 linkStep₆
  have h7 := acyc_threeClassComplex_insert o _ _ h6 linkStep₇
  have h8 := acyc_threeClassComplex_insert o _ _ h7 linkStep₈
  have h9 := acyc_threeClassComplex_insert o _ _ h8 linkStep₉
  rw [insert_empty_eq, insert_eq_univ] at h9
  convert h9 using 1
  ext s
  exact (and_iff_left (subset_univ s)).symm

/-- **Three classes of three points** (Theorem 2.6 of arXiv:2607.06172 for oriented matroids). Let
`M` be an oriented matroid of rank at most `2` on the points `(i, j)`, `i, j ∈ {0, 1, 2}`, such that
each of the three classes `{(i, j) | j}` contains a positive circuit. Then some face of the complex
that remains of the join of the three classes after the deletion of the edges `{(1, 0), (2, 0)}`,
`{(2, 1), (0, 1)}`, `{(0, 2), (1, 2)}` contains a positive circuit. -/
theorem exists_mem_threeClassComplex_containsPosCircuit {M : OrientedMatroid (Fin 3 × Fin 3)}
    (hM : M.rank ≤ 2) (h : ∀ i, M.ContainsPosCircuit {x | x.1 = i}) :
    ∃ s ∈ threeClassComplex, M.ContainsPosCircuit s := by
  obtain ⟨o⟩ := exists_linearOrder (Fin 3 × Fin 3)
  have hconn : ∀ W : Finset (Fin 3 × Fin 3), (∀ i, ∃ x ∈ W, x.1 = i) →
      ∀ m < 2, Acyc ℚ (Leray.induced threeClassComplex W) m := fun W hW =>
    let ⟨r, hr, _⟩ := hW 0
    acyc_cliques_of_reach adj_symm hr (reach_of_forall_class hW r hr)
  have huniv : Leray.induced threeClassComplex univ = threeClassComplex := by
    ext s
    simp [Leray.mem_induced]
  have h1 : ∀ m ≤ 2, Acyc ℚ threeClassComplex m := fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · rw [← huniv]
      exact hconn univ (fun i => ⟨(i, 0), mem_univ _, rfl⟩) m hm
    · exact acyc_threeClassComplex_two o
  have h2 : ∀ σ ∈ M.supportComplex, ∀ i, ∃ x ∉ σ, x.1 = i := fun σ hσ i => by
    by_contra! hcon
    refine hσ ((h i).mono fun x hx => ?_)
    by_contra hxσ
    exact hcon x hxσ hx
  obtain ⟨s, hs, hsM⟩ := (isNearPredLeray_supportComplex ℚ M hM).exists_notMem
    M.isLowerSet_supportComplex isLowerSet_threeClassComplex ⟨∅, by simp [threeClassComplex]⟩
    h1 fun σ hσ _ => hconn _ fun i =>
      let ⟨x, hx, hi⟩ := h2 σ hσ i
      ⟨x, by simp [hx], hi⟩
  exact ⟨s, hs, not_not.1 hsM⟩

/-- **Three classes of three points** (Theorem 2.6 of arXiv:2607.06172), for vectors `A (i, j)` in a
space of dimension at most `2` over an ordered field: if `0` is in the convex hull of `A (i, 0)`,
`A (i, 1)`, `A (i, 2)` for every `i`, then `0` is in the convex hull of the vectors of some face of
`threeClassComplex`. -/
theorem exists_mem_threeClassComplex_zero_mem_convexHull {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Module.finrank K V ≤ 2) (A : Fin 3 × Fin 3 → V)
    (h : ∀ i, (0 : V) ∈ convexHull K (A '' {x | x.1 = i})) :
    ∃ s ∈ threeClassComplex, (0 : V) ∈ convexHull K (A '' s) := by
  simp only [← containsPosCircuit_ofVectors_iff] at h ⊢
  exact exists_mem_threeClassComplex_containsPosCircuit (rank_ofVectors_le.trans hV) h

end TopComb.OrientedMatroid
