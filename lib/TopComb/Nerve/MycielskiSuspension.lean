module

public import TopComb.Nerve.NeighborhoodComplex
public import TopComb.Nerve.TwoCones
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization

/-!
# Neighborhood complexes of generalized Mycielski graphs

The generalized Mycielski graph `M_r(G)` of a graph `G = (V, E)` (A. Gyárfás, T. Jensen,
M. Stiebitz, *On graphs with strongly independent color-classes*, J. Graph Theory 46 (2004)) has
the vertex set `{z} ∪ V × [r]`: `z` is adjacent to every vertex of `V × {1}`, `(u, i)` is adjacent
to `(v, i + 1)` for every edge `{u, v}` and `i < r`, and a copy of `G` sits on `V × {r}`. Here
(`TopComb.mycielskiGraph r G`) the vertex type is `Option (V × Fin r)`: `none` is `z`, and
`some (v, i)` is the book's `(v, i + 1)`.

* `TopComb.Mycielski.nonempty_homotopyEquiv_suspension`: for `r ≥ 2` and a graph with at least
  one vertex, the neighborhood complex `N(M_r(G))` is homotopy equivalent to the simplicial
  suspension `N(G) * S⁰` (J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 5.9.6).
* `TopComb.Nerve.contractibleSpace_poly_of_isStronglyCollapsible`: a strongly collapsible
  precomplex has a contractible polyhedron.
* `TopComb.Nerve.map_suspension`: relabeling commutes with the simplicial suspension.

The proof covers `N(M_r(G))` by the closed star of `z`, a cone, and the deletion of `z`; their
intersection is the link of `z`, which is the copy `N(G) × {2}` of `N(G)` (the faces containing `z`
are the subsets of the neighbourhoods of the vertices `(v, 1)`). The lemma on two contractible
subcomplexes (`TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf`) gives
`N(M_r(G)) ≃ Σ(link z)`, once the deletion is contractible. The deletion is strongly collapsible:
the levels `1, …, r` form a path for the relation "`i` and `j` occur together in a face",
`2, 4, 6, …, 5, 3, 1` (the faces off `z` lie in `N_G(v) × {i - 1, i + 1}` or in
`N_G(v) × {r - 1, r}`, or in `V × {1}`). Folding this path level by level onto level `1`, a full
simplex, gives a chain of contiguous simplicial maps from the identity to a constant map. The
book gives the proof for `r = 2`, by a deformation retraction of the doubled complex onto
`|N(G)| × [0, 1]`, and leaves `r ≥ 3` as Exercise 5 of Section 5.9; the proof here uses a
different argument that covers every `r ≥ 2`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

namespace Nerve

/-- A strongly collapsible precomplex (the identity is in the contiguity class of a constant map;
J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, Discrete Comput.
Geom. 47 (2012)) has a contractible polyhedron. -/
theorem contractibleSpace_poly_of_isStronglyCollapsible {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} (h : P.IsStronglyCollapsible) :
    ContractibleSpace (Poly P) := by
  have := h.contractibleSpace_realization_vertexComplex
  exact (AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph
    (K := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top P)).symm
    |>.contractibleSpace

/-- Relabeling the vertices of a precomplex commutes with the simplicial suspension. -/
theorem map_suspension {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : PreAbstractSimplicialComplex α) (f : α → β) :
    (suspension P).map (Sum.map f id) = suspension (P.map f) := by
  rw [suspension, map_join, map_id, suspension]

end Nerve

namespace Mycielski

/-! ### Levels -/

/-- Adjacency of levels in `M_r(G)`, with the levels `0, …, r - 1` for the book's `1, …, r`:
consecutive levels, and the last level with itself. -/
def LevelAdj (r : ℕ) (i j : Fin r) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 = r ∧ j.val + 1 = r)

theorem LevelAdj.symm {r : ℕ} {i j : Fin r} (h : LevelAdj r i j) : LevelAdj r j i := by
  unfold LevelAdj at *
  omega

/-- The position of the level `i` on the path `0, 2, 4, …, 5, 3, 1` read from its end `0`: the
levels `i` and `j` lie together in a face of `N(M_r(G))` off `z` only if their positions differ by
at most one. -/
def pos (r i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else r - (i + 1) / 2

/-- The level at position `x` (the inverse of `pos`). -/
def lev (r x : ℕ) : ℕ :=
  if 2 * x < r then 2 * x else 2 * (r - x) - 1

theorem pos_spec (r i : ℕ) :
    (i % 2 = 0 ∧ pos r i = i / 2) ∨ (i % 2 = 1 ∧ pos r i = r - (i + 1) / 2) := by
  unfold pos
  split_ifs <;> omega

theorem lev_lt {r : ℕ} (hr : 0 < r) (x : ℕ) : lev r x < r := by
  unfold lev
  split_ifs <;> omega

theorem pos_lt {r i : ℕ} (hi : i < r) : pos r i < r := by
  unfold pos
  split_ifs <;> omega

theorem pos_lev {r x : ℕ} (hx : x < r) : pos r (lev r x) = x := by
  unfold pos lev
  split_ifs <;> omega

theorem lev_pos {r i : ℕ} (hi : i < r) : lev r (pos r i) = i := by
  unfold pos lev
  split_ifs <;> omega

/-- The levels adjacent to a level `j` have positions in some `{a, a + 1}` with `a + 1 < r`. -/
theorem exists_pos_of_levelAdj {r : ℕ} (hr : 2 ≤ r) (j : Fin r) :
    ∃ a, a + 1 < r ∧ ∀ i : Fin r, LevelAdj r i j → pos r i = a ∨ pos r i = a + 1 := by
  obtain ⟨j, hj⟩ := j
  refine ⟨if j = 0 then r - 2 else min (pos r (j - 1)) (pos r (min (j + 1) (r - 1))), ?_, ?_⟩
  · unfold pos
    split_ifs <;> omega
  · rintro ⟨i, hi⟩ h
    unfold LevelAdj at h
    simp only at h ⊢
    have := pos_spec r i
    have := pos_spec r (j - 1)
    have := pos_spec r (min (j + 1) (r - 1))
    split_ifs <;> omega

/-- The levels at positions `b` and `b + 1` have a common adjacent level. -/
theorem exists_levelAdj_of_pos {r b : ℕ} (hb : b + 1 < r) :
    ∃ j : Fin r, ∀ i : Fin r, (pos r i = b ∨ pos r i = b + 1) → LevelAdj r i j := by
  refine ⟨⟨if 2 * b + 2 < r then 2 * b + 1 else if 2 * b < r then r - 1 else 2 * (r - b) - 2,
    by split_ifs <;> omega⟩, ?_⟩
  rintro ⟨i, hi⟩ h
  unfold LevelAdj
  simp only at h ⊢
  have := pos_spec r i
  split_ifs <;> omega

/-- The folding of the levels onto the positions `≤ m`. -/
def shift {r : ℕ} (m : ℕ) (i : Fin r) : Fin r :=
  ⟨lev r (min (pos r i) m), lev_lt i.pos _⟩

theorem pos_shift {r : ℕ} (m : ℕ) (i : Fin r) : pos r (shift m i) = min (pos r i) m :=
  pos_lev (lt_of_le_of_lt (min_le_left _ _) (pos_lt i.2))

theorem shift_of_le {r : ℕ} {m : ℕ} (i : Fin r) (hm : r ≤ m + 1) : shift m i = i := by
  have h := pos_lt i.2
  refine Fin.ext ?_
  change lev r (min (pos r i) m) = i
  rw [min_eq_left (by omega), lev_pos i.2]

theorem shift_zero_val {r : ℕ} (i : Fin r) : (shift 0 i).val = 0 := by
  change lev r (min (pos r i) 0) = 0
  rw [Nat.min_zero]
  unfold lev
  split_ifs <;> omega

theorem shift_val_of_val_eq_zero {r : ℕ} (m : ℕ) {i : Fin r} (hi : i.val = 0) :
    (shift m i).val = 0 := by
  change lev r (min (pos r i) m) = 0
  have : pos r i = 0 := by unfold pos; rw [hi]; rfl
  rw [this, Nat.zero_min]
  unfold lev
  split_ifs <;> omega

/-! ### The graph -/

variable {V : Type*}

/-- The adjacency relation of `M_r(G)`. -/
def Adj (G : SimpleGraph V) (r : ℕ) : Option (V × Fin r) → Option (V × Fin r) → Prop
  | none, none => False
  | none, some p => p.2.val = 0
  | some p, none => p.2.val = 0
  | some p, some q => G.Adj p.1 q.1 ∧ LevelAdj r p.2 q.2

end Mycielski

variable {V : Type*}

/-- The **generalized Mycielski graph** `M_r(G)` (Gyárfás, Jensen and Stiebitz; Mycielski for
`r = 2`), on `{z} ∪ V × [r]` encoded as `Option (V × Fin r)`: `z = none` is adjacent to the vertices
`some (v, 0)` of the first level, `some (u, i)` and `some (v, i + 1)` are adjacent for every edge
`{u, v}` of `G`, and a copy of `G` sits on the last level `r - 1`. -/
def mycielskiGraph (r : ℕ) (G : SimpleGraph V) : SimpleGraph (Option (V × Fin r)) where
  Adj := Mycielski.Adj G r
  symm := ⟨by
    rintro (_ | ⟨u, i⟩) (_ | ⟨v, j⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨u, i⟩) h
    · exact h
    · exact h.1.ne rfl⟩

namespace Mycielski

variable {G : SimpleGraph V} {r : ℕ}

@[simp] theorem adj_none_none : ¬ (mycielskiGraph r G).Adj none none := id

@[simp] theorem adj_none_some {p : V × Fin r} :
    (mycielskiGraph r G).Adj none (some p) ↔ p.2.val = 0 := Iff.rfl

@[simp] theorem adj_some_none {p : V × Fin r} :
    (mycielskiGraph r G).Adj (some p) none ↔ p.2.val = 0 := Iff.rfl

@[simp] theorem adj_some_some {p q : V × Fin r} :
    (mycielskiGraph r G).Adj (some p) (some q) ↔ G.Adj p.1 q.1 ∧ LevelAdj r p.2 q.2 := Iff.rfl

/-! ### The deletion of `z` is strongly collapsible -/

variable [DecidableEq V]

/-- The folding map on vertices. -/
def fold (r m : ℕ) : Option (V × Fin r) → Option (V × Fin r) :=
  Option.map fun p => (p.1, shift m p.2)

/-- The deletion of `z` from `N(M_r(G))`. -/
abbrev offApex (G : SimpleGraph V) (r : ℕ) : PreAbstractSimplicialComplex (Option (V × Fin r)) :=
  deletion (neighborhoodPre (mycielskiGraph r G)) {none}

omit [DecidableEq V] in
theorem mem_offApex {s : Finset (Option (V × Fin r))} :
    s ∈ offApex G r ↔
      (s.Nonempty ∧ ∃ w, ∀ a ∈ s, (mycielskiGraph r G).Adj a w) ∧ none ∉ s := by
  rw [mem_deletion, mem_neighborhoodPre, Finset.singleton_subset_iff]

/-- Two consecutive foldings of a face lie in a common face. -/
theorem image_fold_union_mem (hr : 2 ≤ r) {s : Finset (Option (V × Fin r))}
    (hs : s ∈ offApex G r) {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ m + 1) :
    s.image (fold r m) ∪ s.image (fold r m') ∈ offApex G r := by
  rw [mem_offApex] at hs ⊢
  obtain ⟨⟨hne, w, hw⟩, hz⟩ := hs
  refine ⟨⟨(hne.image _).mono Finset.subset_union_left, ?_⟩, ?_⟩
  · -- a common neighbour of the folded face
    have key : ∃ w', ∀ n, (n = m ∨ n = m') → ∀ a ∈ s,
        (mycielskiGraph r G).Adj (fold r n a) w' := by
      rcases w with _ | ⟨v, j⟩
      · refine ⟨none, fun n _ a ha => ?_⟩
        rcases a with _ | ⟨u, i⟩
        · exact absurd ha hz
        · have h := hw _ ha
          rw [adj_some_none] at h
          exact (adj_some_none (G := G)).2 (shift_val_of_val_eq_zero n h)
      · obtain ⟨a₀, ha₀, hpos⟩ := exists_pos_of_levelAdj hr j
        obtain ⟨j', hj'⟩ := exists_levelAdj_of_pos (r := r) (b := min a₀ m) (by omega)
        refine ⟨some (v, j'), fun n hn a ha => ?_⟩
        rcases a with _ | ⟨u, i⟩
        · exact absurd ha hz
        · have h := hw _ ha
          rw [adj_some_some] at h
          refine (adj_some_some (G := G)).2 ⟨h.1, hj' _ ?_⟩
          simp only [pos_shift]
          have := hpos i h.2
          omega
    obtain ⟨w', hw'⟩ := key
    refine ⟨w', fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hw' m (Or.inl rfl) b hb
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hw' m' (Or.inr rfl) b hb
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp h
      exact hz (Option.map_eq_none_iff.mp hfb ▸ hb)
    · obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp h
      exact hz (Option.map_eq_none_iff.mp hfb ▸ hb)

/-- The folding as a simplicial map of the deletion of `z`. -/
def foldMap (hr : 2 ≤ r) (m : ℕ) : SimplicialMap (offApex G r) (offApex G r) where
  toFun := fold r m
  map_face' s hs := by
    simpa only [Finset.union_self] using image_fold_union_mem hr hs le_rfl (Nat.le_succ m)

theorem coe_foldMap (hr : 2 ≤ r) (m : ℕ) : ⇑(foldMap (G := G) hr m) = fold r m := rfl

theorem areContiguous_foldMap (hr : 2 ≤ r) (m : ℕ) :
    AreContiguous (foldMap (G := G) hr m) (foldMap hr (m + 1)) := fun _ hs =>
  image_fold_union_mem hr hs (Nat.le_succ m) le_rfl

omit [DecidableEq V] in
theorem singleton_mem_offApex (v : V) (hr : 0 < r) :
    ({some (v, ⟨0, hr⟩)} : Finset (Option (V × Fin r))) ∈ offApex G r := by
  rw [mem_offApex]
  refine ⟨⟨Finset.singleton_nonempty _, none, fun a ha => ?_⟩, by simp⟩
  rw [Finset.mem_singleton.mp ha]
  exact (adj_some_none (G := G)).2 rfl

/-- **The deletion of `z` from `N(M_r(G))` is strongly collapsible** (`r ≥ 2`, `V` nonempty). -/
theorem isStronglyCollapsible_offApex (hr : 2 ≤ r) (v : V) :
    (offApex G r).IsStronglyCollapsible := by
  have hr0 : 0 < r := by omega
  let c : Option (V × Fin r) := some (v, ⟨0, hr0⟩)
  have hc := singleton_mem_offApex (G := G) v hr0
  let κ := SimplicialMap.const (offApex G r) (offApex G r) c hc
  -- the last folding is contiguous to the constant map
  have h0 : AreContiguous (foldMap (G := G) hr 0) κ := by
    intro s hs
    have hne := (mem_offApex.mp hs).1.1
    rw [SimplicialMap.coe_const, Finset.image_const hne, mem_offApex]
    refine ⟨⟨(hne.image _).mono Finset.subset_union_left, none, fun a ha => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        rcases b with _ | ⟨u, i⟩
        · exact absurd hb (mem_offApex.mp hs).2
        · exact (adj_some_none (G := G)).2 (shift_zero_val i)
      · rw [Finset.mem_singleton.mp ha]
        exact (adj_some_none (G := G)).2 rfl
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp h
        exact (mem_offApex.mp hs).2 (Option.map_eq_none_iff.mp hfb ▸ hb)
      · exact Option.some_ne_none _ (Finset.mem_singleton.mp h).symm
  have hchain : ∀ m, SameContiguityClass (foldMap (G := G) hr m) κ := by
    intro m
    induction m with
    | zero => exact SameContiguityClass.of_areContiguous h0
    | succ m ih =>
      exact (SameContiguityClass.of_areContiguous (areContiguous_foldMap hr m).symm).trans ih
  have hid : AreContiguous (SimplicialMap.id (offApex G r)) (foldMap hr (r - 1)) := by
    refine AreContiguous.of_eqOn fun a _ => ?_
    rw [SimplicialMap.id_apply, coe_foldMap]
    rcases a with _ | ⟨u, i⟩
    · rfl
    · change some (u, i) = some (u, shift (r - 1) i)
      rw [shift_of_le i (by omega)]
  exact ⟨c, hc, (SameContiguityClass.of_areContiguous hid).trans (hchain (r - 1))⟩

/-! ### The link of `z` -/

/-- The copy of `V` on the second level. -/
def second (hr : 2 ≤ r) : V ↪ Option (V × Fin r) :=
  ⟨fun v => some (v, ⟨1, by omega⟩), fun a b h => by simpa using h⟩

/-- The faces of `N(M_r(G))` containing `z` and off `z`: the link of `z` is `N(G)` on the second
level. -/
theorem link_none_eq (hr : 2 ≤ r) :
    link (neighborhoodPre (mycielskiGraph r G)) {none} =
      (neighborhoodPre G).map (second hr) := by
  refine SetLike.ext fun s => ?_
  rw [mem_link, mem_map_iff, mem_neighborhoodPre, mem_neighborhoodPre,
    Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨hne, -⟩, hz, -, w, hw⟩
    have hwz := hw none (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rcases w with _ | ⟨v, j⟩
    · exact absurd hwz (adj_none_none (G := G))
    rw [adj_none_some] at hwz
    have hsub : ∀ a ∈ s, ∃ u, G.Adj u v ∧ second hr u = a := by
      intro a ha
      have h := hw a (Finset.mem_union_left _ ha)
      rcases a with _ | ⟨u, i⟩
      · exact absurd ha hz
      · rw [adj_some_some] at h
        refine ⟨u, h.1, ?_⟩
        have h2 := h.2
        unfold LevelAdj at h2
        simp only at h2 hwz
        have hi : (⟨1, by omega⟩ : Fin r) = i := Fin.ext (by simp only; omega)
        rw [← hi]
        rfl
    obtain ⟨σ, hσ, rfl⟩ := (Finset.subset_set_image_iff (s := {u | G.Adj u v})
      (f := second hr) (t := s)).mp fun a ha => by
        obtain ⟨u, hu, rfl⟩ := hsub a ha
        exact ⟨u, hu, rfl⟩
    exact ⟨σ, ⟨Finset.image_nonempty.mp hne, v, fun a ha => hσ ha⟩, rfl⟩
  · rintro ⟨σ, ⟨hne, v, hv⟩, rfl⟩
    have hadj : ∀ a ∈ σ.image (second hr),
        (mycielskiGraph r G).Adj a (some (v, ⟨0, by omega⟩)) := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact (adj_some_some (G := G)).2 ⟨hv u hu, Or.inr (Or.inl rfl)⟩
    refine ⟨⟨hne.image _, _, hadj⟩, ?_, (hne.image _).mono Finset.subset_union_left,
      some (v, ⟨0, by omega⟩), fun a ha => ?_⟩
    · intro h
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
      exact Option.some_ne_none _ hu
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact hadj a ha
      · rw [Finset.mem_singleton.mp ha]
        exact (adj_none_some (G := G)).2 rfl

/-! ### The homotopy type -/

omit [DecidableEq V] in
/-- **The neighborhood complex of a generalized Mycielski graph is a suspension.** Theorem of
Gyárfás, Jensen and Stiebitz (J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 5.9.6): for
`r ≥ 2` and a graph `G` with at least one vertex, the neighborhood complex of `M_r(G)` is homotopy
equivalent to the simplicial suspension of the neighborhood complex of `G`. -/
theorem nonempty_homotopyEquiv_suspension [Nonempty V] (G : SimpleGraph V) (hr : 2 ≤ r) :
    Nonempty (Nerve.Poly (neighborhoodPre (mycielskiGraph r G)) ≃ₕ
      Nerve.Poly (Nerve.suspension (neighborhoodPre G))) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  set K := neighborhoodPre (mycielskiGraph r G)
  have hz : ({none} : Finset (Option (V × Fin r))) ∈ K := by
    refine ⟨Finset.singleton_nonempty _, some (v, ⟨0, by omega⟩), fun a ha => ?_⟩
    rw [Finset.mem_singleton.mp ha]
    exact (adj_none_some (G := G)).2 rfl
  have : ContractibleSpace (Nerve.Poly (closedStar K {none})) :=
    Nerve.contractibleSpace_poly_top_of_isCone (isCone_closedStar hz (Finset.mem_singleton_self _))
  have : ContractibleSpace (Nerve.Poly (deletion K {none})) :=
    Nerve.contractibleSpace_poly_of_isStronglyCollapsible (isStronglyCollapsible_offApex hr v)
  obtain ⟨e⟩ := Nerve.nonempty_homotopyEquiv_suspension_inf
    (closedStar_sup_deletion (K := K) (σ := {none}))
  have h₁ : closedStar K {none} ⊓ deletion K {none} = (neighborhoodPre G).map (second hr) := by
    rw [closedStar_inf_deletion_singleton, link_none_eq hr]
  have h₂ : Nerve.suspension ((neighborhoodPre G).map (second hr)) =
      (Nerve.suspension (neighborhoodPre G)).map
        (Function.Embedding.sumMap (second hr) (Function.Embedding.refl Bool)) :=
    (Nerve.map_suspension _ _).symm
  have h₃ : Nerve.suspension (closedStar K {none} ⊓ deletion K {none}) =
      (Nerve.suspension (neighborhoodPre G)).map
        (Function.Embedding.sumMap (second hr) (Function.Embedding.refl Bool)) := by
    rw [h₁]; exact h₂
  exact ⟨e.trans ((Nerve.congrHomeomorph h₃).trans
    (Nerve.relabelHomeomorph _ _).symm).toHomotopyEquiv⟩

end Mycielski

end TopComb
