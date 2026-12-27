module

public import TopComb.Planar.DeltaWyeExamples
public import TopComb.Planar.GridMinors
public import TopComb.Planar.TriangulatedGrids

@[expose] public section

/-!
# Grid graphs are Delta-Wye reducible

* `TopComb.isDeltaWyeReducible_gridGraph`: **every grid graph is Delta-Wye reducible** in the class
  of the minors of finite planar graphs. G. M. Ziegler, *Lectures on Polytopes*, Lemma 4.6.
* `TopComb.IsDeltaWyeReducible.of_moveEdge`: **an edge is moved over a vertex.** Let `v` be a vertex
  with at most four neighbours, two of which, `a` and `b`, are adjacent. By a Δ-to-Y transformation
  of the triangle `a b v` and the elimination of `v`, which has then degree at most three, the edge
  `a b` is replaced by an edge between the other two neighbours; if there is at most one other
  neighbour, then the edge `a b` is deleted.
* `TopComb.IsDeltaWyeReducible.of_isMinorOf_class`: the statement on minors for graphs in different
  universes and two classes of graphs.
* `TopComb.IsPlanarGraph.isDeltaWyeReducible`: every finite planar graph is Delta-Wye reducible (the
  theorem of G. V. Epifanov, without a distinguished edge that is kept).

**The reduction of the grid.** The vertices are removed in lexicographic order. The first of the
remaining vertices, `(r, s)`, has at most the two neighbours `(r, s + 1)` and `(r + 1, s)`, and its
elimination gives the edge between them, a diagonal of the grid. This edge is moved over the
vertices `(r + 1, s + 1)`, `(r + 2, s + 2)`, … until it is deleted at the boundary. The graphs that
occur are `TopComb.gridRemainder m n r s p q`, with the vertices from `(r, s)` on and at most one
diagonal; the removed vertices are kept as isolated vertices. These graphs are subgraphs of the grid
graph with diagonals, and the graphs between the two transformations are minors of a grid graph with
one more row.

The proof follows K. Truemper, *On the delta-wye reduction for planar graphs*, J. Graph Theory 13
(1989).
-/

open Set

namespace TopComb

universe u v

/-! ### Reduction steps -/

/-- **Minors of Delta-Wye reducible graphs are reducible**, for graphs in different universes: let
`𝒞` and `𝒟` be classes of graphs such that every minor of a graph in `𝒞` belongs to `𝒟`. If `G` can
be reduced in `𝒞`, then its minors can be reduced in `𝒟`. -/
theorem IsDeltaWyeReducible.of_isMinorOf_class {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop}
    {𝒟 : ∀ ⦃V : Type v⦄, SimpleGraph V → Prop}
    (h𝒞 : ∀ ⦃V : Type u⦄ ⦃W : Type v⦄ (G : SimpleGraph V) (H : SimpleGraph W),
      IsMinorOf H G → 𝒞 G → 𝒟 H) {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsDeltaWyeReducible 𝒞 G) (hH : IsMinorOf H G) : IsDeltaWyeReducible 𝒟 H := by
  induction h generalizing W with
  | of_subsingleton hG =>
    have := hH.subsingleton
    exact .of_subsingleton (h𝒞 _ _ hH hG)
  | eliminateVertex hG v hv _ ih =>
    rcases hH.eliminateVertex v with h | ⟨w, hw, h⟩
    · exact ih h
    · exact .eliminateVertex (h𝒞 _ _ hH hG) w (hw.trans hv) (ih h)
  | deltaToWye hG T hT _ ih =>
    rcases hH.deltaToWye hT with h | ⟨T', hT', h⟩
    · exact ih h
    · exact .deltaToWye (h𝒞 _ _ hH hG) T' hT' (ih h)

variable {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {V : Type u} {G G' : SimpleGraph V}

/-- Finite graphs without edges are reducible in every class closed under minors to which they
belong. -/
theorem IsDeltaWyeReducible.bot (h𝒞 : IsMinorClosed 𝒞) [Finite V] (hV : 𝒞 (⊥ : SimpleGraph V)) :
    IsDeltaWyeReducible 𝒞 (⊥ : SimpleGraph V) := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases isEmpty_or_nonempty V with h | ⟨⟨v⟩⟩
    · exact .of_subsingleton hV
    · have hcard : Nat.card {x // x ≠ v} < n := hn ▸ Finite.card_subtype_lt (x := v) (by simp)
      have he : TopComb.eliminateVertex (⊥ : SimpleGraph V) v = ⊥ := by
        ext x y
        simp [eliminateVertex_adj]
      refine .eliminateVertex hV v (by simp) (he ▸ ih _ hcard (h𝒞 _ _ ?_ hV) rfl)
      exact isMinorOf_of_hom ⟨Subtype.val, fun {_ _} h => h.elim⟩ Subtype.val_injective

/-- **Elimination of a vertex that is kept as an isolated vertex.** It suffices that `G'` has the
edges of `G` outside of `v` and the edges between the neighbours of `v`. -/
theorem IsDeltaWyeReducible.of_removeVertex (h𝒞 : IsMinorClosed 𝒞) (hG : 𝒞 G) (v : V)
    (hv : (G.neighborSet v).encard ≤ 3) (h : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → G'.Adj x y)
    (h' : ∀ x y, x ≠ y → G.Adj v x → G.Adj v y → G'.Adj x y) (hG' : IsDeltaWyeReducible 𝒞 G') :
    IsDeltaWyeReducible 𝒞 G :=
  hG'.of_isMinorOf_eliminateVertex h𝒞 hG v hv (isMinorOf_of_hom ⟨Subtype.val, fun {x y} hxy =>
    hxy.2.elim (h x y x.2 y.2) fun hv => h' x y hxy.1 hv.1 hv.2⟩ Subtype.val_injective)

/-- **An edge is moved over a vertex.** Let `v` be a vertex of `G` with at most four neighbours, two
of which, `a` and `b`, are adjacent. Suppose that `G'` has all edges of `G` except for `a b`, and an
edge between any two further neighbours of `v`. If `G'` is reducible, then so is `G`: a Δ-to-Y
transformation of the triangle `a b v` is followed by the elimination of `v`. The two moves in the
proof of Lemma 4.6 of G. M. Ziegler, *Lectures on Polytopes*, are the cases in which `v` has degree
three and four. -/
theorem IsDeltaWyeReducible.of_moveEdge [DecidableEq V] (h𝒞 : IsMinorClosed 𝒞) (hG : 𝒞 G)
    {a b v : V} (hab : G.Adj a b) (ha : G.Adj v a) (hb : G.Adj v b)
    (hv : (G.neighborSet v).encard ≤ 4) (hI : 𝒞 (TopComb.deltaToWye G {a, b, v}))
    (h : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → G'.Adj x y)
    (h' : ∀ x y, x ≠ y → G.Adj v x → G.Adj v y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → G'.Adj x y)
    (hG' : IsDeltaWyeReducible 𝒞 G') : IsDeltaWyeReducible 𝒞 G := by
  refine .deltaToWye hG {a, b, v}
    (SimpleGraph.is3Clique_iff.2 ⟨a, b, v, hab, ha.symm, hb.symm, rfl⟩) ?_
  refine hG'.of_isMinorOf_eliminateVertex h𝒞 hI (some v) ?_ ?_
  · have hsub : (TopComb.deltaToWye G {a, b, v}).neighborSet (some v) ⊆
        insert none (some '' (G.neighborSet v \ {a, b})) := by
      rintro (_ | x) hx
      · exact Or.inl rfl
      · refine Or.inr ⟨x, ⟨hx.1, fun hx' => hx.2 ⟨by simp, ?_⟩⟩, rfl⟩
        rcases hx' with rfl | rfl <;> simp
    refine (encard_le_encard hsub).trans ((encard_insert_le _ _).trans ?_)
    rw [(Option.some_injective V).encard_image]
    have h₁ := encard_sdiff_add_encard_of_subset
      (show ({a, b} : Set V) ⊆ G.neighborSet v by rintro _ (rfl | rfl) <;> assumption)
    rw [encard_pair hab.ne] at h₁
    rw [← h₁] at hv
    have h₂ : (G.neighborSet v \ {a, b}).encard ≤ 2 :=
      (ENat.add_le_add_iff_right (k := 2) (by decide)).1 (hv.trans (by decide))
    exact (add_le_add_left h₂ 1).trans (by decide)
  · have hinj : Function.Injective
        (fun x : {o : Option V // o ≠ some v} => x.1.getD v) := by
      rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩ h
      · rfl
      · exact (hy (congrArg some (h.symm : y = v))).elim
      · exact (hx (congrArg some (h : x = v))).elim
      · exact Subtype.ext (congrArg some (h : x = y))
    -- the added vertex takes the place of `v`
    have hnone (y : V) (hyv : y ≠ v) (hy : y ∈ ({a, b, v} : Finset V) ∨ G.Adj v y) :
        G'.Adj v y := by
      have hvy : G.Adj v y := by
        rcases hy with hy | hy
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          exacts [ha, hb, (hyv rfl).elim]
        · exact hy
      refine h v y hvy fun he => ?_
      rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨h₁, -⟩
      exacts [ha.ne h₁, hb.ne h₁]
    refine isMinorOf_of_hom ⟨fun x => x.1.getD v, ?_⟩ hinj
    rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩ hxy
    · exact (hxy.1 rfl).elim
    · exact hnone y (fun e => hy (congrArg some e)) (hxy.2.imp id fun h => h.2.1)
    · exact (hnone x (fun e => hx (congrArg some e)) (hxy.2.imp id fun h => h.1.1)).symm
    · rcases hxy.2 with h₁ | ⟨h₁, h₂⟩
      · refine h x y h₁.1 fun he => h₁.2 ?_
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hT {z : V} (hz : (TopComb.deltaToWye G {a, b, v}).Adj (some v) (some z)) :
            z ≠ a ∧ z ≠ b := by
          constructor <;> rintro rfl <;> exact hz.2 (by simp)
        exact h' x y (fun e => hxy.1 (congrArg some e)) h₁.1 h₂.1 (hT h₁).1 (hT h₁).2 (hT h₂).1
          (hT h₂).2

/-! ### The remainders of a grid -/

/-- **The remainder of the grid graph** `G(m,n)`: the edges between the vertices from `(r, s)` on in
lexicographic order, and the diagonal between `(p, q + 1)` and `(p + 1, q)` if these are vertices of
the grid. -/
def gridRemainder (m n r s p q : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj x y := ((gridGraph m n).Adj x y ∧ (r < x.1.1 ∨ (x.1.1 = r ∧ s ≤ x.2.1)) ∧
      (r < y.1.1 ∨ (y.1.1 = r ∧ s ≤ y.2.1))) ∨
    (x.1.1 = p ∧ x.2.1 = q + 1 ∧ y.1.1 = p + 1 ∧ y.2.1 = q) ∨
    (y.1.1 = p ∧ y.2.1 = q + 1 ∧ x.1.1 = p + 1 ∧ x.2.1 = q)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) Or.symm⟩
  loopless := ⟨fun x h => h.elim (fun h => (gridGraph m n).loopless.irrefl x h.1) (by lia)⟩

section Remainder

variable {m n r s p q : ℕ} {x y : Fin m × Fin n}

theorem gridRemainder_adj : (gridRemainder m n r s p q).Adj x y ↔
    ((((x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧ x.2.1 = y.2.1) ∨
      ((x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) ∧ x.1.1 = y.1.1)) ∧
      (r < x.1.1 ∨ (x.1.1 = r ∧ s ≤ x.2.1)) ∧ (r < y.1.1 ∨ (y.1.1 = r ∧ s ≤ y.2.1))) ∨
    (x.1.1 = p ∧ x.2.1 = q + 1 ∧ y.1.1 = p + 1 ∧ y.2.1 = q) ∨
    (y.1.1 = p ∧ y.2.1 = q + 1 ∧ x.1.1 = p + 1 ∧ x.2.1 = q) := by
  rw [← Fin.ext_iff, ← Fin.ext_iff, ← gridGraph_adj]
  rfl

/-- The remainders of the grid are subgraphs of the grid graph with diagonals. -/
theorem isPlanarMinor_gridRemainder (m n r s p q : ℕ) :
    IsPlanarMinor (gridRemainder m n r s p q) := by
  refine (isPlanarGraph_triangulatedGridGraph m n).isPlanarMinor (isMinorOf_of_le fun x y h => ?_)
  rcases h with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl ⟨by lia, by lia⟩)
  · exact Or.inr (Or.inr ⟨by lia, by lia⟩)

/-- The Δ-to-Y transformation of the triangle at the diagonal of a remainder gives a minor of a grid
graph with one more row: the row of the vertex `v` of the triangle is divided into two rows, and `v`
into the added vertex and the vertex `v`. -/
theorem isPlanarMinor_deltaToWye_gridRemainder {a b v : Fin m × Fin n} (ha₁ : a.1.1 = p)
    (ha₂ : a.2.1 = q + 1) (hb₁ : b.1.1 = p + 1) (hb₂ : b.2.1 = q) (hv₁ : v.1.1 = p + 1)
    (hv₂ : v.2.1 = q + 1) :
    IsPlanarMinor (deltaToWye (gridRemainder m n r s p q) {a, b, v}) := by
  have hT (x : Fin m × Fin n) : x ∈ ({a, b, v} : Finset (Fin m × Fin n)) ↔
      (x.1.1 = p ∧ x.2.1 = q + 1) ∨ (x.1.1 = p + 1 ∧ x.2.1 = q) ∨
        (x.1.1 = p + 1 ∧ x.2.1 = q + 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    lia
  refine (isPlanarGraph_gridGraph (m + 1) n).isPlanarMinor (isMinorOf_of_pairs
    (fun o => o.elim (v.1.castSucc, v.2) fun x =>
      (⟨if x.1.1 < p + 1 ∨ (x.1.1 = p + 1 ∧ x.2.1 ≠ q + 1) then x.1.1 else x.1.1 + 1,
        by split_ifs <;> lia⟩, x.2))
    (fun o => o.elim (v.1.castSucc, v.2) fun x =>
      (⟨if x.1.1 < p + 1 then x.1.1 else x.1.1 + 1, by split_ifs <;> lia⟩, x.2)) ?_ ?_ ?_)
  · rintro (_ | x)
    · exact Or.inl rfl
    · simp only [Option.elim_some, gridGraph_adj, Prod.ext_iff, Fin.ext_iff, and_true]
      split_ifs <;> lia
  · rintro (_ | x) (_ | y) hxy
    · exact (hxy rfl).elim
    · simp only [Option.elim_some, Option.elim_none, ne_eq, Prod.ext_iff, Fin.ext_iff,
        Fin.val_castSucc]
      split_ifs <;> lia
    · simp only [Option.elim_some, Option.elim_none, ne_eq, Prod.ext_iff, Fin.ext_iff,
        Fin.val_castSucc]
      split_ifs <;> lia
    · rw [ne_eq, Option.some.injEq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at hxy
      simp only [Option.elim_some, ne_eq, Prod.ext_iff, Fin.ext_iff]
      split_ifs <;> lia
  · rintro (_ | x) (_ | y) hxy
    · exact hxy.elim
    · rw [deltaToWye_adj_none_some, hT] at hxy
      simp only [Option.elim_some, Option.elim_none, gridGraph_adj, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> lia
    · rw [deltaToWye_adj_some_none, hT] at hxy
      simp only [Option.elim_some, Option.elim_none, gridGraph_adj, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> lia
    · rw [deltaToWye_adj_some_some, hT, hT, gridRemainder_adj] at hxy
      simp only [Option.elim_some, gridGraph_adj, Fin.ext_iff]
      split_ifs <;> lia

/-- The neighbours of a vertex of a remainder that is not an end of the diagonal. -/
theorem neighborSet_gridRemainder_encard_le {k : ℕ} {N : Fin k → ℕ × ℕ}
    (h : ∀ y, (gridRemainder m n r s p q).Adj x y → ∃ i, N i = (y.1.1, y.2.1)) :
    ((gridRemainder m n r s p q).neighborSet x).encard ≤ k := by
  have hinj : Function.Injective fun y : Fin m × Fin n => (y.1.1, y.2.1) := fun y z hyz => by
    rw [Prod.mk.injEq] at hyz
    exact Prod.ext (Fin.ext hyz.1) (Fin.ext hyz.2)
  rw [← hinj.encard_image]
  refine (encard_le_encard (t := range N) ?_).trans ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  · rw [← image_univ]
    exact (encard_image_le _ _).trans (by simp)

/-- **The diagonal is moved to the boundary**: if the remainder without diagonal is reducible, then
so is the remainder with a diagonal. -/
theorem isDeltaWyeReducible_gridRemainder_of_diagonal (hp : r < p ∨ (p = r ∧ s ≤ q + 1))
    (h : IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r s m 0)) :
    IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r s p q) := by
  induction hk : m - p generalizing p q with
  | zero =>
    refine h.of_isMinorOf isMinorClosed_isPlanarMinor (isMinorOf_of_le fun x y hxy => ?_)
    rw [gridRemainder_adj] at hxy ⊢
    lia
  | succ k ih =>
    by_cases hpq : p + 1 < m ∧ q + 1 < n
    · refine .of_moveEdge (a := (⟨p, by lia⟩, ⟨q + 1, hpq.2⟩)) (b := (⟨p + 1, hpq.1⟩, ⟨q, by lia⟩))
        (v := (⟨p + 1, hpq.1⟩, ⟨q + 1, hpq.2⟩)) isMinorClosed_isPlanarMinor
        (isPlanarMinor_gridRemainder _ _ _ _ _ _) ?_ ?_ ?_ ?_
        (isPlanarMinor_deltaToWye_gridRemainder rfl rfl rfl rfl rfl rfl) ?_ ?_
        (ih (p := p + 1) (q := q + 1) (by lia) (by lia))
      · rw [gridRemainder_adj]
        lia
      · rw [gridRemainder_adj]
        lia
      · rw [gridRemainder_adj]
        lia
      · refine neighborSet_gridRemainder_encard_le (k := 4)
          (N := ![(p, q + 1), (p + 1, q), (p + 2, q + 1), (p + 1, q + 2)]) fun y hy => ?_
        rw [gridRemainder_adj] at hy
        simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Prod.mk.injEq]
        lia
      · intro x y hxy hne
        rw [ne_eq, Sym2.eq_iff] at hne
        simp only [Prod.ext_iff, Fin.ext_iff] at hne
        rw [gridRemainder_adj] at hxy ⊢
        rcases hxy with hxy | hxy
        · exact Or.inl hxy
        · exact (hne (by lia)).elim
      · intro x y hxy hx hy h₁ h₂ h₃ h₄
        simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at hxy h₁ h₂ h₃ h₄
        rw [gridRemainder_adj] at hx hy ⊢
        lia
    · -- there is no diagonal
      refine h.of_isMinorOf isMinorClosed_isPlanarMinor (isMinorOf_of_le fun x y hxy => ?_)
      rw [gridRemainder_adj] at hxy ⊢
      lia

/-- **The first vertex of the remainder is removed.** -/
theorem isDeltaWyeReducible_gridRemainder_of_succ
    (h : IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r (s + 1) m 0)) :
    IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r s m 0) := by
  by_cases hrs : r < m ∧ s < n
  · refine .of_removeVertex isMinorClosed_isPlanarMinor (isPlanarMinor_gridRemainder _ _ _ _ _ _)
      (⟨r, hrs.1⟩, ⟨s, hrs.2⟩) ?_ ?_ ?_
      (isDeltaWyeReducible_gridRemainder_of_diagonal (p := r) (q := s) (Or.inr ⟨rfl, le_rfl⟩) h)
    · refine (neighborSet_gridRemainder_encard_le (k := 2) (N := ![(r, s + 1), (r + 1, s)])
        fun y hy => ?_).trans (by decide)
      rw [gridRemainder_adj] at hy
      simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Prod.mk.injEq]
      lia
    · intro x y hx hy hxy
      simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at hx hy
      rw [gridRemainder_adj] at hxy ⊢
      lia
    · intro x y hxy hx hy
      simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at hxy
      rw [gridRemainder_adj] at hx hy ⊢
      lia
  · refine h.of_isMinorOf isMinorClosed_isPlanarMinor (isMinorOf_of_le fun x y hxy => ?_)
    rw [gridRemainder_adj] at hxy ⊢
    rcases hxy with ⟨h₁, h₂, h₃⟩ | hxy
    · exact Or.inl ⟨h₁, by lia, by lia⟩
    · exact Or.inr hxy

/-- All remainders of a grid without diagonal are reducible. -/
theorem isDeltaWyeReducible_gridRemainder (m n r s : ℕ) :
    IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r s m 0) := by
  -- the statement for the row `r + 1` implies the statement for the row `r`
  have hrow (r : ℕ) (h : IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n (r + 1) 0 m 0))
      (s : ℕ) : IsDeltaWyeReducible IsPlanarMinor (gridRemainder m n r s m 0) := by
    induction hk : n - s generalizing s with
    | zero =>
      refine h.of_isMinorOf isMinorClosed_isPlanarMinor (isMinorOf_of_le fun x y hxy => ?_)
      rw [gridRemainder_adj] at hxy ⊢
      lia
    | succ k ih => exact isDeltaWyeReducible_gridRemainder_of_succ (ih (s + 1) (by lia))
  induction hk : m - r generalizing r s with
  | zero =>
    refine (IsDeltaWyeReducible.bot isMinorClosed_isPlanarMinor (V := Fin m × Fin n)
      ?_).of_isMinorOf isMinorClosed_isPlanarMinor (isMinorOf_of_le fun x y hxy => ?_)
    · exact isMinorClosed_isPlanarMinor _ _ (isMinorOf_of_le bot_le)
        (isPlanarMinor_gridRemainder m n 0 0 m 0)
    · rw [gridRemainder_adj] at hxy
      lia
  | succ k ih => exact hrow r (ih (r + 1) 0 (by lia)) s

end Remainder

/-- **Grid graphs are Delta-Wye reducible.** For all `m` and `n`, the grid graph `G(m,n)` can be
transformed into a graph with one vertex by series reductions, removals of vertices of degree at
most one, Δ-to-Y and Y-to-Δ transformations with omission of parallel edges, where all graphs of the
sequence are minors of finite planar graphs. G. M. Ziegler, *Lectures on Polytopes*, Lemma 4.6. -/
theorem isDeltaWyeReducible_gridGraph (m n : ℕ) :
    IsDeltaWyeReducible IsPlanarMinor (gridGraph m n) := by
  refine (isDeltaWyeReducible_gridRemainder m n 0 0).of_isMinorOf isMinorClosed_isPlanarMinor
    (isMinorOf_of_le fun x y hxy => Or.inl ⟨hxy, ?_, ?_⟩) <;> lia

/-- A minor of a minor of a finite planar graph is a minor of a finite planar graph, for graphs in
different universes. -/
theorem IsPlanarMinor.of_isMinorOf {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanarMinor G) (h : IsMinorOf H G) : IsPlanarMinor H :=
  let ⟨n, G', hG', h'⟩ := hG
  ⟨n, G', hG', h.trans h'⟩

/-- **Minors of finite planar graphs are Delta-Wye reducible.** -/
theorem IsPlanarMinor.isDeltaWyeReducible {V : Type u} {G : SimpleGraph V} (hG : IsPlanarMinor G) :
    IsDeltaWyeReducible IsPlanarMinor G := by
  obtain ⟨n, G', hG', h⟩ := hG
  obtain ⟨k, hk⟩ := hG'.exists_forall_isMinorOf_gridGraph
  exact (isDeltaWyeReducible_gridGraph k k).of_isMinorOf_class
    (fun _ _ _ _ h hG => hG.of_isMinorOf h) (h.trans (hk k k le_rfl le_rfl))

/-- **Finite planar graphs are Delta-Wye reducible.** Every finite planar simple graph can be
transformed into a graph with at most one vertex by series reductions, removals of vertices of
degree at most one, Δ-to-Y and Y-to-Δ transformations with omission of parallel edges. This is the
theorem of G. V. Epifanov, without a distinguished edge that is kept. -/
theorem IsPlanarGraph.isDeltaWyeReducible {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanarGraph G) : IsDeltaWyeReducible IsPlanarMinor G :=
  (hG.isPlanarMinor (isMinorOf_refl G)).isDeltaWyeReducible

end TopComb
