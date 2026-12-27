module

public import TopComb.Planar.DeltaWyeReducible

@[expose] public section

/-!
# Delta-Wye transformations of 3-connected graphs

Simple Delta-Wye transformations preserve 3-connectedness, except for the complete graph `K₄`.

* `TopComb.isVertexConnected_eliminateVertex`: let `G` be a `k`-connected graph with at least
  `k + 2` vertices. If a vertex is removed and its neighbours are joined pairwise, then the result
  is `k`-connected. For a vertex of degree three this is the Y-to-Δ transformation followed by the
  parallel reductions.
* `TopComb.isVertexConnected_simpleDeltaToWye`: the simple Δ-to-Y transformation of every
  triangle of a 3-connected graph with at least five vertices gives a 3-connected graph. The
  triangle may have any number of vertices of degree three.
* `TopComb.eq_top_of_isVertexConnected_three`: the only 3-connected graph with four vertices is
  `K₄`. The transformations lead from `K₄` to graphs with three and two vertices, so that `K₄` is
  the only exception.

The graphs may be infinite and need not be planar. Connectedness is used in the form of
separations: in a `k`-connected graph, a nonempty set of vertices whose neighbours outside of the
set belong to a set `S` with less than `k` elements contains all vertices that are not in `S`
(`TopComb.mem_or_mem_of_isVertexConnected`), and conversely
(`TopComb.isVertexConnected_of_forall`).

The statements are Lemma 4.2 of G. M. Ziegler, *Lectures on Polytopes*, and its dual form, which
is proved here directly, without the dual of a planar graph.
-/

open Set

namespace TopComb

variable {V : Type*} {G : SimpleGraph V} {k : ℕ∞}

/-! ### Separations -/

/-- A set of vertices that is closed under adjacency contains all vertices that can be reached from
it. -/
theorem mem_of_reachable {u v : V} (h : G.Reachable u v) {X : Set V}
    (hX : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X) (hu : u ∈ X) : v ∈ X := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hX _ hu _ h)

/-- **Separations of `k`-connected graphs.** If the neighbours of the vertices of a nonempty set `X`
belong to `X` or to a set `S` with less than `k` elements, then `X ∪ S` contains all vertices. -/
theorem mem_or_mem_of_isVertexConnected (h : G.IsVertexConnected k) {S X : Set V}
    (hS : S.encard < k) (hX : X.Nonempty) (hd : Disjoint X S)
    (hc : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ S) (y : V) : y ∈ X ∨ y ∈ S := by
  by_contra! hy
  obtain ⟨x, hx⟩ := hX
  have hr := (SimpleGraph.isVertexConnected_iff.1 h).2 hS
    ⟨x, disjoint_left.1 hd hx⟩ ⟨y, hy.2⟩
  exact hy.1 (mem_of_reachable hr (X := {z | z.1 ∈ X})
    (fun z hz z' hzz => (hc z hz z' hzz).resolve_right z'.2) hx)

/-- **A criterion for `k`-connectedness**: there are at least `k + 1` vertices, and the vertices
outside of a set `S` with less than `k` elements cannot be divided into two nonempty sets without
edges between them. -/
theorem isVertexConnected_of_forall (hV : k + 1 ≤ ENat.card V)
    (h : ∀ S X Y : Set V, S.encard < k → X.Nonempty → Y.Nonempty → Disjoint X Y → Disjoint X S →
      Disjoint Y S → (∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S) → (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → False) :
    G.IsVertexConnected k := by
  refine SimpleGraph.isVertexConnected_iff.2 ⟨hV, fun S hS u v => ?_⟩
  by_contra huv
  let X : Set V := {x | ∃ hx : x ∈ Sᶜ, (G.induce Sᶜ).Reachable u ⟨x, hx⟩}
  refine h S X {x | x ∉ X ∧ x ∉ S} hS ⟨u, u.2, .refl _⟩
    ⟨v, fun ⟨_, h⟩ => huv h, v.2⟩ (disjoint_left.2 fun x hx hx' => hx'.1 hx)
    (disjoint_left.2 fun x hx => hx.1) (disjoint_left.2 fun x hx => hx.2) (fun x => ?_) ?_
  · by_cases h₁ : x ∈ X
    · exact Or.inl h₁
    · by_cases h₂ : x ∈ S
      · exact Or.inr (Or.inr h₂)
      · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  · rintro x ⟨hx, hr⟩ y ⟨hy, hyS⟩ hxy
    exact hy ⟨hyS, hr.trans (SimpleGraph.Adj.reachable (G := G.induce Sᶜ) hxy)⟩

/-- Separations of 3-connected graphs: if the neighbours of the vertices of a nonempty set `X`
belong to `X` or to a set `S` with at most two elements, then `X ∪ S` contains all vertices. -/
theorem mem_or_mem_of_isVertexConnected_three (h : G.IsVertexConnected 3) {S X : Set V}
    (hS : S.encard ≤ 2) (hX : X.Nonempty) (hd : Disjoint X S)
    (hc : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ S) (y : V) : y ∈ X ∨ y ∈ S :=
  mem_or_mem_of_isVertexConnected h (hS.trans_lt (by decide)) hX hd hc y

/-- **The only 3-connected graph with four vertices is `K₄`.** -/
theorem eq_top_of_isVertexConnected_three (hG : G.IsVertexConnected 3) (hV : ENat.card V = 4) :
    G = ⊤ := by
  ext x y
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.Adj.ne, fun hxy => ?_⟩
  have hfin : (univ : Set V).Finite := by
    rw [← encard_ne_top_iff, encard_univ, hV]
    decide
  have hsub : G.neighborSet x ⊆ {x}ᶜ := fun z hz => (SimpleGraph.Adj.ne hz).symm
  have h₁ : ({x}ᶜ : Set V).encard + 1 = 4 := by
    rw [← encard_singleton x, add_comm, encard_add_encard_compl, hV]
  have h₂ : ({x}ᶜ : Set V).encard ≤ 3 :=
    (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h₁.le.trans (by decide))
  have h := (hfin.subset (subset_univ _)).eq_of_subset_of_encard_le hsub
    (h₂.trans (le_encard_neighborSet_of_isVertexConnected (k := 3) hG x))
  exact (h.symm ▸ (show y ∈ ({x}ᶜ : Set V) from hxy.symm) : y ∈ G.neighborSet x)

/-- A 3-connected graph that is not isomorphic to `K₄` has at least five vertices. -/
theorem five_le_card_of_isVertexConnected_three (hG : G.IsVertexConnected 3)
    (h : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))) : 5 ≤ ENat.card V := by
  refine Order.add_one_le_of_lt (x := (4 : ℕ∞)) (lt_of_le_of_ne hG.add_one_le_card fun h' => h ?_)
  have hV : Nat.card V = 4 := by
    rw [Nat.card, ENat.card] at *
    exact Cardinal.toNat_eq_ofNat.2 (Cardinal.toENat_eq_ofNat.1 h'.symm)
  obtain rfl := eq_top_of_isVertexConnected_three hG h'.symm
  have : Finite V := Nat.finite_of_card_ne_zero (by lia)
  exact ⟨SimpleGraph.Iso.completeGraph (Finite.equivFinOfCardEq hV)⟩

/-! ### Elimination of a vertex -/

/-- **Elimination of a vertex preserves `k`-connectedness.** Let `G` be a `k`-connected graph with
at least `k + 2` vertices. If a vertex `v` is removed and the neighbours of `v` are joined pairwise,
then the result is `k`-connected. For a vertex of degree three and `k = 2`, `k = 3` this is
Lemma 4.2 of G. M. Ziegler, *Lectures on Polytopes*, for simple graphs. -/
theorem isVertexConnected_eliminateVertex (hG : G.IsVertexConnected k) (hV : k + 2 ≤ ENat.card V)
    (v : V) : (eliminateVertex G v).IsVertexConnected k := by
  -- one of the two parts of a separation has no neighbour of `v`
  have key (S X Y : Set {x // x ≠ v}) (hS : S.encard < k) (hX : X.Nonempty) (hXS : Disjoint X S)
      (hc : ∀ z, z ∈ X ∨ z ∈ Y ∨ z ∈ S) (he : ∀ x ∈ X, ∀ y ∈ Y, ¬ (eliminateVertex G v).Adj x y)
      (h : ∀ x ∈ X, ¬ G.Adj v x) : False := by
    have := mem_or_mem_of_isVertexConnected hG (S := Subtype.val '' S)
      (X := Subtype.val '' X) (by rwa [Subtype.val_injective.encard_image]) (hX.image _)
      ((disjoint_image_iff Subtype.val_injective).2 hXS) (by
        rintro _ ⟨x, hx, rfl⟩ y hxy
        have hyv : y ≠ v := by
          rintro rfl
          exact h x hx hxy.symm
        rcases hc ⟨y, hyv⟩ with hy | hy | hy
        · exact Or.inl ⟨_, hy, rfl⟩
        · exact (he x hx _ hy ⟨hxy.ne, Or.inl hxy⟩).elim
        · exact Or.inr ⟨_, hy, rfl⟩) v
    rcases this with ⟨x, -, hx⟩ | ⟨x, -, hx⟩ <;> exact x.2 hx
  refine isVertexConnected_of_forall ?_ fun S X Y hS hX hY hXY hXS hYS hc he => ?_
  · have h : ENat.card {x // x ≠ v} + 1 = ENat.card V := by
      rw [← encard_add_encard_compl {v}, encard_singleton, add_comm]
      rfl
    rw [← h, ← one_add_one_eq_two, ← add_assoc] at hV
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hV
  · by_cases h : ∀ x ∈ X, ¬ G.Adj v x
    · exact key S X Y hS hX hXS hc he h
    · push Not at h
      obtain ⟨x, hx, hvx⟩ := h
      refine key S Y X hS hY hYS (fun z => or_left_comm.1 (hc z)) (fun y hy x hx h =>
        he x hx y hy h.symm) fun y hy hvy => he x hx y hy ⟨fun h => ?_, Or.inr ⟨hvx, hvy⟩⟩
      exact disjoint_left.1 hXY hx (Subtype.ext h ▸ hy)

/-! ### The simple Δ-to-Y transformation -/

section Triangle

variable {T : Finset V}

theorem cubicVertices_subset : cubicVertices G T ⊆ T :=
  fun _ h => h.1

/-- A vertex of degree three of a triangle has only one neighbour outside of the triangle. -/
theorem eq_of_adj_cubicVertices (hT : G.IsNClique 3 T) {t x y : V} (ht : t ∈ cubicVertices G T)
    (hx : x ∉ T) (hy : y ∉ T) (htx : G.Adj t x) (hty : G.Adj t y) : x = y := by
  classical
  by_contra hxy
  have hsub : ((insert x (insert y (T.erase t)) : Finset V) : Set V) ⊆ G.neighborSet t := by
    intro z hz
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨hz, hzT⟩
    exacts [htx, hty, hT.isClique ht.1 hzT hz.symm]
  have h := encard_le_encard hsub
  rw [ht.2, encard_coe_eq_coe_finsetCard, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_erase_of_mem ht.1, hT.card_eq] at h
  · exact absurd h (by decide)
  · exact fun h => hy (Finset.mem_of_mem_erase h)
  · rw [Finset.mem_insert, not_or]
    exact ⟨hxy, fun h => hx (Finset.mem_of_mem_erase h)⟩

/-- The vertices of the triangle `T` that are attached to the set `X` in the simple Δ-to-Y
transformation: the elements of `T ∩ X` and the vertices of degree three with a neighbour in `X`
outside of the triangle. -/
def attachedVertices (G : SimpleGraph V) (T : Finset V) (X : Set V) : Set V :=
  {t | t ∈ T ∧ (t ∈ X ∨ (t ∈ cubicVertices G T ∧ ∃ x ∈ X, x ∉ T ∧ G.Adj t x))}

/-- One of two disjoint sets has at most one attached vertex. -/
theorem exists_attachedVertices_subset (hT : G.IsNClique 3 T) {X Y : Set V} (hXY : Disjoint X Y)
    (hX : Disjoint X (cubicVertices G T)) (hY : Disjoint Y (cubicVertices G T)) :
    ∃ t ∈ T, attachedVertices G T X ⊆ {t} ∨ attachedVertices G T Y ⊆ {t} := by
  classical
  have hd {s t : V} (hs : s ∈ attachedVertices G T X) (ht : t ∈ attachedVertices G T Y) :
      s ≠ t := by
    rintro rfl
    obtain ⟨-, hs | ⟨hs, x, hx, hxT, hsx⟩⟩ := hs <;> obtain ⟨-, ht | ⟨ht, y, hy, hyT, hty⟩⟩ := ht
    · exact disjoint_left.1 hXY hs ht
    · exact disjoint_left.1 hX hs ht
    · exact disjoint_left.1 hY ht hs
    · exact disjoint_left.1 hXY hx (eq_of_adj_cubicVertices hT hs hxT hyT hsx hty ▸ hy)
  by_contra! h
  obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq]; decide)
  obtain ⟨x₁, hx₁, -⟩ := not_subset.1 (h t ht).1
  obtain ⟨x₂, hx₂, hx⟩ := not_subset.1 (h x₁ hx₁.1).1
  obtain ⟨y₁, hy₁, -⟩ := not_subset.1 (h t ht).2
  obtain ⟨y₂, hy₂, hy⟩ := not_subset.1 (h y₁ hy₁.1).2
  have hsub : ({x₂, x₁, y₂, y₁} : Finset V) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hx₂.1, hx₁.1, hy₂.1, hy₁.1]
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy,
    hT.card_eq] at h4
  · exact absurd h4 (by decide)
  · simp [hd hx₁ hy₁, hd hx₁ hy₂]
  · simp [hd hx₂ hy₁, hd hx₂ hy₂, show x₂ ≠ x₁ from hx]

/-- In a 3-connected graph `G`, a part `X` of a separation of the graph without the edges and the
vertices of degree three of the triangle `T` has at least two attached vertices. -/
theorem not_attachedVertices_subset (hG : G.IsVertexConnected 3) (hT : G.IsNClique 3 T)
    {S X : Set V} (hS : S.encard ≤ 1) (hX : X.Nonempty) (hXS : Disjoint X S)
    (hXC : Disjoint X (cubicVertices G T))
    (hc : ∀ x ∈ X, ∀ y ∉ cubicVertices G T, G.Adj x y → ¬ (x ∈ T ∧ y ∈ T) → y ∈ X ∨ y ∈ S)
    {t : V} (ht : t ∈ T) : ¬ attachedVertices G T X ⊆ {t} := by
  classical
  intro hA
  have hA' {s : V} (hs : s ∈ T) (hsX : s ∈ X) : s = t := hA ⟨hs, Or.inl hsX⟩
  have hS' : (insert t S).encard ≤ 2 := (encard_insert_le S t).trans
    ((add_le_add_left hS 1).trans (by decide))
  by_cases hne : (X \ {t}).Nonempty
  · -- the set `X` without `t` is separated by `t` and `S`
    have h := mem_or_mem_of_isVertexConnected_three hG hS' hne (disjoint_left.2 fun x hx hx' =>
      hx'.elim hx.2 (disjoint_left.1 hXS hx.1)) (by
        rintro x ⟨hx, hxt⟩ y hxy
        have hxT : x ∉ T := fun h => hxt (hA' h hx)
        by_cases hyt : y = t
        · exact Or.inr (Or.inl hyt)
        by_cases hyC : y ∈ cubicVertices G T
        · exact (hyt (hA ⟨hyC.1, Or.inr ⟨hyC, x, hx, hxT, hxy.symm⟩⟩)).elim
        · exact (hc x hx y hyC hxy fun h => hxT h.1).imp (fun h => ⟨h, hyt⟩) Or.inr)
    have hsub : (T : Set V) ⊆ insert t S := fun s hs =>
      (h s).resolve_left fun h' => h'.2 (hA' hs h'.1)
    have := (encard_le_encard hsub).trans hS'
    rw [encard_coe_eq_coe_finsetCard, hT.card_eq] at this
    exact absurd this (by decide)
  · -- `X` consists of `t`, and `t` has degree three
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    obtain ⟨x, hx⟩ := hX
    obtain rfl : x = t := hne hx
    refine disjoint_left.1 hXC hx ⟨ht, le_antisymm ?_
      (le_encard_neighborSet_of_isVertexConnected (k := 3) hG x)⟩
    have hsub : G.neighborSet x ⊆ (T.erase x : Finset V) ∪ S := by
      intro y hy
      by_cases hyT : y ∈ T
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(SimpleGraph.Adj.ne hy).symm, hyT⟩))
      · refine Or.inr ((hc x hx y (fun h => hyT h.1) hy fun h => hyT h.2).resolve_left fun h => ?_)
        exact (SimpleGraph.Adj.ne hy).symm (hne h)
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ht, hT.card_eq]
    exact (add_le_add_right hS _).trans (by decide)

/-- The simple Δ-to-Y transformation of a 3-connected graph with at least five vertices has at least
four vertices. -/
theorem four_le_card_simpleDeltaToWye (hG : G.IsVertexConnected 3) (hV : 5 ≤ ENat.card V)
    (hT : G.IsNClique 3 T) :
    4 ≤ ENat.card {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t} := by
  classical
  have hsome {A : Set V} (hA : Disjoint A (cubicVertices G T)) :
      A.encard + 1 ≤ ENat.card {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t} := by
    have : (insert none (some '' A)).encard = A.encard + 1 := by
      rw [encard_insert_of_notMem (by simp), (Option.some_injective V).encard_image]
    rw [← this]
    refine encard_le_encard (t := {o : Option V | ∀ t ∈ cubicVertices G T, o ≠ some t}) ?_
    rintro _ (rfl | ⟨x, hx, rfl⟩) t ht
    · exact (Option.some_ne_none t).symm
    · intro h
      exact disjoint_left.1 hA hx (Option.some_injective _ h ▸ ht)
  have hTc : 2 ≤ ((T : Set V)ᶜ).encard := by
    have h : (T : Set V).encard + ((T : Set V)ᶜ).encard = ENat.card V :=
      encard_add_encard_compl _
    rw [encard_coe_eq_coe_finsetCard, hT.card_eq] at h
    rw [← h] at hV
    exact (ENat.add_le_add_iff_left (k := 3) (by decide)).1 (le_trans (by decide) hV)
  by_cases h : (T : Set V) ⊆ cubicVertices G T
  · -- there are at least three vertices outside of the triangle
    suffices h3 : 3 ≤ ((T : Set V)ᶜ).encard from (add_le_add_left h3 1).trans' (by decide) |>.trans
      (hsome (disjoint_left.2 fun x hx hx' => hx hx'.1))
    by_contra! h3
    obtain ⟨u, v, huv, huvT⟩ := encard_eq_two.1
      (le_antisymm (ENat.lt_add_one_iff (by simp) |>.1 h3) hTc)
    have hmem (x : V) (hx : x ∉ T) : x = u ∨ x = v := by
      have : x ∈ ((T : Set V)ᶜ) := hx
      rwa [huvT] at this
    have hu : u ∉ T := by
      change u ∈ ((T : Set V)ᶜ)
      exact huvT ▸ Or.inl rfl
    have hv : v ∉ T := by
      change v ∈ ((T : Set V)ᶜ)
      exact huvT ▸ Or.inr rfl
    have hu' : Disjoint {u} (cubicVertices G T) := disjoint_singleton_left.2 fun h => hu h.1
    have hv' : Disjoint {v} (cubicVertices G T) := disjoint_singleton_left.2 fun h => hv h.1
    obtain ⟨t, ht, h' | h'⟩ := exists_attachedVertices_subset hT (disjoint_singleton.2 huv) hu' hv'
    · exact not_attachedVertices_subset hG hT (encard_singleton v).le (singleton_nonempty u)
        (disjoint_singleton.2 huv) hu' (fun x _ y hy _ _ => hmem y fun h'' => hy (h h'')) ht h'
    · exact not_attachedVertices_subset hG hT (encard_singleton u).le (singleton_nonempty v)
        (disjoint_singleton.2 huv.symm) hv'
        (fun x _ y hy _ _ => (hmem y fun h'' => hy (h h'')).symm) ht h'
  · obtain ⟨t, ht, htC⟩ := not_subset.1 h
    refine le_trans ?_ (hsome (A := insert t (T : Set V)ᶜ) (disjoint_left.2 ?_))
    · rw [encard_insert_of_notMem (by simpa using ht)]
      exact (add_le_add_left (add_le_add_left hTc 1) 1).trans' (by decide)
    · rintro x (rfl | hx) hx'
      exacts [htC hx', hx hx'.1]

/-- **The simple Δ-to-Y transformation preserves 3-connectedness.** Let `G` be a 3-connected graph
with at least five vertices and `T` a triangle of `G`. If the triangle is replaced by a vertex
joined to its three vertices, and those of these vertices that have then degree two are removed by
series reductions, then the result is 3-connected. This is the dual form of Lemma 4.2(ii) of
G. M. Ziegler, *Lectures on Polytopes*; neither planarity nor a condition on the triangle is
needed. -/
theorem isVertexConnected_simpleDeltaToWye (hG : G.IsVertexConnected 3) (hV : 5 ≤ ENat.card V)
    (hT : G.IsNClique 3 T) : (simpleDeltaToWye G T).IsVertexConnected 3 := by
  classical
  have hnone : ∀ t ∈ cubicVertices G T, none ≠ some t := fun t _ => (Option.some_ne_none t).symm
  have hsome {x : V} (hx : x ∉ cubicVertices G T) : ∀ t ∈ cubicVertices G T, some x ≠ some t :=
    fun t ht h => hx (Option.some_injective _ h ▸ ht)
  -- the vertices of `G` in a set of vertices of the transformed graph
  let L (A : Set {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t}) : Set V :=
    {x | ∃ hx, ⟨some x, hx⟩ ∈ A}
  have hLC (A) : Disjoint (L A) (cubicVertices G T) :=
    disjoint_left.2 fun x ⟨hx, _⟩ hxC => hx x hxC rfl
  have hLd {A B : Set {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t}} (h : Disjoint A B) :
      Disjoint (L A) (L B) :=
    disjoint_left.2 fun x ⟨_, hx⟩ ⟨_, hx'⟩ => disjoint_left.1 h hx hx'
  have hLe (A) : (L A).encard ≤ A.encard := by
    rw [← (Option.some_injective V).encard_image, ← Subtype.val_injective.encard_image A]
    refine encard_le_encard ?_
    rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨_, h, rfl⟩
  have hLe' (A) (hA : ⟨none, hnone⟩ ∈ A) : (L A).encard + 1 ≤ A.encard := by
    rw [← (Option.some_injective V).encard_image, ← Subtype.val_injective.encard_image A,
      ← encard_insert_of_notMem (a := none) (by simp)]
    refine encard_le_encard ?_
    rintro _ (rfl | ⟨x, ⟨hx, h⟩, rfl⟩)
    exacts [⟨_, hA, rfl⟩, ⟨_, h, rfl⟩]
  -- a separation such that the added vertex belongs to `X`
  have key (S X Y : Set {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t}) (hS : S.encard ≤ 2)
      (hY : Y.Nonempty) (hYS : Disjoint Y S) (hc : ∀ z, z ∈ X ∨ z ∈ Y ∨ z ∈ S)
      (he : ∀ x ∈ X, ∀ y ∈ Y, ¬ (simpleDeltaToWye G T).Adj x y) (hX : ⟨none, hnone⟩ ∈ X)
      (hXY : ⟨none, hnone⟩ ∉ Y) : False := by
    have hYT (y : V) (hy : y ∈ L Y) : y ∉ T ∧ ∀ t ∈ cubicVertices G T, ¬ G.Adj t y := by
      obtain ⟨hy₁, hy₂⟩ := hy
      have h := he _ hX _ hy₂
      rw [simpleDeltaToWye_adj_none_some] at h
      push Not at h
      exact h
    have hYne : (L Y).Nonempty := by
      obtain ⟨⟨_ | y, hy'⟩, hy⟩ := hY
      exacts [(hXY hy).elim, ⟨y, hy', hy⟩]
    have h := mem_or_mem_of_isVertexConnected_three hG ((hLe S).trans hS) hYne (hLd hYS) (by
      intro y hy z hyz
      have hzC : z ∉ cubicVertices G T := fun h => (hYT y hy).2 z h hyz.symm
      rcases hc ⟨some z, hsome hzC⟩ with h | h | h
      · obtain ⟨hy', hy⟩ := hy
        refine (he _ h _ hy ((simpleDeltaToWye_adj_some_some _ _).2 ⟨hyz.symm, fun h' => ?_⟩)).elim
        exact (hYT y ⟨hy', hy⟩).1 h'.2
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩)
    have hsub : (T : Set V) ⊆ L S := fun t ht => (h t).resolve_left fun h' => (hYT t h').1 ht
    have := (encard_le_encard hsub).trans ((hLe S).trans hS)
    rw [encard_coe_eq_coe_finsetCard, hT.card_eq] at this
    exact absurd this (by decide)
  -- a separation such that the added vertex belongs to `S`
  have key' (S X Y : Set {o : Option V // ∀ t ∈ cubicVertices G T, o ≠ some t}) (hS : S.encard ≤ 2)
      (hX : X.Nonempty) (hXS : Disjoint X S) (hc : ∀ z, z ∈ X ∨ z ∈ Y ∨ z ∈ S)
      (he : ∀ x ∈ X, ∀ y ∈ Y, ¬ (simpleDeltaToWye G T).Adj x y) (hS' : ⟨none, hnone⟩ ∈ S)
      {t : V} (ht : t ∈ T) : ¬ attachedVertices G T (L X) ⊆ {t} := by
    refine not_attachedVertices_subset hG hT (S := L S)
      ((ENat.add_le_add_iff_right ENat.one_ne_top).1 ((hLe' S hS').trans hS)) ?_ (hLd hXS) (hLC X)
      ?_ ht
    · obtain ⟨⟨_ | x, hx'⟩, hx⟩ := hX
      exacts [(disjoint_left.1 hXS hx hS').elim, ⟨x, hx', hx⟩]
    · rintro x ⟨hx', hx⟩ y hyC hxy hxyT
      rcases hc ⟨some y, hsome hyC⟩ with h | h | h
      · exact Or.inl ⟨_, h⟩
      · exact (he _ hx _ h ((simpleDeltaToWye_adj_some_some _ _).2 ⟨hxy, hxyT⟩)).elim
      · exact Or.inr ⟨_, h⟩
  refine isVertexConnected_of_forall (four_le_card_simpleDeltaToWye hG hV hT)
    fun S X Y hS hX hY hXY hXS hYS hc he => ?_
  replace hS : S.encard ≤ 2 := ENat.lt_add_one_iff (by simp) |>.1 hS
  have hc' z : z ∈ Y ∨ z ∈ X ∨ z ∈ S := or_left_comm.1 (hc z)
  have he' : ∀ y ∈ Y, ∀ x ∈ X, ¬ (simpleDeltaToWye G T).Adj y x :=
    fun y hy x hx h => he x hx y hy h.symm
  rcases hc ⟨none, hnone⟩ with h | h | h
  · exact key S X Y hS hY hYS hc he h (disjoint_left.1 hXY h)
  · exact key S Y X hS hX hXS hc' he' h (disjoint_right.1 hXY h)
  · obtain ⟨t, ht, h' | h'⟩ := exists_attachedVertices_subset hT (hLd hXY) (hLC X) (hLC Y)
    · exact key' S X Y hS hX hXS hc he h ht h'
    · exact key' S Y X hS hY hYS hc' he' h ht h'

end Triangle

end TopComb
