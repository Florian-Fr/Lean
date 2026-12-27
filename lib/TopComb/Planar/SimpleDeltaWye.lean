module

public import TopComb.Planar.DeltaWyeConnectivity
public import TopComb.Planar.GridReductions

@[expose] public section

/-!
# Simple Delta-Wye reductions of 3-connected planar graphs

* `TopComb.IsPlanarMinor.induction_isVertexConnected_three`: **an induction principle for
  3-connected planar graphs**. A property of simple graphs holds for all 3-connected minors of
  finite planar graphs if it holds for `K₄` and passes from the result of a simple Δ-to-Y or Y-to-Δ
  transformation to the graph. In the two steps both graphs are 3-connected and minors of finite
  planar graphs, and the graph has at least five vertices.
* `TopComb.IsPlanarGraph.induction_isVertexConnected_three`: the same for finite planar graphs, with
  the properties of the class that are used in applications: there are no minors `K_{3,3}`, and the
  triangles do not separate the graphs.
* `TopComb.not_isVertexConnected_completeGraph_four`: the transformations of `K₄` give graphs with
  three and two vertices, which are not 3-connected.
* `TopComb.IsSimpleDeltaWyeReducible G`: the 3-connected graph `G` can be transformed into `K₄` by a
  sequence of simple Δ-to-Y transformations of nonseparating triangles and simple Y-to-Δ
  transformations, where all graphs are 3-connected.
* `TopComb.IsPlanarGraph.isSimpleDeltaWyeReducible`: **every finite 3-connected planar graph can be
  reduced to `K₄` in this way.** G. M. Ziegler, *Lectures on Polytopes*, Corollary 4.7.

**Nonseparating triangles.** If the vertices of a triangle separate a 3-connected graph, then each
of them has neighbours in two different parts, and the Δ-to-Y transformation of the triangle has a
minor `K_{3,3}` (`TopComb.preconnected_induce_compl_of_not_isMinorOf`). Likewise, if the three
neighbours of a vertex `w` separate the graph without `w`, then the graph has a minor `K_{3,3}`
(`TopComb.preconnected_induce_eliminateVertex_of_not_isMinorOf`).
-/

open Set

namespace TopComb

universe u

/-! ### Triangles that separate the graph -/

section Separating

variable {V : Type*} {G : SimpleGraph V}

/-- **A criterion for a minor `K_{3,3}`**: there are three vertices, and three disjoint connected
sets of further vertices, each of which has a neighbour of each of the three vertices. -/
theorem isMinorOf_completeBipartite_of_connected (t : Fin 3 → V) (ht : Function.Injective t)
    (B : Fin 3 → Set V) (hB : ∀ i, (G.induce (B i)).Connected)
    (hd : Pairwise (Function.onFun Disjoint B)) (htB : ∀ i j, t i ∉ B j)
    (h : ∀ i j, ∃ x ∈ B j, G.Adj (t i) x) :
    IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  refine ⟨Sum.elim (fun i => {t i}) B, ?_, ?_, ?_⟩
  · rintro (i | j)
    exacts [connected_induce_singleton _, hB j]
  · rintro (i | j) (i' | j') hne
    · exact disjoint_singleton.2 fun h => hne (congrArg _ (ht h))
    · exact disjoint_singleton_left.2 (htB i j')
    · exact disjoint_singleton_right.2 (htB i' j)
    · exact hd fun h => hne (congrArg _ h)
  · rintro (i | j) (i' | j') hadj
    · simp at hadj
    · obtain ⟨x, hx, hadj⟩ := h i j'
      exact ⟨_, rfl, x, hx, hadj⟩
    · obtain ⟨x, hx, hadj⟩ := h i' j
      exact ⟨x, hx, _, rfl, hadj.symm⟩
    · simp at hadj

/-- Let `T` be a set of three vertices of a 3-connected graph, and `Z` a set of vertices outside of
`T` whose further neighbours belong to `T`. If `Z` does not induce a connected graph, then it
contains two disjoint connected sets in which every vertex of `T` has a neighbour. -/
theorem exists_connected_of_not_preconnected (hG : G.IsVertexConnected 3) {T : Finset V}
    (hT : T.card = 3) {Z : Set V} (hZT : ∀ z ∈ Z, z ∉ T)
    (hZ : ∀ z ∈ Z, ∀ y, G.Adj z y → y ∈ Z ∨ y ∈ T) (h : ¬ (G.induce Z).Preconnected) :
    ∃ X Y : Set V, X ⊆ Z ∧ Y ⊆ Z ∧ Disjoint X Y ∧ (G.induce X).Connected ∧
      (G.induce Y).Connected ∧ (∀ t ∈ T, ∃ x ∈ X, G.Adj t x) ∧ ∀ t ∈ T, ∃ y ∈ Y, G.Adj t y := by
  classical
  rw [SimpleGraph.Preconnected] at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  -- the component of a vertex
  let C (u : Z) : Set V := {x | ∃ hx : x ∈ Z, (G.induce Z).Reachable u ⟨x, hx⟩}
  have hC (u : Z) : (G.induce (C u)).Connected := by
    refine connected_induce_iff.2 ⟨⟨u, u.2, .refl _⟩, fun x hx S hxS hS z hz => ?_⟩
    obtain ⟨hxZ, hx⟩ := hx
    obtain ⟨hzZ, hz⟩ := hz
    refine (mem_of_reachable (hx.symm.trans hz) (X := {y | y.1 ∈ C u ∧ y.1 ∈ S}) ?_
      ⟨⟨hxZ, hx⟩, hxS⟩).2
    rintro a ⟨⟨haZ, ha⟩, haS⟩ b hab
    have hb : b.1 ∈ C u := ⟨b.2, ha.trans (SimpleGraph.Adj.reachable hab)⟩
    exact ⟨hb, hS a ⟨haZ, ha⟩ haS b hb hab⟩
  have hCT (u v : Z) (huv : ¬ (G.induce Z).Reachable u v) (t : V) (ht : t ∈ T) :
      ∃ x ∈ C u, G.Adj t x := by
    by_contra! hcon
    have := mem_or_mem_of_isVertexConnected_three hG (S := (T.erase t : Finset V)) (X := C u)
      (by rw [encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ht, hT]; rfl)
      ⟨u, u.2, .refl _⟩
      (disjoint_left.2 fun x hx hx' => hZT x hx.1 (Finset.mem_of_mem_erase hx')) (by
        rintro x ⟨hxZ, hx⟩ y hxy
        rcases hZ x hxZ y hxy with hy | hy
        · exact Or.inl ⟨hy, hx.trans (SimpleGraph.Adj.reachable (G := G.induce Z) hxy)⟩
        · refine Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, hy⟩))
          rintro rfl
          exact hcon x ⟨hxZ, hx⟩ hxy.symm) v
    rcases this with ⟨_, h⟩ | h
    exacts [huv h, hZT v v.2 (Finset.mem_of_mem_erase h)]
  exact ⟨C u, C v, fun x hx => hx.1, fun x hx => hx.1,
    disjoint_left.2 fun x ⟨_, hx⟩ ⟨_, hx'⟩ => huv (hx.trans hx'.symm), hC u, hC v,
    hCT u v huv, hCT v u fun h => huv h.symm⟩

/-- **The neighbours of a vertex of degree three.** Let `w` be a vertex of degree three of a
3-connected graph without minor `K_{3,3}`. Then the triangle that arises by the Y-to-Δ
transformation at `w` does not separate the resulting graph: the graph without `w` and its
neighbours is connected, or empty. -/
theorem preconnected_induce_eliminateVertex_of_not_isMinorOf (hG : G.IsVertexConnected 3) {w : V}
    (hw : (G.neighborSet w).encard = 3)
    (h : ¬ IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    ((eliminateVertex G w).induce {x : {x // x ≠ w} | ¬ G.Adj w x}).Preconnected := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := encard_eq_three.1 hw
  have hmem (x : V) : x ∈ ({a, b, c} : Finset V) ↔ G.Adj w x := by
    rw [← SimpleGraph.mem_neighborSet, hN]
    simp
  have hpre : (G.induce {x | x ≠ w ∧ ¬ G.Adj w x}).Preconnected := by
    by_contra hcon
    obtain ⟨X, Y, hX, hY, hXY, hXc, hYc, hXT, hYT⟩ := exists_connected_of_not_preconnected hG
      (T := {a, b, c}) (Z := {x | x ≠ w ∧ ¬ G.Adj w x})
      (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
      (fun z hz hz' => hz.2 ((hmem z).1 hz')) (fun z hz y hzy => by
        by_cases hy : G.Adj w y
        · exact Or.inr ((hmem y).2 hy)
        · exact Or.inl ⟨fun e => hz.2 (e ▸ hzy).symm, hy⟩) hcon
    have ht (i : Fin 3) : ![a, b, c] i ∈ ({a, b, c} : Finset V) := by
      fin_cases i <;> simp
    refine h (isMinorOf_completeBipartite_of_connected ![a, b, c] ?_ ![{w}, X, Y] ?_ ?_ ?_ ?_)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro j
      fin_cases j
      exacts [connected_induce_singleton _, hXc, hYc]
    · have h₁ : Disjoint {w} X := disjoint_singleton_left.2 fun h => (hX h).1 rfl
      have h₂ : Disjoint {w} Y := disjoint_singleton_left.2 fun h => (hY h).1 rfl
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, h₁, h₂, h₁.symm, (hij rfl).elim, hXY, h₂.symm, hXY.symm,
        (hij rfl).elim]
    · intro i j
      have hi := (hmem _).1 (ht i)
      fin_cases j
      exacts [fun e => hi.ne (mem_singleton_iff.1 e).symm, fun e => (hX e).2 hi,
        fun e => (hY e).2 hi]
    · intro i j
      fin_cases j
      exacts [⟨w, rfl, ((hmem _).1 (ht i)).symm⟩, hXT _ (ht i), hYT _ (ht i)]
  let f : G.induce {x | x ≠ w ∧ ¬ G.Adj w x} →g
      (eliminateVertex G w).induce {x : {x // x ≠ w} | ¬ G.Adj w x} :=
    ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun {a b} hab =>
      ⟨SimpleGraph.Adj.ne (G := G) hab, Or.inl hab⟩⟩
  rintro ⟨⟨x, hxw⟩, hx⟩ ⟨⟨y, hyw⟩, hy⟩
  exact (hpre ⟨x, hxw, hx⟩ ⟨y, hyw, hy⟩).map f

/-- **Triangles that separate the graph.** Let `T` be a triangle of a 3-connected graph `G`. If the
simple Δ-to-Y transformation of `T` has no minor `K_{3,3}`, then `T` does not separate `G`: the
graph without the vertices of `T` is connected, or empty. -/
theorem preconnected_induce_compl_of_not_isMinorOf (hG : G.IsVertexConnected 3) {T : Finset V}
    (hT : G.IsNClique 3 T)
    (h : ¬ IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) (simpleDeltaToWye G T)) :
    (G.induce (T : Set V)ᶜ).Preconnected := by
  classical
  by_contra hcon
  obtain ⟨X, Y, hX, hY, hXY, hXc, hYc, hXT, hYT⟩ := exists_connected_of_not_preconnected hG
    hT.card_eq (fun z hz => hz) (fun z hz y hzy => (em (y ∈ T)).symm) hcon
  -- the vertices of the triangle have degree at least four
  have hC (t : V) : t ∉ cubicVertices G T := fun ht => by
    obtain ⟨x, hx, htx⟩ := hXT t ht.1
    obtain ⟨y, hy, hty⟩ := hYT t ht.1
    exact disjoint_left.1 hXY hx (eq_of_adj_cubicVertices hT ht (hX hx) (hY hy) htx hty ▸ hy)
  refine h (IsMinorOf.trans ?_ (isMinorOf_of_hom (H := deltaToWye G T)
    ⟨fun o => ⟨o, fun t ht => (hC t ht).elim⟩, fun {a b} hab => ⟨hab.ne, Or.inl hab⟩⟩
    fun a b hab => congrArg Subtype.val hab))
  obtain ⟨a, b, c, hab, hac, hbc, hTe⟩ := Finset.card_eq_three.1 hT.card_eq
  have ht (i : Fin 3) : ![a, b, c] i ∈ T := by
    rw [hTe]
    fin_cases i <;> simp
  have hc {X : Set V} (hX : X ⊆ (T : Set V)ᶜ) (hXc : (G.induce X).Connected) :
      ((deltaToWye G T).induce (some '' X)).Connected :=
    connected_induce_deltaToWye hXc fun x hx _ _ hxT => (hX hx hxT).elim
  have he {X : Set V} (hX : X ⊆ (T : Set V)ᶜ) (hXT : ∀ t ∈ T, ∃ x ∈ X, G.Adj t x) (i : Fin 3) :
      ∃ x ∈ some '' X, (deltaToWye G T).Adj (some (![a, b, c] i)) x := by
    obtain ⟨x, hx, hadj⟩ := hXT _ (ht i)
    exact ⟨_, ⟨x, hx, rfl⟩, hadj, fun h => hX hx h.2⟩
  have hn {X : Set V} (hX : X ⊆ (T : Set V)ᶜ) (i : Fin 3) : some (![a, b, c] i) ∉ some '' X := by
    rintro ⟨x, hx, hxi⟩
    exact hX hx (Option.some_injective _ hxi ▸ ht i)
  refine isMinorOf_completeBipartite_of_connected (fun i => some (![a, b, c] i)) ?_
    ![{none}, some '' X, some '' Y] ?_ ?_ ?_ ?_
  · intro i j hij
    replace hij := Option.some_injective _ hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j
    exacts [connected_induce_singleton _, hc hX hXc, hc hY hYc]
  · have h₁ (X : Set V) : Disjoint {none} (some '' X) := disjoint_singleton_left.2 (by simp)
    have h₂ := (disjoint_image_iff (Option.some_injective V)).2 hXY
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h₁ X, h₁ Y, (h₁ X).symm, (hij rfl).elim, h₂, (h₁ Y).symm, h₂.symm,
      (hij rfl).elim]
  · intro i j
    fin_cases j
    exacts [Option.some_ne_none _, hn hX i, hn hY i]
  · intro i j
    fin_cases j
    exacts [⟨none, rfl, ht i⟩, he hX hXT i, he hY hYT i]

end Separating

/-! ### Induction for 3-connected planar graphs -/

/-- **The exception `K₄`**: the Y-to-Δ transformation of a vertex and the simple Δ-to-Y
transformation of a triangle of the complete graph with four vertices give graphs that are not
3-connected; they have three and two vertices. -/
theorem not_isVertexConnected_completeGraph_four :
    (∀ v, ¬ (eliminateVertex (⊤ : SimpleGraph (Fin 4)) v).IsVertexConnected 3) ∧
      ¬ (simpleDeltaToWye (⊤ : SimpleGraph (Fin 4)) {0, 1, 2}).IsVertexConnected 3 := by
  constructor
  · intro v h
    have := h.add_one_le_natCard (n := 3)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin] at this
    exact absurd this (by decide)
  · intro h
    have := h.add_one_le_natCard (n := 3)
    rw [simpleDeltaToWye_completeGraph_four.2] at this
    exact absurd this (by decide)

/-- **An induction principle for 3-connected planar graphs.** Let `P` be a property of simple graphs
that holds for the complete graphs with four vertices and has the following two properties, for all
3-connected graphs `H` with at least five vertices that are minors of finite planar graphs.

* If `w` is a vertex of degree three and the graph obtained by the Y-to-Δ transformation at `w`,
  with omission of parallel edges, satisfies `P`, then `H` satisfies `P`.
* If `T` is a triangle and the graph obtained by the simple Δ-to-Y transformation of `T` satisfies
  `P`, then `H` satisfies `P`.

In both cases the graph obtained is 3-connected and a minor of a finite planar graph. Then `P` holds
for all 3-connected minors of finite planar graphs. -/
theorem IsPlanarMinor.induction_isVertexConnected_three
    {P : ∀ ⦃W : Type u⦄, SimpleGraph W → Prop}
    (hK : ∀ ⦃W : Type u⦄, Nat.card W = 4 → P (⊤ : SimpleGraph W))
    (hY : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (w : W), IsPlanarMinor H →
      H.IsVertexConnected 3 → 5 ≤ Nat.card W → (H.neighborSet w).encard = 3 →
      IsPlanarMinor (eliminateVertex H w) → (eliminateVertex H w).IsVertexConnected 3 →
      P (eliminateVertex H w) → P H)
    (hΔ : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (T : Finset W), IsPlanarMinor H →
      H.IsVertexConnected 3 → 5 ≤ Nat.card W → H.IsNClique 3 T →
      IsPlanarMinor (simpleDeltaToWye H T) → (simpleDeltaToWye H T).IsVertexConnected 3 →
      P (simpleDeltaToWye H T) → P H)
    {V : Type u} {G : SimpleGraph V} (hG : IsPlanarMinor G) (h3 : G.IsVertexConnected 3) : P G := by
  -- graphs with four vertices are complete
  have h4 {W : Type u} [Finite W] {H : SimpleGraph W} (h3 : H.IsVertexConnected 3)
      (h : ¬ 5 ≤ ENat.card W) : P H := by
    have hc := eq_top_of_isVertexConnected_three h3
    have h' := h3.add_one_le_card
    rw [ENat.card_eq_coe_natCard] at hc h h'
    have hW : Nat.card W = 4 := by
      have h₁ : ¬ 5 ≤ Nat.card W := fun h₁ => h (by exact_mod_cast h₁)
      have h₂ : 3 + 1 ≤ Nat.card W := by exact_mod_cast h'
      lia
    rw [hc (by exact_mod_cast hW)]
    exact hK hW
  have hcard {W : Type u} [Finite W] (h : 5 ≤ ENat.card W) : 5 ≤ Nat.card W := by
    rw [ENat.card_eq_coe_natCard] at h
    exact_mod_cast h
  refine (hG.isDeltaWyeReducible.induction_isVertexConnected_three isMinorClosed_isPlanarMinor
    (P := fun W H => IsPlanarMinor H ∧ P H) (fun W _ H w hH h3 hw h => ⟨hH, ?_⟩)
    (fun W _ H T hH h3 hT h => ⟨hH, ?_⟩) (isMinorOf_refl G) h3).2
  · by_cases h5 : 5 ≤ ENat.card W
    · have h3' := isVertexConnected_eliminateVertex h3 (h5.trans' (by decide)) w
      exact hY H w hH h3 (hcard h5) hw (h h3').1 h3' (h h3').2
    · exact h4 h3 h5
  · by_cases h5 : 5 ≤ ENat.card W
    · have h3' := isVertexConnected_simpleDeltaToWye h3 h5 hT
      exact hΔ H T hH h3 (hcard h5) hT (h h3').1 h3' (h h3').2
    · exact h4 h3 h5

/-- **An induction principle for finite 3-connected planar graphs.** Let `P` be a property of simple
graphs that holds for the complete graphs with four vertices and has the following two properties,
for all finite 3-connected graphs `H` with at least five vertices.

* Let `H` have no minor `K_{3,3}`, let `w` be a vertex of degree three, and let the neighbours of
  `w` not separate the graph obtained by the Y-to-Δ transformation at `w`. If this graph is
  3-connected and satisfies `P`, then `H` satisfies `P`.
* Let `T` be a triangle that does not separate `H`. If the graph obtained by the simple Δ-to-Y
  transformation of `T` is 3-connected and satisfies `P`, then `H` satisfies `P`.

Then `P` holds for all finite 3-connected planar graphs. -/
theorem IsPlanarGraph.induction_isVertexConnected_three
    {P : ∀ ⦃W : Type u⦄, SimpleGraph W → Prop}
    (hK : ∀ ⦃W : Type u⦄, Nat.card W = 4 → P (⊤ : SimpleGraph W))
    (hY : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (w : W),
      ¬ IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) H →
      H.IsVertexConnected 3 → 5 ≤ Nat.card W → (H.neighborSet w).encard = 3 →
      ((eliminateVertex H w).induce {x : {x // x ≠ w} | ¬ H.Adj w x}).Preconnected →
      (eliminateVertex H w).IsVertexConnected 3 → P (eliminateVertex H w) → P H)
    (hΔ : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W) (T : Finset W),
      H.IsVertexConnected 3 → 5 ≤ Nat.card W → H.IsNClique 3 T →
      (H.induce (T : Set W)ᶜ).Preconnected →
      (simpleDeltaToWye H T).IsVertexConnected 3 → P (simpleDeltaToWye H T) → P H)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G)
    (h3 : G.IsVertexConnected 3) : P G :=
  (hG.isPlanarMinor (isMinorOf_refl G)).induction_isVertexConnected_three hK
    (fun _ _ H w hH h3 h5 hw _ h3' h => hY H w hH.not_isMinorOf_completeBipartite h3 h5 hw
      (preconnected_induce_eliminateVertex_of_not_isMinorOf h3 hw
        hH.not_isMinorOf_completeBipartite) h3' h)
    (fun _ _ H T _ h3 h5 hT hH' h3' h => hΔ H T h3 h5 hT
      (preconnected_induce_compl_of_not_isMinorOf h3 hT hH'.not_isMinorOf_completeBipartite) h3' h)
    h3

/-! ### Reduction to the complete graph with four vertices -/

/-- **Reduction to `K₄` by simple Delta-Wye transformations.** The 3-connected graph `G` can be
transformed into a complete graph with four vertices by a sequence of

* Y-to-Δ transformations at vertices of degree three with omission of parallel edges, and
* Δ-to-Y transformations of triangles that do not separate the graph, followed by the series
  reductions at the vertices of the triangle that have then degree two,

where all graphs of the sequence are 3-connected. -/
inductive IsSimpleDeltaWyeReducible : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop
  /-- The end of the sequence is a complete graph with four vertices. -/
  | top {V : Type u} (hV : Nat.card V = 4) : IsSimpleDeltaWyeReducible (⊤ : SimpleGraph V)
  /-- The first step is a simple Y-to-Δ transformation. -/
  | eliminateVertex {V : Type u} {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (v : V)
      (hv : (G.neighborSet v).encard = 3) (h : IsSimpleDeltaWyeReducible (eliminateVertex G v)) :
      IsSimpleDeltaWyeReducible G
  /-- The first step is a simple Δ-to-Y transformation of a nonseparating triangle. -/
  | simpleDeltaToWye {V : Type u} {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (T : Finset V)
      (hT : G.IsNClique 3 T) (hT' : (G.induce (T : Set V)ᶜ).Preconnected)
      (h : IsSimpleDeltaWyeReducible (simpleDeltaToWye G T)) : IsSimpleDeltaWyeReducible G

/-- All graphs of a reduction to `K₄` are 3-connected. -/
theorem IsSimpleDeltaWyeReducible.isVertexConnected {V : Type u} {G : SimpleGraph V}
    (h : IsSimpleDeltaWyeReducible G) : G.IsVertexConnected 3 := by
  cases h with
  | top hV =>
    rw [SimpleGraph.isVertexConnected_top_iff]
    have : Finite V := Nat.finite_of_card_ne_zero (by lia)
    rw [ENat.card_eq_coe_natCard, hV]
    decide
  | eliminateVertex hG => exact hG
  | simpleDeltaToWye hG => exact hG

/-- **Every 3-connected minor of a finite planar graph can be reduced to `K₄` by simple Delta-Wye
transformations.** -/
theorem IsPlanarMinor.isSimpleDeltaWyeReducible {V : Type u} {G : SimpleGraph V}
    (hG : IsPlanarMinor G) (h3 : G.IsVertexConnected 3) : IsSimpleDeltaWyeReducible G :=
  hG.induction_isVertexConnected_three (fun _ hW => .top hW)
    (fun _ _ _ w _ h3 _ hw _ _ h => .eliminateVertex h3 w hw h)
    (fun _ _ _ T _ h3 _ hT hH' _ h => .simpleDeltaToWye h3 T hT
      (preconnected_induce_compl_of_not_isMinorOf h3 hT hH'.not_isMinorOf_completeBipartite) h) h3

/-- **Every finite 3-connected planar graph can be reduced to `K₄` by simple Delta-Wye
transformations.** G. M. Ziegler, *Lectures on Polytopes*, Corollary 4.7. -/
theorem IsPlanarGraph.isSimpleDeltaWyeReducible {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) : IsSimpleDeltaWyeReducible G :=
  (hG.isPlanarMinor (isMinorOf_refl G)).isSimpleDeltaWyeReducible h3

end TopComb
