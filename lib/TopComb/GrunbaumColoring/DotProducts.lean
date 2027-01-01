module

public import TopComb.GrunbaumColoring.TaitColorings

/-!
# Dot products of cubic graphs

Let `S` and `Y` be cubic graphs, let `a₁a₂` and `b₁b₂` be edges of `S` with no common end, and let
`uv` be an edge of `Y`. A dot product of `S` and `Y` is obtained by deleting the two edges from `S`
and the vertices `u` and `v` from `Y`, and by joining `a₁, a₂` to the other neighbours `u₁, u₂` of
`u` and `b₁, b₂` to the other neighbours `v₁, v₂` of `v`.

* `TopComb.GrunbaumColoring.IsDotProduct`: dot products.
* `TopComb.GrunbaumColoring.IsDotProduct.isCubic`: dot products of cubic graphs are cubic.
* `TopComb.GrunbaumColoring.IsDotProduct.edgeColorable_or`,
  `TopComb.GrunbaumColoring.IsDotProduct.not_edgeColorable`: **the theorem of Isaacs and of
  Adelson-Velskii and Titov**: a dot product of two cubic graphs without Tait colouring has no Tait
  colouring.

## References

* G. M. Adelson-Velskii, V. K. Titov, *On edge 4-chromatic cubic graphs* (in Russian), Proc. Seminar
  of 1971 at Moscow Univ., Voprosy Kibernetiki, 1973, 5–14.
* R. Isaacs, *Infinite families of nontrivial trivalent graphs which are not Tait colorable*, Amer.
  Math. Monthly 82 (1975), 221–239.
* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 2.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

variable {V W U : Type*}

/-- The vertices `a₁, a₂, b₁, b₂` of the graph `S` are the ends of two edges `a₁a₂` and `b₁b₂` with
no common end. -/
structure IsDisjointEdgePair (S : SimpleGraph W) (a₁ a₂ b₁ b₂ : W) : Prop where
  /-- The first edge. -/
  adj_a : S.Adj a₁ a₂
  /-- The second edge. -/
  adj_b : S.Adj b₁ b₂
  /-- The edges have no common end. -/
  ne₁₁ : a₁ ≠ b₁
  /-- The edges have no common end. -/
  ne₁₂ : a₁ ≠ b₂
  /-- The edges have no common end. -/
  ne₂₁ : a₂ ≠ b₁
  /-- The edges have no common end. -/
  ne₂₂ : a₂ ≠ b₂

/-- The vertex `u` of the graph `Y` has exactly the three neighbours `v`, `u₁`, `u₂`. -/
structure HasNeighbors (Y : SimpleGraph V) (u v u₁ u₂ : V) : Prop where
  /-- The neighbours of `u`. -/
  adj_iff : ∀ w, Y.Adj u w ↔ w = v ∨ w = u₁ ∨ w = u₂
  /-- The neighbours are different. -/
  ne₁ : u₁ ≠ v
  /-- The neighbours are different. -/
  ne₂ : u₂ ≠ v
  /-- The neighbours are different. -/
  ne : u₁ ≠ u₂

/-- The graph `D` is the **dot product** of `S` and `Y` for the edges `a₁a₂` and `b₁b₂` of `S` and
the edge `uv` of `Y`, where `u₁, u₂` are the other neighbours of `u` and `v₁, v₂` are the other
neighbours of `v`: it consists of a copy `i` of `S` without the two edges, a copy `j` of `Y` without
the vertices `u` and `v`, and the edges `a₁u₁`, `a₂u₂`, `b₁v₁`, `b₂v₂`. The values `j u` and `j v`
have no meaning. -/
structure IsDotProduct (S : SimpleGraph W) (a₁ a₂ b₁ b₂ : W) (Y : SimpleGraph V)
    (u v u₁ u₂ v₁ v₂ : V) (D : SimpleGraph U) (i : W → U) (j : V → U) : Prop where
  /-- The two edges of `S`. -/
  edges : IsDisjointEdgePair S a₁ a₂ b₁ b₂
  /-- The neighbours of `u`. -/
  neighbors_u : HasNeighbors Y u v u₁ u₂
  /-- The neighbours of `v`. -/
  neighbors_v : HasNeighbors Y v u v₁ v₂
  /-- Different vertices of `S` have different copies. -/
  inj_i : Function.Injective i
  /-- Different vertices of `Y - {u, v}` have different copies. -/
  inj_j : ∀ y y', y ≠ u → y ≠ v → y' ≠ u → y' ≠ v → j y = j y' → y = y'
  /-- The two copies are disjoint. -/
  disjoint : ∀ x y, y ≠ u → y ≠ v → i x ≠ j y
  /-- The two copies contain all vertices. -/
  cover : ∀ w, (∃ x, i x = w) ∨ ∃ y, y ≠ u ∧ y ≠ v ∧ j y = w
  /-- The edges in the copy of `S`. -/
  adj_i : ∀ x x', D.Adj (i x) (i x') ↔
    S.Adj x x' ∧ s(x, x') ≠ s(a₁, a₂) ∧ s(x, x') ≠ s(b₁, b₂)
  /-- The edges in the copy of `Y`. -/
  adj_j : ∀ y y', y ≠ u → y ≠ v → y' ≠ u → y' ≠ v → (D.Adj (j y) (j y') ↔ Y.Adj y y')
  /-- The four edges between the two copies. -/
  adj_ij : ∀ x y, y ≠ u → y ≠ v → (D.Adj (i x) (j y) ↔
    x = a₁ ∧ y = u₁ ∨ x = a₂ ∧ y = u₂ ∨ x = b₁ ∧ y = v₁ ∨ x = b₂ ∧ y = v₂)

namespace IsDotProduct

variable {S : SimpleGraph W} {a₁ a₂ b₁ b₂ : W} {Y : SimpleGraph V} {u v u₁ u₂ v₁ v₂ : V}
  {D : SimpleGraph U} {i : W → U} {j : V → U}

section Neighbours

variable (h : IsDotProduct S a₁ a₂ b₁ b₂ Y u v u₁ u₂ v₁ v₂ D i j)

include h

theorem u₁_ne : u₁ ≠ u ∧ u₁ ≠ v :=
  ⟨((h.neighbors_u.adj_iff u₁).2 (.inr (.inl rfl))).ne', h.neighbors_u.ne₁⟩

theorem u₂_ne : u₂ ≠ u ∧ u₂ ≠ v :=
  ⟨((h.neighbors_u.adj_iff u₂).2 (.inr (.inr rfl))).ne', h.neighbors_u.ne₂⟩

theorem v₁_ne : v₁ ≠ u ∧ v₁ ≠ v :=
  ⟨h.neighbors_v.ne₁, ((h.neighbors_v.adj_iff v₁).2 (.inr (.inl rfl))).ne'⟩

theorem v₂_ne : v₂ ≠ u ∧ v₂ ≠ v :=
  ⟨h.neighbors_v.ne₂, ((h.neighbors_v.adj_iff v₂).2 (.inr (.inr rfl))).ne'⟩

theorem adj_uv : Y.Adj u v := (h.neighbors_u.adj_iff v).2 (.inl rfl)

omit h in
open Classical in
/-- The neighbour in the dot product that replaces the neighbour `w` of the vertex `x` of `S`. -/
noncomputable def nbrS (a₁ a₂ b₁ b₂ : W) (u₁ u₂ v₁ v₂ : V) (i : W → U) (j : V → U) (x w : W) : U :=
  if x = a₁ ∧ w = a₂ then j u₁ else if x = a₂ ∧ w = a₁ then j u₂ else
    if x = b₁ ∧ w = b₂ then j v₁ else if x = b₂ ∧ w = b₁ then j v₂ else i w

omit h in
open Classical in
/-- The neighbour in the dot product that replaces the neighbour `w` of the vertex `y` of `Y`. -/
noncomputable def nbrY (a₁ a₂ b₁ b₂ : W) (u v u₁ v₁ : V) (i : W → U) (j : V → U) (y w : V) : U :=
  if w = u then (if y = u₁ then i a₁ else i a₂) else
    if w = v then (if y = v₁ then i b₁ else i b₂) else j w

theorem neighborSet_i (x : W) : D.neighborSet (i x) =
    nbrS a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ i j x '' S.neighborSet x := by
  have e := h.edges
  have a12 := e.adj_a.ne
  have b12 := e.adj_b.ne
  have h11 := e.ne₁₁
  have h12 := e.ne₁₂
  have h21 := e.ne₂₁
  have h22 := e.ne₂₂
  ext w
  constructor
  · intro hw
    rcases h.cover w with ⟨w, rfl⟩ | ⟨y, hy, hy', rfl⟩
    · obtain ⟨h1, h2, h3⟩ := (h.adj_i x w).1 hw
      refine ⟨w, h1, ?_⟩
      simp only [ne_eq, Sym2.eq_iff, not_or] at h2 h3
      simp only [nbrS]
      rw [ite_eq_right h2.1, ite_eq_right h2.2, ite_eq_right h3.1, ite_eq_right h3.2]
    · rcases (h.adj_ij x y hy hy').1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a₂, e.adj_a, by simp [nbrS]⟩
      · exact ⟨a₁, e.adj_a.symm, by simp [nbrS, a12, a12.symm]⟩
      · exact ⟨b₂, e.adj_b, by simp [nbrS, h11.symm, h21.symm]⟩
      · exact ⟨b₁, e.adj_b.symm, by simp [nbrS, h12.symm, h22.symm, b12, b12.symm]⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [nbrS]
    split_ifs with h1 h2 h3 h4
    · exact (h.adj_ij _ _ h.u₁_ne.1 h.u₁_ne.2).2 (.inl ⟨h1.1, rfl⟩)
    · exact (h.adj_ij _ _ h.u₂_ne.1 h.u₂_ne.2).2 (.inr (.inl ⟨h2.1, rfl⟩))
    · exact (h.adj_ij _ _ h.v₁_ne.1 h.v₁_ne.2).2 (.inr (.inr (.inl ⟨h3.1, rfl⟩)))
    · exact (h.adj_ij _ _ h.v₂_ne.1 h.v₂_ne.2).2 (.inr (.inr (.inr ⟨h4.1, rfl⟩)))
    · refine (h.adj_i _ _).2 ⟨hw, ?_, ?_⟩ <;> simp only [ne_eq, Sym2.eq_iff, not_or]
      · exact ⟨h1, h2⟩
      · exact ⟨h3, h4⟩

theorem injective_nbrS (x : W) :
    Function.Injective (nbrS a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ i j x) := by
  have e := h.edges
  have a12 := e.adj_a.ne
  have b12 := e.adj_b.ne
  have h11 := e.ne₁₁
  have h12 := e.ne₁₂
  have h21 := e.ne₂₁
  have h22 := e.ne₂₂
  have d1 := fun x => h.disjoint x _ h.u₁_ne.1 h.u₁_ne.2
  have d2 := fun x => h.disjoint x _ h.u₂_ne.1 h.u₂_ne.2
  have d3 := fun x => h.disjoint x _ h.v₁_ne.1 h.v₁_ne.2
  have d4 := fun x => h.disjoint x _ h.v₂_ne.1 h.v₂_ne.2
  intro w w' hw
  simp only [nbrS] at hw
  split_ifs at hw <;> first
    | exact h.inj_i hw
    | exact absurd hw (d1 _)
    | exact absurd hw (d2 _)
    | exact absurd hw (d3 _)
    | exact absurd hw (d4 _)
    | exact absurd hw.symm (d1 _)
    | exact absurd hw.symm (d2 _)
    | exact absurd hw.symm (d3 _)
    | exact absurd hw.symm (d4 _)
    | aesop

theorem neighborSet_j {y : V} (hy : y ≠ u) (hy' : y ≠ v) : D.neighborSet (j y) =
    nbrY a₁ a₂ b₁ b₂ u v u₁ v₁ i j y '' Y.neighborSet y := by
  have e := h.edges
  have huv := h.adj_uv.ne
  ext w
  constructor
  · intro hw
    rcases h.cover w with ⟨x, rfl⟩ | ⟨w, h1, h2, rfl⟩
    · rcases (h.adj_ij x y hy hy').1 (SimpleGraph.Adj.symm hw) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, ((h.neighbors_u.adj_iff y).2 (.inr (.inl rfl))).symm, by simp [nbrY]⟩
      · exact ⟨u, ((h.neighbors_u.adj_iff y).2 (.inr (.inr rfl))).symm, by
          simp [nbrY, h.neighbors_u.ne.symm]⟩
      · exact ⟨v, ((h.neighbors_v.adj_iff y).2 (.inr (.inl rfl))).symm, by
          simp [nbrY, huv.symm]⟩
      · exact ⟨v, ((h.neighbors_v.adj_iff y).2 (.inr (.inr rfl))).symm, by
          simp [nbrY, h.neighbors_v.ne.symm, huv.symm]⟩
    · exact ⟨w, (h.adj_j y w hy hy' h1 h2).1 hw, by simp [nbrY, h1, h2]⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [nbrY]
    refine SimpleGraph.Adj.symm ?_
    split_ifs with h1 h2 h3 h4
    · exact (h.adj_ij _ _ hy hy').2 (.inl ⟨rfl, h2⟩)
    · subst h1
      have := (h.neighbors_u.adj_iff y).1 (SimpleGraph.Adj.symm hw)
      exact (h.adj_ij _ _ hy hy').2 (.inr (.inl
        ⟨rfl, (this.resolve_left hy').resolve_left h2⟩))
    · exact (h.adj_ij _ _ hy hy').2 (.inr (.inr (.inl ⟨rfl, h4⟩)))
    · subst h3
      have := (h.neighbors_v.adj_iff y).1 (SimpleGraph.Adj.symm hw)
      exact (h.adj_ij _ _ hy hy').2 (.inr (.inr (.inr
        ⟨rfl, (this.resolve_left hy).resolve_left h4⟩)))
    · exact ((h.adj_j y w hy hy' h1 h3).2 hw).symm

theorem injective_nbrY (y : V) : Function.Injective (nbrY a₁ a₂ b₁ b₂ u v u₁ v₁ i j y) := by
  have e := h.edges
  intro w w' hw
  simp only [nbrY] at hw
  split_ifs at hw with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 <;> first
    | exact h1.trans h3.symm
    | exact absurd (h.inj_i hw) e.ne₁₁
    | exact absurd (h.inj_i hw) e.ne₁₂
    | exact absurd (h.inj_i hw) e.ne₂₁
    | exact absurd (h.inj_i hw) e.ne₂₂
    | exact absurd (h.inj_i hw).symm e.ne₁₁
    | exact absurd (h.inj_i hw).symm e.ne₁₂
    | exact absurd (h.inj_i hw).symm e.ne₂₁
    | exact absurd (h.inj_i hw).symm e.ne₂₂
    | exact absurd hw (h.disjoint _ _ ‹_› ‹_›)
    | exact absurd hw.symm (h.disjoint _ _ ‹_› ‹_›)
    | exact h.inj_j _ _ ‹_› ‹_› ‹_› ‹_› hw
    | aesop

/-- Dot products of cubic graphs are cubic. -/
theorem isCubic (hS : IsCubic S) (hY : IsCubic Y) : IsCubic D := fun w => by
  rcases h.cover w with ⟨x, rfl⟩ | ⟨y, hy, hy', rfl⟩
  · rw [h.neighborSet_i x, Set.ncard_image_of_injective _ (h.injective_nbrS x), hS]
  · rw [h.neighborSet_j hy hy', Set.ncard_image_of_injective _ (h.injective_nbrY y), hY]

theorem finite [Finite V] [Finite W] : Finite U :=
  Finite.of_surjective (Sum.elim i j) fun w => by
    rcases h.cover w with ⟨x, rfl⟩ | ⟨y, -, -, rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩

end Neighbours

/-! ### Tait colourings -/

/-- Four colours such that each colour occurs an even number of times are equal in pairs. -/
private theorem colors_of_even : ∀ α₁ α₂ β₁ β₂ : Fin 3,
    (∀ k : Fin 3, Even (Finset.univ.filter fun m : Fin 4 => ![α₁, α₂, β₁, β₂] m = k).card) →
      α₁ = α₂ ∧ β₁ = β₂ ∨
        α₁ ≠ α₂ ∧ β₁ ≠ β₂ ∧ ∃ γ, γ ≠ α₁ ∧ γ ≠ α₂ ∧ γ ≠ β₁ ∧ γ ≠ β₂ := by
  decide

/-- A function with different values at three points is injective on these points. -/
private theorem eq_of_three {α β : Type*} {f : α → β} {x y z : α} (hxy : f x ≠ f y)
    (hxz : f x ≠ f z) (hyz : f y ≠ f z) {w w' : α} (hw : w = x ∨ w = y ∨ w = z)
    (hw' : w' = x ∨ w' = y ∨ w' = z) (h : f w = f w') : w = w' := by
  rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;> first
    | rfl
    | exact absurd h (by assumption)
    | exact absurd h.symm (by assumption)

variable (h : IsDotProduct S a₁ a₂ b₁ b₂ Y u v u₁ u₂ v₁ v₂ D i j)

include h

/-- In a Tait colouring of a dot product each colour occurs an even number of times among the four
edges between the two sides. -/
theorem even_card_filter [Finite V] [Finite W] (hS : IsCubic S) (hY : IsCubic Y)
    {c : U → U → Fin 3} (hc : IsTaitColoring D c) (k : Fin 3) :
    Even (Finset.univ.filter fun m : Fin 4 => ![c (i a₁) (j u₁), c (i a₂) (j u₂), c (i b₁) (j v₁),
      c (i b₂) (j v₂)] m = k).card := by
  have e := h.edges
  have := h.finite
  have h1 := hc.parity (h.isCubic hS hY) (Set.range i) k
  let f : Fin 4 → U := ![i a₁, i a₂, i b₁, i b₂]
  have hf : Function.Injective f := by
    intro m m' hm
    have a12 := e.adj_a.ne
    have b12 := e.adj_b.ne
    have h11 := e.ne₁₁
    have h12 := e.ne₁₂
    have h21 := e.ne₂₁
    have h22 := e.ne₂₂
    fin_cases m <;> fin_cases m' <;> first
      | rfl
      | exact absurd (h.inj_i hm) (by assumption)
      | exact absurd (h.inj_i hm).symm (by assumption)
  have h2 : {w | w ∈ Set.range i ∧ ∃ y, y ∉ Set.range i ∧ D.Adj w y ∧ c w y = k} =
      f '' {m | ![c (i a₁) (j u₁), c (i a₂) (j u₂), c (i b₁) (j v₁), c (i b₂) (j v₂)] m = k} := by
    ext w
    constructor
    · rintro ⟨⟨x, rfl⟩, y, hy, h3, h4⟩
      rcases h.cover y with ⟨x', rfl⟩ | ⟨y, h5, h6, rfl⟩
      · exact absurd ⟨x', rfl⟩ hy
      · rcases (h.adj_ij x y h5 h6).1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, h4, rfl⟩
        · exact ⟨1, h4, rfl⟩
        · exact ⟨2, h4, rfl⟩
        · exact ⟨3, h4, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      have key : ∀ y, y ≠ u ∧ y ≠ v → j y ∉ Set.range i := by
        rintro y hy ⟨x, hx⟩
        exact h.disjoint x y hy.1 hy.2 hx
      fin_cases m
      · exact ⟨⟨a₁, rfl⟩, _, key _ h.u₁_ne,
          (h.adj_ij _ _ h.u₁_ne.1 h.u₁_ne.2).2 (.inl ⟨rfl, rfl⟩), hm⟩
      · exact ⟨⟨a₂, rfl⟩, _, key _ h.u₂_ne,
          (h.adj_ij _ _ h.u₂_ne.1 h.u₂_ne.2).2 (.inr (.inl ⟨rfl, rfl⟩)), hm⟩
      · exact ⟨⟨b₁, rfl⟩, _, key _ h.v₁_ne,
          (h.adj_ij _ _ h.v₁_ne.1 h.v₁_ne.2).2 (.inr (.inr (.inl ⟨rfl, rfl⟩))), hm⟩
      · exact ⟨⟨b₂, rfl⟩, _, key _ h.v₂_ne,
          (h.adj_ij _ _ h.v₂_ne.1 h.v₂_ne.2).2 (.inr (.inr (.inr ⟨rfl, rfl⟩))), hm⟩
  rw [h2, Set.ncard_image_of_injective _ hf, ← Set.image_univ,
    Set.ncard_image_of_injective _ h.inj_i, Set.ncard_univ] at h1
  have h3 := Nat.even_iff.1 hS.even_card
  rw [Nat.ModEq, h3] at h1
  refine Nat.even_iff.2 (Eq.trans ?_ h1)
  rw [← Set.ncard_coe_finset]
  congr 2
  ext m
  simp

/-- **Isaacs' theorem** (R. Isaacs; G. M. Adelson-Velskii and V. K. Titov). If a dot product of two
finite cubic graphs has a Tait colouring, then one of the two graphs has a Tait colouring. -/
theorem edgeColorable_or [Finite V] [Finite W] (hS : IsCubic S) (hY : IsCubic Y)
    (hD : D.EdgeColorable 3) : S.EdgeColorable 3 ∨ Y.EdgeColorable 3 := by
  classical
  obtain ⟨c, hc⟩ := edgeColorable_three_iff.1 hD
  have e := h.edges
  have a12 := e.adj_a.ne
  have b12 := e.adj_b.ne
  have h11 := e.ne₁₁
  have h12 := e.ne₁₂
  have h21 := e.ne₂₁
  have h22 := e.ne₂₂
  rcases colors_of_even _ _ _ _ (h.even_card_filter hS hY hc) with ⟨h1, h2⟩ | ⟨h1, h2, γ, g1, g2,
    g3, g4⟩
  · -- the deleted edges of `S` get the colours of the edges that replace them
    left
    let d : W → W → Fin 3 := fun x w =>
      if x = a₁ ∧ w = a₂ ∨ x = a₂ ∧ w = a₁ then c (i a₁) (j u₁) else
        if x = b₁ ∧ w = b₂ ∨ x = b₂ ∧ w = b₁ then c (i b₁) (j v₁) else c (i x) (i w)
    have hd : ∀ x w, d x w = c (i x) (nbrS a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ i j x w) := by
      intro x w
      simp only [d, nbrS]
      split_ifs <;> aesop
    refine edgeColorable_three_iff.2 ⟨d, fun x w => ?_, fun x w w' hw hw' he => ?_⟩
    · simp only [d, hc.1 (i x) (i w)]
      congr 1
      · exact propext ⟨by tauto, by tauto⟩
      · congr 1
        exact propext ⟨by tauto, by tauto⟩
    · rw [hd, hd] at he
      have key : ∀ w ∈ S.neighborSet x,
          D.Adj (i x) (nbrS a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ i j x w) := fun w hw => by
        have h3 : _ ∈ nbrS a₁ a₂ b₁ b₂ u₁ u₂ v₁ v₂ i j x '' S.neighborSet x := ⟨w, hw, rfl⟩
        rwa [← h.neighborSet_i] at h3
      exact h.injective_nbrS x (hc.2 _ _ _ (key w hw) (key w' hw') he)
  · -- the edge `uv` gets the third colour
    right
    have huv := h.adj_uv.ne
    let d : V → V → Fin 3 := fun y w =>
      if y = u then (if w = v then γ else if w = u₁ then c (i a₁) (j u₁) else c (i a₂) (j u₂)) else
      if y = v then (if w = u then γ else if w = v₁ then c (i b₁) (j v₁) else c (i b₂) (j v₂)) else
      if w = u then (if y = u₁ then c (i a₁) (j u₁) else c (i a₂) (j u₂)) else
      if w = v then (if y = v₁ then c (i b₁) (j v₁) else c (i b₂) (j v₂)) else c (j y) (j w)
    have hd : ∀ y w, y ≠ u → y ≠ v → Y.Adj y w →
        d y w = c (j y) (nbrY a₁ a₂ b₁ b₂ u v u₁ v₁ i j y w) := by
      intro y w hy hy' hw
      simp only [d, nbrY, hy, hy', ite_false]
      split_ifs with h3 h4 h5 h6
      · rw [h4, hc.1]
      · subst h3
        have := (h.neighbors_u.adj_iff y).1 (SimpleGraph.Adj.symm hw)
        rw [(this.resolve_left hy').resolve_left h4, hc.1]
      · rw [h6, hc.1]
      · subst h5
        have := (h.neighbors_v.adj_iff y).1 (SimpleGraph.Adj.symm hw)
        rw [(this.resolve_left hy).resolve_left h6, hc.1]
      · rfl
    refine edgeColorable_three_iff.2 ⟨d, fun y w => ?_, fun y w w' hw hw' he => ?_⟩
    · simp only [d]
      by_cases y1 : y = u <;> by_cases y2 : y = v <;> by_cases w1 : w = u <;>
        by_cases w2 : w = v <;> simp_all [hc.1 (j y) (j w)]
    · by_cases y1 : y = u
      · subst y1
        have n1 := h.neighbors_u.ne₁
        have n2 := h.neighbors_u.ne₂
        have n3 := h.neighbors_u.ne
        have d1 : d y v = γ := by simp [d]
        have d2 : d y u₁ = c (i a₁) (j u₁) := by simp [d, n1]
        have d3 : d y u₂ = c (i a₂) (j u₂) := by simp [d, n2, n3.symm]
        exact eq_of_three (f := d y) (d1 ▸ d2 ▸ g1) (d1 ▸ d3 ▸ g2) (d2 ▸ d3 ▸ h1)
          ((h.neighbors_u.adj_iff w).1 hw) ((h.neighbors_u.adj_iff w').1 hw') he
      · by_cases y2 : y = v
        · subst y2
          have n1 := h.neighbors_v.ne₁
          have n2 := h.neighbors_v.ne₂
          have n3 := h.neighbors_v.ne
          have d1 : d y u = γ := by simp [d, huv.symm]
          have d2 : d y v₁ = c (i b₁) (j v₁) := by simp [d, n1, huv.symm]
          have d3 : d y v₂ = c (i b₂) (j v₂) := by simp [d, n2, n3.symm, huv.symm]
          exact eq_of_three (f := d y) (d1 ▸ d2 ▸ g3) (d1 ▸ d3 ▸ g4) (d2 ▸ d3 ▸ h2)
            ((h.neighbors_v.adj_iff w).1 hw) ((h.neighbors_v.adj_iff w').1 hw') he
        · rw [hd y w y1 y2 hw, hd y w' y1 y2 hw'] at he
          have key : ∀ w ∈ Y.neighborSet y,
              D.Adj (j y) (nbrY a₁ a₂ b₁ b₂ u v u₁ v₁ i j y w) := fun w hw => by
            have h3 : _ ∈ nbrY a₁ a₂ b₁ b₂ u v u₁ v₁ i j y '' Y.neighborSet y := ⟨w, hw, rfl⟩
            rwa [← h.neighborSet_j y1 y2] at h3
          exact h.injective_nbrY y (hc.2 _ _ _ (key w hw) (key w' hw') he)

/-- **Isaacs' theorem**, second form: a dot product of two finite cubic graphs without Tait
colouring has no Tait colouring. -/
theorem not_edgeColorable [Finite V] [Finite W] (hS : IsCubic S) (hY : IsCubic Y)
    (hS' : ¬ S.EdgeColorable 3) (hY' : ¬ Y.EdgeColorable 3) : ¬ D.EdgeColorable 3 :=
  fun hD => (h.edgeColorable_or hS hY hD).elim hS' hY'

end IsDotProduct

end TopComb.GrunbaumColoring
