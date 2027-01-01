module

public import TopComb.GrunbaumColoring.DotProducts

/-!
# Successive dot products and contractions

* `TopComb.GrunbaumColoring.dotProduct`: a dot product of two graphs on a disjoint union.
* `TopComb.GrunbaumColoring.MarkedGraph`: a finite cubic graph with two edges with no common end.
* `TopComb.GrunbaumColoring.MarkedGraph.pinched`: the graph that is obtained by subdividing the two
  edges and identifying the two additional vertices.
* `TopComb.GrunbaumColoring.IsSimpleContraction`: the contraction of disjoint edges of a graph, if
  the result is a simple graph.
* `TopComb.GrunbaumColoring.IsIteratedDotProduct`: the graphs that are obtained by successive dot
  products.
* `TopComb.GrunbaumColoring.IsIteratedDotProduct.not_edgeColorable`: if none of the graphs has a
  Tait colouring, then the iterated dot product has none.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 2.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

universe u

variable {V W : Type u}

/-! ### The dot product as a graph on a disjoint union -/

/-- The dot product of `S` and `Y` on the disjoint union of the vertices of `S` and of
`Y - {u, v}`. -/
def dotProduct (S : SimpleGraph W) (a₁ a₂ b₁ b₂ : W) (Y : SimpleGraph V) (u v u₁ u₂ v₁ v₂ : V) :
    SimpleGraph (W ⊕ {y : V // y ≠ u ∧ y ≠ v}) where
  Adj
    | .inl x, .inl x' => S.Adj x x' ∧ s(x, x') ≠ s(a₁, a₂) ∧ s(x, x') ≠ s(b₁, b₂)
    | .inr y, .inr y' => Y.Adj y y'
    | .inl x, .inr y =>
      x = a₁ ∧ y.1 = u₁ ∨ x = a₂ ∧ y.1 = u₂ ∨ x = b₁ ∧ y.1 = v₁ ∨ x = b₂ ∧ y.1 = v₂
    | .inr y, .inl x =>
      x = a₁ ∧ y.1 = u₁ ∨ x = a₂ ∧ y.1 = u₂ ∨ x = b₁ ∧ y.1 = v₁ ∨ x = b₂ ∧ y.1 = v₂
  symm := ⟨by
    rintro (x | y) (x' | y') h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, by rw [Sym2.eq_swap]; exact h.2.2⟩
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (x | y) h
    · exact S.irrefl h.1
    · exact Y.irrefl h⟩

/-- The copy of a vertex of `Y - {u, v}` in `dotProduct`; at `u` and `v` the value is `.inl x₀`. -/
def dotInr [DecidableEq V] (u v : V) (x₀ : W) (y : V) : W ⊕ {y : V // y ≠ u ∧ y ≠ v} :=
  if h : y ≠ u ∧ y ≠ v then .inr ⟨y, h⟩ else .inl x₀

theorem dotInr_of_ne [DecidableEq V] {u v : V} (x₀ : W) {y : V} (h : y ≠ u ∧ y ≠ v) :
    dotInr u v x₀ y = .inr ⟨y, h⟩ := dite_eq_left h

theorem isDotProduct_dotProduct [DecidableEq V] {S : SimpleGraph W} {a₁ a₂ b₁ b₂ : W}
    {Y : SimpleGraph V} {u v u₁ u₂ v₁ v₂ : V} (hS : IsDisjointEdgePair S a₁ a₂ b₁ b₂)
    (hu : HasNeighbors Y u v u₁ u₂) (hv : HasNeighbors Y v u v₁ v₂) (x₀ : W) :
    IsDotProduct S a₁ a₂ b₁ b₂ Y u v u₁ u₂ v₁ v₂ (dotProduct S a₁ a₂ b₁ b₂ Y u v u₁ u₂ v₁ v₂)
      .inl (dotInr u v x₀) where
  edges := hS
  neighbors_u := hu
  neighbors_v := hv
  inj_i := Sum.inl_injective
  inj_j y y' h1 h2 h3 h4 h := by
    rw [dotInr_of_ne _ ⟨h1, h2⟩, dotInr_of_ne _ ⟨h3, h4⟩] at h
    exact congrArg Subtype.val (Sum.inr_injective h)
  disjoint x y h1 h2 := by
    rw [dotInr_of_ne _ ⟨h1, h2⟩]
    exact Sum.inl_ne_inr
  cover := by
    rintro (x | ⟨y, h1, h2⟩)
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, h1, h2, dotInr_of_ne _ ⟨h1, h2⟩⟩
  adj_i _ _ := Iff.rfl
  adj_j y y' h1 h2 h3 h4 := by
    rw [dotInr_of_ne _ ⟨h1, h2⟩, dotInr_of_ne _ ⟨h3, h4⟩]
    exact Iff.rfl
  adj_ij x y h1 h2 := by
    rw [dotInr_of_ne _ ⟨h1, h2⟩]
    exact Iff.rfl

/-! ### Cubic graphs with two marked edges -/

/-- A finite cubic graph with two edges `a₁a₂` and `b₁b₂` that have no common end. -/
structure MarkedGraph where
  /-- The vertices. -/
  Vertex : Type u
  /-- The number of vertices is finite. -/
  finite : Finite Vertex
  /-- The graph. -/
  graph : SimpleGraph Vertex
  /-- The graph is cubic. -/
  isCubic : IsCubic graph
  /-- An end of the first edge. -/
  a₁ : Vertex
  /-- The other end of the first edge. -/
  a₂ : Vertex
  /-- An end of the second edge. -/
  b₁ : Vertex
  /-- The other end of the second edge. -/
  b₂ : Vertex
  /-- The two edges have no common end. -/
  edges : IsDisjointEdgePair graph a₁ a₂ b₁ b₂

attribute [instance] MarkedGraph.finite

/-- The graph `S'` that is obtained from `S` by subdividing the two marked edges and identifying the
two additional vertices to a vertex `none`. -/
def MarkedGraph.pinched (S : MarkedGraph.{u}) : SimpleGraph (Option S.Vertex) where
  Adj
    | some x, some x' =>
      S.graph.Adj x x' ∧ s(x, x') ≠ s(S.a₁, S.a₂) ∧ s(x, x') ≠ s(S.b₁, S.b₂)
    | none, some x => x = S.a₁ ∨ x = S.a₂ ∨ x = S.b₁ ∨ x = S.b₂
    | some x, none => x = S.a₁ ∨ x = S.a₂ ∨ x = S.b₁ ∨ x = S.b₂
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | x') h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact S.graph.irrefl h.1⟩

/-! ### Contractions -/

/-- The pairs `x i`, `y i` are the ends of pairwise disjoint edges of `Y`. -/
structure IsDisjointEdgeFamily {k : ℕ} (Y : SimpleGraph V) (x y : Fin k → V) : Prop where
  /-- The edges. -/
  adj : ∀ i, Y.Adj (x i) (y i)
  /-- The edges are disjoint. -/
  ne_xx : ∀ i i', i ≠ i' → x i ≠ x i'
  /-- The edges are disjoint. -/
  ne_xy : ∀ i i', i ≠ i' → x i ≠ y i'
  /-- The edges are disjoint. -/
  ne_yy : ∀ i i', i ≠ i' → y i ≠ y i'

/-- The graph `Y'` is obtained from `Y` by **contracting the edges** `x i y i`, where `π` maps the
vertices of `Y` to the vertices of `Y'`, and `Y'` is **simple**: no two edges of `Y` become parallel
edges. -/
structure IsSimpleContraction {k : ℕ} {V' : Type u} (Y : SimpleGraph V) (x y : Fin k → V)
    (Y' : SimpleGraph V') (π : V → V') : Prop where
  /-- Each vertex of `Y'` comes from a vertex of `Y`. -/
  surjective : Function.Surjective π
  /-- The two ends of each edge `x i y i`, and no other vertices, are identified. -/
  eq_iff : ∀ a b, π a = π b ↔ a = b ∨ ∃ i, a = x i ∧ b = y i ∨ a = y i ∧ b = x i
  /-- The edges of `Y'` are the images of the edges of `Y`. -/
  adj_iff : ∀ s t, Y'.Adj s t ↔ s ≠ t ∧ ∃ a b, Y.Adj a b ∧ π a = s ∧ π b = t
  /-- Different edges of `Y` have different images. -/
  simple : ∀ a b a' b', Y.Adj a b → Y.Adj a' b' → π a ≠ π b → π a = π a' → π b = π b' →
    a = a' ∧ b = b'

namespace IsSimpleContraction

variable {k : ℕ} {V' : Type u} {Y : SimpleGraph V} {x y : Fin k → V} {Y' : SimpleGraph V'}
  {π : V → V'}

/-- An edge of the contraction that starts at the image of `a` comes from an edge at `a` if and only
if its other end is the image of a neighbour of `a`. -/
theorem mem_image_iff (h : IsSimpleContraction Y x y Y' π) {a b c : V} (hab : Y.Adj a b)
    (hne : π a ≠ π b) (hc : π a = π c) : π b ∈ π '' Y.neighborSet c ↔ a = c := by
  constructor
  · rintro ⟨d, hd, hbd⟩
    exact (h.simple a b c d hab hd hne hc hbd.symm).1
  · rintro rfl
    exact ⟨b, hab, rfl⟩

/-- Without edges to contract, the map `π` is an isomorphism. -/
theorem iso_of_isEmpty {x y : Fin 0 → V} (h : IsSimpleContraction Y x y Y' π) :
    Nonempty (Y' ≃g Y) := by
  have h1 : Function.Injective π := fun a b hab =>
    ((h.eq_iff a b).1 hab).resolve_right fun ⟨i, _⟩ => i.elim0
  refine ⟨(⟨Equiv.ofBijective π ⟨h1, h.surjective⟩, fun {a b} => ?_⟩ : Y ≃g Y').symm⟩
  change Y'.Adj (π a) (π b) ↔ _
  rw [h.adj_iff]
  constructor
  · rintro ⟨-, a', b', hab, ha, hb⟩
    rwa [← h1 ha, ← h1 hb]
  · exact fun hab => ⟨fun h2 => hab.ne (h1 h2), a, b, hab, rfl, rfl⟩

end IsSimpleContraction

/-! ### Successive dot products -/

/-- The graph `D` is obtained from `Y` by **`k` successive dot products** with `S 0, …, S (k - 1)`:
the first dot product deletes the ends of the edge `x 0 y 0` of `Y` and the two marked edges of
`S 0`, the second one deletes the ends of the edge `x 1 y 1` of the resulting graph and the marked
edges of `S 1`, and so on. -/
inductive IsIteratedDotProduct : {k : ℕ} → {V : Type u} → SimpleGraph V → (Fin k → V) →
    (Fin k → V) → (Fin k → MarkedGraph.{u}) → {U : Type u} → SimpleGraph U → Prop
  /-- Without dot products the graph does not change. -/
  | zero {V : Type u} (Y : SimpleGraph V) (x y : Fin 0 → V) (S : Fin 0 → MarkedGraph.{u}) :
      IsIteratedDotProduct Y x y S Y
  /-- A dot product with the first graph is followed by `k` further dot products. -/
  | succ {k : ℕ} {V : Type u} {Y : SimpleGraph V} {x y : Fin (k + 1) → V}
      {S : Fin (k + 1) → MarkedGraph.{u}} {u₁ u₂ v₁ v₂ : V} {V₁ : Type u} {Y₁ : SimpleGraph V₁}
      {i : (S 0).Vertex → V₁} {j : V → V₁} {U : Type u} {D : SimpleGraph U}
      (first : IsDotProduct (S 0).graph (S 0).a₁ (S 0).a₂ (S 0).b₁ (S 0).b₂ Y (x 0) (y 0)
        u₁ u₂ v₁ v₂ Y₁ i j)
      (rest : IsIteratedDotProduct Y₁ (fun m : Fin k => j (x m.succ)) (fun m => j (y m.succ))
        (fun m => S m.succ) D) :
      IsIteratedDotProduct Y x y S D

namespace IsIteratedDotProduct

variable {k : ℕ} {Y : SimpleGraph V} {x y : Fin k → V} {S : Fin k → MarkedGraph.{u}} {U : Type u}
  {D : SimpleGraph U}

/-- Successive dot products of finite cubic graphs are finite and cubic. -/
theorem finite_and_isCubic (h : IsIteratedDotProduct Y x y S D) :
    Finite V → IsCubic Y → Finite U ∧ IsCubic D := by
  induction h with
  | zero => exact fun h1 h2 => ⟨h1, h2⟩
  | @succ _ _ _ _ _ S _ _ _ _ _ _ _ _ _ _ first _ ih =>
    exact fun _ h2 => ih first.finite (first.isCubic (S 0).isCubic h2)

/-- **Isaacs' theorem for successive dot products.** If none of the cubic graphs `Y` and `S i` has a
Tait colouring, then no graph that is obtained by successive dot products has one. -/
theorem not_edgeColorable (h : IsIteratedDotProduct Y x y S D) :
    Finite V → IsCubic Y → ¬ Y.EdgeColorable 3 → (∀ i, ¬ (S i).graph.EdgeColorable 3) →
      ¬ D.EdgeColorable 3 := by
  induction h with
  | zero => exact fun _ _ h1 _ => h1
  | @succ _ _ _ _ _ S _ _ _ _ _ _ _ _ _ _ first _ ih =>
    exact fun _ h1 h2 h3 => ih first.finite (first.isCubic (S 0).isCubic h1)
      (first.not_edgeColorable (S 0).isCubic h1 (h3 0) h2) fun i => h3 i.succ

end IsIteratedDotProduct

end TopComb.GrunbaumColoring
