module

public import TopComb.GrunbaumColoring.DotProductGraphs
public import TopComb.GrunbaumColoring.VertexJoins

/-!
# The contraction of a dot product

Let the graph `Y'` be obtained from `Y` by contracting disjoint edges, and let `D` be a dot product
of a graph `S` and `Y` at the first of these edges. Contracting the remaining edges in `D` gives the
join of `Y'` and the pinched graph of `S` at the vertices of degree four.

* `TopComb.GrunbaumColoring.IsSimpleContraction.ncard_neighborSet`: the vertices of the contraction
  that come from contracted edges of a cubic graph have degree four.
* `TopComb.GrunbaumColoring.IsStepMap`: the map from the dot product to the join.
* `TopComb.GrunbaumColoring.IsStepMap.isSimpleContraction`: this map is a contraction.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 2.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

universe u

variable {V V' : Type u}

/-! ### The neighbours of a contracted edge -/

namespace IsSimpleContraction

variable {k : ℕ} {Y : SimpleGraph V} {x y : Fin k → V} {Y' : SimpleGraph V'} {π : V → V'}

/-- The two vertices with the same image as `x i`. -/
theorem eq_image_x_iff (h : IsSimpleContraction Y x y Y' π) (hxy : IsDisjointEdgeFamily Y x y)
    (i : Fin k) (w : V) : π w = π (x i) ↔ w = x i ∨ w = y i := by
  rw [h.eq_iff]
  constructor
  · rintro (rfl | ⟨i', ⟨-, h1⟩ | ⟨rfl, h1⟩⟩)
    · exact .inl rfl
    · by_cases h2 : i = i'
      · subst h2
        exact absurd h1 (hxy.adj i).ne
      · exact absurd h1 (hxy.ne_xy _ _ h2)
    · by_cases h2 : i = i'
      · subst h2
        exact .inr rfl
      · exact absurd h1 (hxy.ne_xx _ _ h2)
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨i, .inr ⟨rfl, rfl⟩⟩

section Partner

variable (h : IsSimpleContraction Y x y Y' π) {a b : V} (hab : Y.Adj a b)
  (hπ : ∀ w, π w = π a ↔ w = a ∨ w = b)

include h hab hπ

theorem ncard_image_sdiff (hY : IsCubic Y) :
    (π '' (Y.neighborSet a \ {b})).ncard = 2 := by
  have h1 : Set.InjOn π (Y.neighborSet a \ {b}) := by
    rintro w ⟨hw, hwb⟩ w' ⟨hw', -⟩ he
    refine (h.simple a w a w' hw hw' (fun h2 => ?_) rfl he).2
    rcases (hπ w).1 h2.symm with rfl | rfl
    · exact Y.irrefl hw
    · exact hwb rfl
  rw [h1.ncard_image, Set.ncard_sdiff_singleton_of_mem hab, hY]

theorem neighborSet_eq : Y'.neighborSet (π a) =
    π '' (Y.neighborSet a \ {b}) ∪ π '' (Y.neighborSet b \ {a}) := by
  have hb : π b = π a := (hπ b).2 (.inr rfl)
  ext t
  rw [SimpleGraph.mem_neighborSet, h.adj_iff]
  constructor
  · rintro ⟨h1, c, d, hcd, hc, rfl⟩
    rcases (hπ c).1 hc with rfl | rfl
    · refine .inl ⟨d, ⟨hcd, ?_⟩, rfl⟩
      rintro rfl
      exact h1 hb.symm
    · refine .inr ⟨d, ⟨hcd, ?_⟩, rfl⟩
      rintro rfl
      exact h1 rfl
  · rintro (⟨d, ⟨hd, hdb⟩, rfl⟩ | ⟨d, ⟨hd, hda⟩, rfl⟩)
    · refine ⟨fun h1 => ?_, a, d, hd, rfl, rfl⟩
      rcases (hπ d).1 h1.symm with rfl | rfl
      · exact Y.irrefl hd
      · exact hdb rfl
    · refine ⟨fun h1 => ?_, b, d, hd, hb, rfl⟩
      rcases (hπ d).1 h1.symm with rfl | rfl
      · exact hda rfl
      · exact Y.irrefl hd

theorem inter_eq : Y'.neighborSet (π a) ∩ π '' Y.neighborSet a =
    π '' (Y.neighborSet a \ {b}) := by
  rw [h.neighborSet_eq hab hπ]
  ext t
  constructor
  · rintro ⟨h1 | ⟨d, ⟨hd, hda⟩, rfl⟩, h2⟩
    · exact h1
    · have h3 : π b ≠ π d := fun h4 => by
        rcases (hπ d).1 (h4.symm.trans ((hπ b).2 (.inr rfl))) with rfl | rfl
        · exact hda rfl
        · exact Y.irrefl hd
      exact absurd ((h.mem_image_iff hd h3 ((hπ b).2 (.inr rfl))).1 h2) hab.ne'
  · rintro ⟨d, ⟨hd, hdb⟩, rfl⟩
    exact ⟨.inl ⟨d, ⟨hd, hdb⟩, rfl⟩, d, hd, rfl⟩

theorem ncard_neighborSet [Finite V] (hY : IsCubic Y) : (Y'.neighborSet (π a)).ncard = 4 := by
  have hb : π b = π a := (hπ b).2 (.inr rfl)
  have h1 := h.ncard_image_sdiff hab hπ hY
  have h2 := h.ncard_image_sdiff hab.symm (fun w => by rw [hb, hπ, or_comm]) hY
  rw [h.neighborSet_eq hab hπ, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), h1, h2]
  rw [Set.disjoint_left]
  rintro _ ⟨d, ⟨hd, hdb⟩, rfl⟩ ⟨d', ⟨hd', -⟩, he⟩
  refine hab.ne (h.simple a d b d' hd hd' (fun h3 => ?_) hb.symm he.symm).1
  rcases (hπ d).1 h3.symm with rfl | rfl
  · exact Y.irrefl hd
  · exact hdb rfl

end Partner

end IsSimpleContraction

namespace MarkedGraph

variable (S : MarkedGraph.{u})

/-- The neighbours of the additional vertex of the pinched graph. -/
theorem neighborSet_pinched :
    S.pinched.neighborSet none = {some S.a₁, some S.a₂, some S.b₁, some S.b₂} := by
  ext (_ | w)
  · simp [pinched]
  · simp [pinched]

theorem ncard_neighborSet_pinched : (S.pinched.neighborSet none).ncard = 4 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S.edges
  rw [neighborSet_pinched]
  have : ({some S.a₁, some S.a₂, some S.b₁, some S.b₂} : Set (Option S.Vertex)) =
      (({some S.a₁, some S.a₂, some S.b₁, some S.b₂} : Finset (Option S.Vertex)) :
        Set (Option S.Vertex)) := by simp
  rw [this, Set.ncard_coe_finset]
  simp [h1.ne, h2.ne, h3, h4, h5, h6]

theorem ncard_neighborSet_pinched_inter :
    (S.pinched.neighborSet none ∩ {some S.a₁, some S.a₂}).ncard = 2 := by
  rw [Set.inter_eq_right.2, Set.ncard_pair fun h => S.edges.adj_a.ne (Option.some_injective _ h)]
  rw [neighborSet_pinched]
  rintro _ (rfl | rfl) <;> simp

end MarkedGraph

/-! ### The contraction of a dot product -/

section Step

variable {k : ℕ} {Y : SimpleGraph V} {x y : Fin (k + 1) → V} {Y' : SimpleGraph V'} {π : V → V'}
  {S : MarkedGraph.{u}} {u₁ u₂ v₁ v₂ : V} {U U' : Type u} {D : SimpleGraph U}
  {i : S.Vertex → U} {j : V → U} {p : V' → Option S.Vertex} {q : Option S.Vertex → V'}
  {D' : SimpleGraph U'} {i' : V' → U'} {j' : Option S.Vertex → U'} {π₁ : U → U'}

/-- The vertices of a dot product are mapped to the vertices of the join of the contraction of `Y`
and the pinched graph of `S`. -/
structure IsStepMap (Y : SimpleGraph V) (x y : Fin (k + 1) → V) (Y' : SimpleGraph V') (π : V → V')
    (S : MarkedGraph.{u}) (u₁ u₂ v₁ v₂ : V) (D : SimpleGraph U) (i : S.Vertex → U) (j : V → U)
    (p : V' → Option S.Vertex) (q : Option S.Vertex → V') (D' : SimpleGraph U') (i' : V' → U')
    (j' : Option S.Vertex → U') (π₁ : U → U') : Prop where
  /-- The edges to be contracted are disjoint. -/
  edges : IsDisjointEdgeFamily Y x y
  /-- The contraction of `Y`. -/
  contraction : IsSimpleContraction Y x y Y' π
  /-- The dot product at the first edge. -/
  dot : IsDotProduct S.graph S.a₁ S.a₂ S.b₁ S.b₂ Y (x 0) (y 0) u₁ u₂ v₁ v₂ D i j
  /-- The join of the contraction and the pinched graph. -/
  join : IsVertexJoin Y' (π (x 0)) S.pinched none p q D' i' j'
  /-- The bijection between the neighbours. -/
  map_u₁ : p (π u₁) = some S.a₁
  /-- The bijection between the neighbours. -/
  map_u₂ : p (π u₂) = some S.a₂
  /-- The bijection between the neighbours. -/
  map_v₁ : p (π v₁) = some S.b₁
  /-- The bijection between the neighbours. -/
  map_v₂ : p (π v₂) = some S.b₂
  /-- The map on the vertices of `S`. -/
  map_i : ∀ w, π₁ (i w) = j' (some w)
  /-- The map on the other vertices of `Y`. -/
  map_j : ∀ v, v ≠ x 0 → v ≠ y 0 → π₁ (j v) = i' (π v)

namespace IsStepMap

variable (h : IsStepMap Y x y Y' π S u₁ u₂ v₁ v₂ D i j p q D' i' j' π₁)

include h

theorem image_ne {v : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) : π v ≠ π (x 0) := fun h3 =>
  ((h.contraction.eq_image_x_iff h.edges 0 v).1 h3).elim h1 h2

theorem image_y : π (y 0) = π (x 0) :=
  (h.contraction.eq_image_x_iff h.edges 0 _).2 (.inr rfl)

theorem ne_of_image_ne {v : V} (h1 : π v ≠ π (x 0)) : v ≠ x 0 ∧ v ≠ y 0 :=
  ⟨fun h2 => h1 (h2 ▸ rfl), fun h2 => h1 (h2 ▸ h.image_y)⟩

/-- An edge between the two parts of the dot product. -/
theorem of_adj_ij {w : S.Vertex} {v : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) (hwv : D.Adj (i w) (j v)) :
    Y'.Adj (π (x 0)) (π v) ∧ p (π v) = some w := by
  have hx : ∀ {v}, v ≠ x 0 → v ≠ y 0 → Y.Adj (x 0) v → Y'.Adj (π (x 0)) (π v) := fun h1 h2 h3 =>
    (h.contraction.adj_iff _ _).2 ⟨(h.image_ne h1 h2).symm, _, _, h3, rfl, rfl⟩
  have hy : ∀ {v}, v ≠ x 0 → v ≠ y 0 → Y.Adj (y 0) v → Y'.Adj (π (x 0)) (π v) := fun h1 h2 h3 =>
    (h.contraction.adj_iff _ _).2 ⟨(h.image_ne h1 h2).symm, _, _, h3, h.image_y, rfl⟩
  rcases (h.dot.adj_ij w v h1 h2).1 hwv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx h1 h2 ((h.dot.neighbors_u.adj_iff _).2 (.inr (.inl rfl))), h.map_u₁⟩
  · exact ⟨hx h1 h2 ((h.dot.neighbors_u.adj_iff _).2 (.inr (.inr rfl))), h.map_u₂⟩
  · exact ⟨hy h1 h2 ((h.dot.neighbors_v.adj_iff _).2 (.inr (.inl rfl))), h.map_v₁⟩
  · exact ⟨hy h1 h2 ((h.dot.neighbors_v.adj_iff _).2 (.inr (.inr rfl))), h.map_v₂⟩

/-- An edge of `Y` at `x 0` or `y 0` gives an edge between the two parts of the dot product. -/
theorem exists_adj_ij {v b : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) (hvb : Y.Adj b v)
    (hb : π b = π (x 0)) : ∃ w, D.Adj (i w) (j v) := by
  rcases (h.contraction.eq_image_x_iff h.edges 0 b).1 hb with rfl | rfl
  · rcases (h.dot.neighbors_u.adj_iff _).1 hvb with rfl | rfl | rfl
    · exact absurd rfl h2
    · exact ⟨_, (h.dot.adj_ij _ _ h1 h2).2 (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, (h.dot.adj_ij _ _ h1 h2).2 (.inr (.inl ⟨rfl, rfl⟩))⟩
  · rcases (h.dot.neighbors_v.adj_iff _).1 hvb with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact ⟨_, (h.dot.adj_ij _ _ h1 h2).2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨_, (h.dot.adj_ij _ _ h1 h2).2 (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩

/-- A vertex of `S` has at most one neighbour in the other part of the dot product. -/
theorem eq_of_adj_ij {w : S.Vertex} {v v' : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) (h1' : v' ≠ x 0)
    (h2' : v' ≠ y 0) (hv : D.Adj (i w) (j v)) (hv' : D.Adj (i w) (j v')) : v = v' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := S.edges
  have e1 := e1.ne
  have e2 := e2.ne
  rcases (h.dot.adj_ij w v h1 h2).1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (h.dot.adj_ij _ v' h1' h2').1 hv' with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;>
    first
    | rfl
    | exact absurd h3 ‹_›
    | exact absurd h3.symm ‹_›

/-- The remaining edges are disjoint edges of the dot product. -/
theorem isDisjointEdgeFamily :
    IsDisjointEdgeFamily D (fun m : Fin k => j (x m.succ)) fun m => j (y m.succ) := by
  have hx : ∀ m : Fin k, x m.succ ≠ x 0 ∧ x m.succ ≠ y 0 := fun m =>
    ⟨h.edges.ne_xx _ _ (Fin.succ_ne_zero m), h.edges.ne_xy _ _ (Fin.succ_ne_zero m)⟩
  have hy : ∀ m : Fin k, y m.succ ≠ x 0 ∧ y m.succ ≠ y 0 := fun m =>
    ⟨(h.edges.ne_xy _ _ (Fin.succ_ne_zero m).symm).symm, h.edges.ne_yy _ _ (Fin.succ_ne_zero m)⟩
  refine ⟨fun m => ?_, fun m m' hm he => ?_, fun m m' hm he => ?_, fun m m' hm he => ?_⟩
  · exact (h.dot.adj_j _ _ (hx m).1 (hx m).2 (hy m).1 (hy m).2).2 (h.edges.adj _)
  · exact h.edges.ne_xx _ _ (fun h1 => hm (Fin.succ_injective _ h1))
      (h.dot.inj_j _ _ (hx m).1 (hx m).2 (hx m').1 (hx m').2 he)
  · exact h.edges.ne_xy _ _ (fun h1 => hm (Fin.succ_injective _ h1))
      (h.dot.inj_j _ _ (hx m).1 (hx m).2 (hy m').1 (hy m').2 he)
  · exact h.edges.ne_yy _ _ (fun h1 => hm (Fin.succ_injective _ h1))
      (h.dot.inj_j _ _ (hy m).1 (hy m).2 (hy m').1 (hy m').2 he)

/-- The equality of the images of two vertices of the dot product that come from `Y`. -/
theorem image_j_eq_iff {v v' : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) (h1' : v' ≠ x 0) (h2' : v' ≠ y 0) :
    π₁ (j v) = π₁ (j v') ↔ π v = π v' := by
  rw [h.map_j v h1 h2, h.map_j v' h1' h2']
  exact ⟨h.join.inj_i _ _ (h.image_ne h1 h2) (h.image_ne h1' h2'), fun h3 => by rw [h3]⟩

theorem image_i_ne {w : S.Vertex} {v : V} (h1 : v ≠ x 0) (h2 : v ≠ y 0) : π₁ (i w) ≠ π₁ (j v) := by
  rw [h.map_i, h.map_j v h1 h2]
  exact (h.join.disjoint _ _ (h.image_ne h1 h2) (Option.some_ne_none w)).symm

theorem image_i_injective {w w' : S.Vertex} (he : π₁ (i w) = π₁ (i w')) : w = w' := by
  rw [h.map_i, h.map_i] at he
  exact Option.some_injective _
    (h.join.inj_j _ _ (Option.some_ne_none w) (Option.some_ne_none w') he)

/-- **The contraction of a dot product.** Contracting the remaining edges in the dot product gives
the join of the contraction of `Y` and the pinched graph of `S`. -/
theorem isSimpleContraction : IsSimpleContraction D (fun m : Fin k => j (x m.succ))
    (fun m => j (y m.succ)) D' π₁ where
  surjective t := by
    rcases h.join.cover t with ⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨v, rfl⟩ := h.contraction.surjective s
      obtain ⟨h1, h2⟩ := h.ne_of_image_ne hs
      exact ⟨j v, h.map_j v h1 h2⟩
    · obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hw
      exact ⟨i w, h.map_i w⟩
  eq_iff a b := by
    have hx : ∀ m : Fin k, x m.succ ≠ x 0 ∧ x m.succ ≠ y 0 := fun m =>
      ⟨h.edges.ne_xx _ _ (Fin.succ_ne_zero m), h.edges.ne_xy _ _ (Fin.succ_ne_zero m)⟩
    have hy : ∀ m : Fin k, y m.succ ≠ x 0 ∧ y m.succ ≠ y 0 := fun m =>
      ⟨(h.edges.ne_xy _ _ (Fin.succ_ne_zero m).symm).symm, h.edges.ne_yy _ _ (Fin.succ_ne_zero m)⟩
    have hxe : ∀ m : Fin k, π₁ (j (x m.succ)) = π₁ (j (y m.succ)) := fun m =>
      (h.image_j_eq_iff (hx m).1 (hx m).2 (hy m).1 (hy m).2).2
        ((h.contraction.eq_iff _ _).2 (.inr ⟨_, .inl ⟨rfl, rfl⟩⟩))
    constructor
    · intro he
      rcases h.dot.cover a with ⟨w, rfl⟩ | ⟨v, h1, h2, rfl⟩ <;>
        rcases h.dot.cover b with ⟨w', rfl⟩ | ⟨v', h1', h2', rfl⟩
      · exact .inl (congrArg i (h.image_i_injective he))
      · exact absurd he (h.image_i_ne h1' h2')
      · exact absurd he.symm (h.image_i_ne h1 h2)
      · rcases (h.contraction.eq_iff _ _).1 ((h.image_j_eq_iff h1 h2 h1' h2').1 he) with
          rfl | ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact .inl rfl
        · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 fun h3 : m = 0 => h1 (by rw [h3])
          exact .inr ⟨m, .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 fun h3 : m = 0 => h1' (by rw [h3])
          exact .inr ⟨m, .inr ⟨rfl, rfl⟩⟩
    · rintro (rfl | ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      · exact hxe m
      · exact (hxe m).symm
  adj_iff s t := by
    -- the edges between the two parts
    have key : ∀ {s : V'} {w : S.Vertex}, s ≠ π (x 0) → (D'.Adj (i' s) (j' (some w)) ↔
        ∃ v, v ≠ x 0 ∧ v ≠ y 0 ∧ π v = s ∧ D.Adj (i w) (j v)) := by
      intro s w hs
      rw [h.join.adj_ij _ _ hs (Option.some_ne_none w)]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨-, b, v, hbv, hb, rfl⟩ := (h.contraction.adj_iff _ _).1 h1
        obtain ⟨h3, h4⟩ := h.ne_of_image_ne hs
        obtain ⟨w', hw'⟩ := h.exists_adj_ij h3 h4 hbv hb
        have h5 := (h.of_adj_ij h3 h4 hw').2
        obtain rfl : w' = w := Option.some_injective _ (h5.symm.trans h2)
        exact ⟨v, h3, h4, rfl, hw'⟩
      · rintro ⟨v, h1, h2, rfl, h3⟩
        exact h.of_adj_ij h1 h2 h3
    constructor
    · intro hst
      refine ⟨hst.ne, ?_⟩
      rcases h.join.cover s with ⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩ <;>
        rcases h.join.cover t with ⟨t, ht, rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨-, a, b, hab, rfl, rfl⟩ :=
          (h.contraction.adj_iff _ _).1 ((h.join.adj_i _ _ hs ht).1 hst)
        obtain ⟨h1, h2⟩ := h.ne_of_image_ne hs
        obtain ⟨h3, h4⟩ := h.ne_of_image_ne ht
        exact ⟨j a, j b, (h.dot.adj_j _ _ h1 h2 h3 h4).2 hab, h.map_j a h1 h2, h.map_j b h3 h4⟩
      · obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 hw'
        obtain ⟨v, h1, h2, rfl, h3⟩ := (key hs).1 hst
        exact ⟨j v, i w', h3.symm, h.map_j v h1 h2, h.map_i w'⟩
      · obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hw
        obtain ⟨v, h1, h2, rfl, h3⟩ := (key ht).1 (SimpleGraph.Adj.symm hst)
        exact ⟨i w, j v, h3, h.map_i w, h.map_j v h1 h2⟩
      · obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hw
        obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 hw'
        exact ⟨i w, i w', (h.dot.adj_i _ _).2 ((h.join.adj_j _ _ hw hw').1 hst), h.map_i w,
          h.map_i w'⟩
    · rintro ⟨hne, a, b, hab, rfl, rfl⟩
      rcases h.dot.cover a with ⟨w, rfl⟩ | ⟨v, h1, h2, rfl⟩ <;>
        rcases h.dot.cover b with ⟨w', rfl⟩ | ⟨v', h1', h2', rfl⟩
      · rw [h.map_i, h.map_i]
        exact (h.join.adj_j _ _ (Option.some_ne_none w) (Option.some_ne_none w')).2
          ((h.dot.adj_i _ _).1 hab)
      · rw [h.map_i, h.map_j v' h1' h2']
        exact SimpleGraph.Adj.symm ((key (h.image_ne h1' h2')).2 ⟨v', h1', h2', rfl, hab⟩)
      · rw [h.map_i, h.map_j v h1 h2]
        exact (key (h.image_ne h1 h2)).2 ⟨v, h1, h2, rfl, SimpleGraph.Adj.symm hab⟩
      · rw [h.map_j v h1 h2, h.map_j v' h1' h2']
        refine (h.join.adj_i _ _ (h.image_ne h1 h2) (h.image_ne h1' h2')).2
          ((h.contraction.adj_iff _ _).2 ⟨fun h3 => hne ?_, v, v', ?_, rfl, rfl⟩)
        · exact (h.image_j_eq_iff h1 h2 h1' h2').2 h3
        · exact (h.dot.adj_j _ _ h1 h2 h1' h2').1 hab
  simple a b a' b' hab hab' hne ha hb := by
    rcases h.dot.cover a with ⟨w, rfl⟩ | ⟨v, h1, h2, rfl⟩ <;>
      rcases h.dot.cover a' with ⟨w', rfl⟩ | ⟨v', h1', h2', rfl⟩
    · obtain rfl := h.image_i_injective ha
      refine ⟨rfl, ?_⟩
      rcases h.dot.cover b with ⟨r, rfl⟩ | ⟨r, h3, h4, rfl⟩ <;>
        rcases h.dot.cover b' with ⟨r', rfl⟩ | ⟨r', h3', h4', rfl⟩
      · rw [h.image_i_injective hb]
      · exact absurd hb (h.image_i_ne h3' h4')
      · exact absurd hb.symm (h.image_i_ne h3 h4)
      · rw [h.eq_of_adj_ij h3 h4 h3' h4' hab hab']
    · exact absurd ha (h.image_i_ne h1' h2')
    · exact absurd ha.symm (h.image_i_ne h1 h2)
    · rcases h.dot.cover b with ⟨r, rfl⟩ | ⟨r, h3, h4, rfl⟩ <;>
        rcases h.dot.cover b' with ⟨r', rfl⟩ | ⟨r', h3', h4', rfl⟩
      · obtain rfl := h.image_i_injective hb
        rw [h.eq_of_adj_ij h1 h2 h1' h2' (SimpleGraph.Adj.symm hab) (SimpleGraph.Adj.symm hab')]
        exact ⟨rfl, rfl⟩
      · exact absurd hb (h.image_i_ne h3' h4')
      · exact absurd hb.symm (h.image_i_ne h3 h4)
      · have h5 := h.contraction.simple v r v' r' ((h.dot.adj_j _ _ h1 h2 h3 h4).1 hab)
          ((h.dot.adj_j _ _ h1' h2' h3' h4').1 hab')
          (fun h5 => hne ((h.image_j_eq_iff h1 h2 h3 h4).2 h5))
          ((h.image_j_eq_iff h1 h2 h1' h2').1 ha) ((h.image_j_eq_iff h3 h4 h3' h4').1 hb)
        rw [h5.1, h5.2]
        exact ⟨rfl, rfl⟩

end IsStepMap

end Step

end TopComb.GrunbaumColoring
