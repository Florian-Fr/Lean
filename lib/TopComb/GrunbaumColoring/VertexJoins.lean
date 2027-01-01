module

public import TopComb.GrunbaumColoring.TaitColorings

/-!
# Joining two graphs at a vertex, and star products

Let `K` and `L` be graphs with vertices `z` and `z'` of the same degree. If `z` and `z'` are deleted
and each neighbour of `z` is joined to a neighbour of `z'` by an edge, so that this is a bijection
between the two sets of neighbours, then the graph obtained is a join of `K` and `L` at `z` and
`z'`. For cubic graphs these are the star products.

* `TopComb.GrunbaumColoring.IsVertexJoin`: joins at a vertex.
* `TopComb.GrunbaumColoring.vertexJoin`: the join on the disjoint union of the two sets of
  remaining vertices.
* `TopComb.GrunbaumColoring.IsStarProduct`: star products of cubic graphs.
* `TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff`: **a star product of two cubic graphs
  has a Tait colouring if and only if both graphs have one** (Lemma 4 of arXiv:2612.12823).

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Lemma 1 and Section 4.
* B. Mohar, A. Vodopivec, *On polyhedral embeddings of cubic graphs*, Combin. Probab. Comput. 15
  (2006), 877–893, Section 3.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

variable {V W U : Type*}

/-- The graph `D` is the **join of `K` and `L` at the vertices `z` and `z'`**: it consists of a copy
`i` of `K - z`, a copy `j` of `L - z'` and one edge from each neighbour `x` of `z` to the neighbour
`p x` of `z'`. Here `p` is a bijection from the neighbours of `z` to the neighbours of `z'` with the
inverse `q`. The values `i z`, `j z'` and the values of `p` and `q` at other vertices have no
meaning. -/
structure IsVertexJoin (K : SimpleGraph V) (z : V) (L : SimpleGraph W) (z' : W) (p : V → W)
    (q : W → V) (D : SimpleGraph U) (i : V → U) (j : W → U) : Prop where
  /-- The map `p` maps neighbours of `z` to neighbours of `z'`, and `q` is a left inverse. -/
  map_p : ∀ x, K.Adj z x → L.Adj z' (p x) ∧ q (p x) = x
  /-- The map `q` maps neighbours of `z'` to neighbours of `z`, and `p` is a left inverse. -/
  map_q : ∀ y, L.Adj z' y → K.Adj z (q y) ∧ p (q y) = y
  /-- Different vertices of `K - z` have different copies. -/
  inj_i : ∀ x x', x ≠ z → x' ≠ z → i x = i x' → x = x'
  /-- Different vertices of `L - z'` have different copies. -/
  inj_j : ∀ y y', y ≠ z' → y' ≠ z' → j y = j y' → y = y'
  /-- The two copies are disjoint. -/
  disjoint : ∀ x y, x ≠ z → y ≠ z' → i x ≠ j y
  /-- The two copies contain all vertices. -/
  cover : ∀ u, (∃ x, x ≠ z ∧ i x = u) ∨ ∃ y, y ≠ z' ∧ j y = u
  /-- The edges in the copy of `K - z`. -/
  adj_i : ∀ x x', x ≠ z → x' ≠ z → (D.Adj (i x) (i x') ↔ K.Adj x x')
  /-- The edges in the copy of `L - z'`. -/
  adj_j : ∀ y y', y ≠ z' → y' ≠ z' → (D.Adj (j y) (j y') ↔ L.Adj y y')
  /-- The edges between the two copies. -/
  adj_ij : ∀ x y, x ≠ z → y ≠ z' → (D.Adj (i x) (j y) ↔ K.Adj z x ∧ p x = y)

namespace IsVertexJoin

variable {K : SimpleGraph V} {z : V} {L : SimpleGraph W} {z' : W} {p : V → W} {q : W → V}
  {D : SimpleGraph U} {i : V → U} {j : W → U}

/-- The two graphs may be interchanged. -/
theorem symm (h : IsVertexJoin K z L z' p q D i j) : IsVertexJoin L z' K z q p D j i where
  map_p := h.map_q
  map_q := h.map_p
  inj_i := h.inj_j
  inj_j := h.inj_i
  disjoint x y hx hy := (h.disjoint y x hy hx).symm
  cover u := (h.cover u).symm
  adj_i := h.adj_j
  adj_j := h.adj_i
  adj_ij y x hy hx := by
    rw [D.adj_comm, h.adj_ij x y hx hy]
    constructor
    · rintro ⟨h1, rfl⟩
      exact h.map_p x h1
    · rintro ⟨h1, rfl⟩
      exact h.map_q y h1

variable (h : IsVertexJoin K z L z' p q D i j)

include h

/-- The neighbour of a vertex of `K - z` that corresponds to the neighbour `w` in `K`. -/
theorem adj_ite [DecidableEq V] {x w : V} (hx : x ≠ z) (hw : K.Adj x w) :
    D.Adj (i x) (if w = z then j (p x) else i w) := by
  split_ifs with h1
  · subst h1
    have h2 := h.map_p x hw.symm
    exact (h.adj_ij x _ hx h2.1.ne').2 ⟨hw.symm, rfl⟩
  · exact (h.adj_i x w hx h1).2 hw

/-- The neighbours of a vertex of `K - z` in the join. -/
theorem neighborSet_i [DecidableEq V] {x : V} (hx : x ≠ z) :
    D.neighborSet (i x) = (fun w => if w = z then j (p x) else i w) '' K.neighborSet x := by
  ext u
  constructor
  · intro hu
    rcases h.cover u with ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨w, (h.adj_i x w hx hw).1 hu, ite_eq_right hw⟩
    · obtain ⟨h1, rfl⟩ := (h.adj_ij x y hx hy).1 hu
      exact ⟨z, h1.symm, ite_eq_left rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact h.adj_ite hx hw

/-- Different neighbours in `K` correspond to different neighbours in the join. -/
theorem injOn_ite [DecidableEq V] (x : V) :
    Set.InjOn (fun w => if w = z then j (p x) else i w) (K.neighborSet x) := by
  intro w hw w' hw' he
  beta_reduce at he
  split_ifs at he with h1 h2 h2
  · rw [h1, h2]
  · subst h1
    exact absurd he.symm (h.disjoint _ _ h2 (h.map_p x (SimpleGraph.Adj.symm hw)).1.ne')
  · subst h2
    exact absurd he (h.disjoint _ _ h1 (h.map_p x (SimpleGraph.Adj.symm hw')).1.ne')
  · exact h.inj_i _ _ h1 h2 he

/-- The degrees of the vertices of `K - z` in the join are their degrees in `K`. -/
theorem ncard_neighborSet_i {x : V} (hx : x ≠ z) :
    (D.neighborSet (i x)).ncard = (K.neighborSet x).ncard := by
  classical
  rw [h.neighborSet_i hx, (h.injOn_ite x).ncard_image]

/-- Joins of cubic graphs are cubic. -/
theorem isCubic (hK : IsCubic K) (hL : IsCubic L) : IsCubic D := fun u => by
  rcases h.cover u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [h.ncard_neighborSet_i hx, hK]
  · rw [h.symm.ncard_neighborSet_i hy, hL]

/-- The vertices of the join are the vertices of `K - z` and of `L - z'`. -/
noncomputable def vertexEquiv : {x // x ≠ z} ⊕ {y // y ≠ z'} ≃ U :=
  Equiv.ofBijective (Sum.elim (fun x => i x.1) fun y => j y.1) (by
    constructor
    · rintro (⟨x, hx⟩ | ⟨y, hy⟩) (⟨x', hx'⟩ | ⟨y', hy'⟩) he
      · exact congrArg _ (Subtype.ext (h.inj_i _ _ hx hx' he))
      · exact absurd he (h.disjoint _ _ hx hy')
      · exact absurd he.symm (h.disjoint _ _ hx' hy)
      · exact congrArg _ (Subtype.ext (h.inj_j _ _ hy hy' he))
    · intro u
      rcases h.cover u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨y, hy⟩, rfl⟩)

theorem vertexEquiv_symm_i {x : V} (hx : x ≠ z) : h.vertexEquiv.symm (i x) = .inl ⟨x, hx⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

theorem vertexEquiv_symm_j {y : W} (hy : y ≠ z') : h.vertexEquiv.symm (j y) = .inr ⟨y, hy⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

theorem finite [Finite V] [Finite W] : Finite U := Finite.of_equiv _ h.vertexEquiv

theorem card_eq [Finite V] [Finite W] : Nat.card U + 2 = Nat.card V + Nat.card W := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  rw [← Nat.card_congr h.vertexEquiv, Nat.card_sum]
  have h1 : Fintype.card {x // x ≠ z} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h2 : Fintype.card {y // y ≠ z'} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨z⟩
  have h4 : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨z'⟩
  simp only [Nat.card_eq_fintype_card, h1, h2]
  omega

end IsVertexJoin

/-! ### The join as a graph on a disjoint union -/

/-- The join of `K` and `L` at `z` and `z'` on the disjoint union of the vertices of `K - z` and
`L - z'`. -/
def vertexJoin (K : SimpleGraph V) (z : V) (L : SimpleGraph W) (z' : W) (p : V → W) :
    SimpleGraph ({x // x ≠ z} ⊕ {y // y ≠ z'}) where
  Adj
    | .inl x, .inl x' => K.Adj x x'
    | .inr y, .inr y' => L.Adj y y'
    | .inl x, .inr y => K.Adj z x ∧ p x = y
    | .inr y, .inl x => K.Adj z x ∧ p x = y
  symm := ⟨by
    rintro (x | y) (x' | y') h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (x | y) h
    · exact K.irrefl h
    · exact L.irrefl h⟩

/-- The graph `vertexJoin K z L z' p` is a join if there is a further vertex on each side. -/
theorem isVertexJoin_vertexJoin [DecidableEq V] [DecidableEq W] (K : SimpleGraph V) (z : V)
    (L : SimpleGraph W) (z' : W) {p : V → W} {q : W → V}
    (hp : ∀ x, K.Adj z x → L.Adj z' (p x) ∧ q (p x) = x)
    (hq : ∀ y, L.Adj z' y → K.Adj z (q y) ∧ p (q y) = y) (x₀ : {x // x ≠ z}) (y₀ : {y // y ≠ z'}) :
    IsVertexJoin K z L z' p q (vertexJoin K z L z' p)
      (fun x => .inl (if h : x = z then x₀ else ⟨x, h⟩))
      (fun y => .inr (if h : y = z' then y₀ else ⟨y, h⟩)) where
  map_p := hp
  map_q := hq
  inj_i x x' hx hx' h := by
    simpa [hx, hx'] using h
  inj_j x x' hx hx' h := by
    simpa [hx, hx'] using h
  disjoint _ _ _ _ h := by cases h
  cover := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact .inl ⟨x, hx, by simp [hx]⟩
    · exact .inr ⟨y, hy, by simp [hy]⟩
  adj_i x x' hx hx' := by simp [hx, hx', vertexJoin]
  adj_j x x' hx hx' := by simp [hx, hx', vertexJoin]
  adj_ij x y hx hy := by simp [hx, hy, vertexJoin]

/-! ### Star products -/

/-- The graph `D` is a **star product** of the graphs `G` and `H` at the vertices `v` and `h`: the
vertices `v` and `h` are deleted, and the neighbours of `v` are joined to the neighbours of `h` by
edges with no common ends. -/
def IsStarProduct (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (h : W) (D : SimpleGraph U) :
    Prop :=
  ∃ p q i j, IsVertexJoin G v H h p q D i j

namespace IsStarProduct

variable {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W} {D : SimpleGraph U}

theorem symm (h : IsStarProduct G v H w D) : IsStarProduct H w G v D := by
  obtain ⟨p, q, i, j, h⟩ := h
  exact ⟨q, p, j, i, h.symm⟩

/-- Star products of cubic graphs are cubic. -/
theorem isCubic (h : IsStarProduct G v H w D) (hG : IsCubic G) (hH : IsCubic H) : IsCubic D := by
  obtain ⟨p, q, i, j, h⟩ := h
  exact h.isCubic hG hH

/-- In a Tait colouring of a star product of finite cubic graphs the three edges between the two
sides have different colours, so the first factor has a Tait colouring. -/
theorem edgeColorable_left [Finite V] [Finite W] (h : IsStarProduct G v H w D) (hG : IsCubic G)
    (hH : IsCubic H) (hD : D.EdgeColorable 3) : G.EdgeColorable 3 := by
  classical
  have hDc := h.isCubic hG hH
  obtain ⟨p, q, i, j, h⟩ := h
  have := h.finite
  obtain ⟨c, hc⟩ := edgeColorable_three_iff.1 hD
  -- each colour occurs on an odd number of the edges between the two sides
  have h1 : ∀ k : Fin 3, ∃ x, G.Adj v x ∧ c (i x) (j (p x)) = k := fun k => by
    have h2 := hc.parity hDc (i '' {x | x ≠ v}) k
    have h3 : (i '' {x | x ≠ v}).ncard = Nat.card V - 1 := by
      rw [Set.InjOn.ncard_image fun x hx y hy h1 => h.inj_i x y hx hy h1,
        ← Set.ncard_singleton v, ← Set.ncard_compl]
      rfl
    have h4 : 0 < Nat.card V := Nat.card_pos_iff.2 ⟨⟨v⟩, inferInstance⟩
    have h5 := Nat.even_iff.1 hG.even_card
    rw [h3] at h2
    have h6 : {u | u ∈ i '' {x | x ≠ v} ∧ ∃ y, y ∉ i '' {x | x ≠ v} ∧ D.Adj u y ∧
        c u y = k}.ncard ≠ 0 := fun h7 => by
      rw [h7, Nat.ModEq] at h2
      omega
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, h7, h8⟩ := Set.nonempty_of_ncard_ne_zero h6
    rcases h.cover y with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · exact absurd ⟨x', hx', rfl⟩ hy
    · obtain ⟨h9, rfl⟩ := (h.adj_ij x y' hx hy').1 h7
      exact ⟨x, h9, h8⟩
  -- hence the colours at `v` are different
  have h2 : Set.InjOn (fun x => c (i x) (j (p x))) (G.neighborSet v) := by
    refine Set.injOn_of_ncard_image_eq ?_ (hG.finite_neighborSet v)
    rw [hG v]
    have h3 : (fun x => c (i x) (j (p x))) '' G.neighborSet v = Set.univ :=
      Set.eq_univ_of_forall fun k => (h1 k).imp fun x hx => hx
    rw [h3, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine edgeColorable_three_iff.2 ⟨fun x y =>
    if x = v then c (i y) (j (p y)) else if y = v then c (i x) (j (p x)) else c (i x) (i y),
    fun x y => ?_, fun x y y' hy hy' he => ?_⟩
  · by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, hc.1]
  · by_cases hx : x = v
    · subst hx
      simp only [ite_true] at he
      exact h2 hy hy' he
    · refine h.injOn_ite x hy hy' (hc.2 (i x) _ _ (h.adj_ite hx hy) (h.adj_ite hx hy') ?_)
      simp only [hx, ite_false] at he ⊢
      split_ifs at he ⊢ <;> exact he

/-- Tait colourings of the two factors give a Tait colouring of a star product, after a permutation
of the colours of one factor. -/
theorem edgeColorable (h : IsStarProduct G v H w D) (hH : IsCubic H)
    (hG' : G.EdgeColorable 3) (hH' : H.EdgeColorable 3) : D.EdgeColorable 3 := by
  classical
  obtain ⟨p, q, i, j, h⟩ := h
  obtain ⟨c, hc⟩ := edgeColorable_three_iff.1 hG'
  obtain ⟨c', hc'⟩ := edgeColorable_three_iff.1 hH'
  -- the permutation `σ` of the colours
  choose y hy hyk using hH.exists_color hc' w
  let σ : Fin 3 → Fin 3 := fun k => c v (q (y k))
  have hσ : Function.Injective σ := fun k k' hk => by
    have h1 := hc.2 v _ _ (h.map_q _ (hy k)).1 (h.map_q _ (hy k')).1 hk
    have h2 := congrArg p h1
    rw [(h.map_q _ (hy k)).2, (h.map_q _ (hy k')).2] at h2
    rw [← hyk k, h2, hyk]
  have hσ' : ∀ y', H.Adj w y' → σ (c' w y') = c v (q y') := fun y' hy' => by
    change c v (q (y (c' w y'))) = _
    rw [hc'.2 w _ _ (hy _) hy' (hyk _)]
  let d : U → U → Fin 3 := fun u u' => match h.vertexEquiv.symm u, h.vertexEquiv.symm u' with
    | .inl x, .inl x' => c x x'
    | .inr y, .inr y' => σ (c' y y')
    | .inl x, .inr _ => c v x
    | .inr _, .inl x => c v x
  have h1 : ∀ x x', x ≠ v → x' ≠ v → d (i x) (i x') = c x x' := fun x x' hx hx' => by
    simp only [d, h.vertexEquiv_symm_i hx, h.vertexEquiv_symm_i hx']
  have h2 : ∀ y y', y ≠ w → y' ≠ w → d (j y) (j y') = σ (c' y y') := fun x x' hx hx' => by
    simp only [d, h.vertexEquiv_symm_j hx, h.vertexEquiv_symm_j hx']
  have h3 : ∀ x y, x ≠ v → y ≠ w → d (i x) (j y) = c v x := fun x y hx hy => by
    simp only [d, h.vertexEquiv_symm_i hx, h.vertexEquiv_symm_j hy]
  have h4 : ∀ x y, x ≠ v → y ≠ w → d (j y) (i x) = c v x := fun x y hx hy => by
    simp only [d, h.vertexEquiv_symm_i hx, h.vertexEquiv_symm_j hy]
  refine edgeColorable_three_iff.2 ⟨d, fun u u' => ?_, fun u a b ha hb hab => ?_⟩
  · rcases h.cover u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases h.cover u' with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [h1 _ _ hx hx', h1 _ _ hx' hx, hc.1]
    · rw [h3 _ _ hx hy', h4 _ _ hx hy']
    · rw [h3 _ _ hx' hy, h4 _ _ hx' hy]
    · rw [h2 _ _ hy hy', h2 _ _ hy' hy, hc'.1]
  · rcases h.cover u with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have key : ∀ a, G.Adj x a → d (i x) (if a = v then j (p x) else i a) = c x a := by
        intro a ha
        split_ifs with h5
        · subst h5
          rw [h3 x _ hx (h.map_p x ha.symm).1.ne', hc.1]
        · exact h1 _ _ hx h5
      change a ∈ D.neighborSet (i x) at ha
      change b ∈ D.neighborSet (i x) at hb
      rw [h.neighborSet_i hx] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      beta_reduce at hab
      rw [key a ha, key b hb] at hab
      rw [hc.2 x a b ha hb hab]
    · have key : ∀ a, H.Adj y a → d (j y) (if a = w then i (q y) else j a) = σ (c' y a) := by
        intro a ha
        split_ifs with h5
        · subst h5
          rw [h4 _ y (h.map_q y ha.symm).1.ne' hy, hc'.1, hσ' y ha.symm]
        · exact h2 _ _ hy h5
      change a ∈ D.neighborSet (j y) at ha
      change b ∈ D.neighborSet (j y) at hb
      rw [h.symm.neighborSet_i hy] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      beta_reduce at hab
      rw [key a ha, key b hb] at hab
      rw [hc'.2 y a b ha hb (hσ hab)]

/-- **Tait colourings of star products** (Lemma 4 of arXiv:2612.12823; B. Mohar, A. Vodopivec). A
star product of two finite cubic graphs has a Tait colouring if and only if both graphs have
one. -/
theorem edgeColorable_iff [Finite V] [Finite W] (h : IsStarProduct G v H w D) (hG : IsCubic G)
    (hH : IsCubic H) : D.EdgeColorable 3 ↔ G.EdgeColorable 3 ∧ H.EdgeColorable 3 :=
  ⟨fun hD => ⟨h.edgeColorable_left hG hH hD, h.symm.edgeColorable_left hH hG hD⟩,
    fun hGH => h.edgeColorable hH hGH.1 hGH.2⟩

end IsStarProduct

end TopComb.GrunbaumColoring
