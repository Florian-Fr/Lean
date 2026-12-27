module

public import TopComb.Planar.FiveColor
public import TopComb.Planar.EulerMinors

@[expose] public section

/-!
# The minor relation

A simple graph `H` is a minor of a simple graph `G` (`TopComb.IsMinorOf H G`) if there are pairwise
disjoint branch sets in `G` for the vertices of `H`, each inducing a connected subgraph, such that
the branch sets of adjacent vertices are joined by an edge.

* `TopComb.connected_induce_iff`: a set `B` induces a connected subgraph if it is not empty and is
  contained in every set `S` that meets it and contains with a vertex of `B` all its neighbours in
  `B`.
* `TopComb.IsMinorOf.trans`: **the minor relation is transitive**. Subgraphs, induced subgraphs and
  isomorphic graphs are minors: `TopComb.isMinorOf_of_le`, `TopComb.isMinorOf_induce`,
  `TopComb.isMinorOf_of_iso`.
* `TopComb.contractEdge G u v`: the simple graph obtained by contracting the edge `u v`, on the
  vertices different from `v`; the vertex `u` represents both ends, and parallel edges are merged.
  It is a minor of `G` (`TopComb.isMinorOf_contractEdge`).
* `TopComb.IsMinorOf.exists_edgeSet_injective`: the edges of a minor correspond to different edges
  of the graph.
* `TopComb.IsMinorOf.exists_surjective`: in a finite connected graph the branch sets can be chosen
  to be the fibres of a map from the set of all vertices.
* `TopComb.isMinorOf_of_connectors`: a criterion with pairwise disjoint connected sets for the
  vertices and pairwise disjoint connected sets for the edges.
-/

open Set

namespace TopComb

variable {U V W : Type*} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **A criterion for connected induced subgraphs.** The set `B` induces a connected subgraph if and
only if it is not empty and every set `S` that contains a vertex of `B`, and with a vertex of `B`
all its neighbours in `B`, contains `B`. -/
theorem connected_induce_iff {B : Set V} : (G.induce B).Connected ↔
    B.Nonempty ∧ ∀ x ∈ B, ∀ S : Set V, x ∈ S →
      (∀ u ∈ B, u ∈ S → ∀ v ∈ B, G.Adj u v → v ∈ S) → B ⊆ S := by
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    refine ⟨⟨x, hx⟩, fun x hx S hxS hS y hy => ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    suffices ∀ a b : B, (G.induce B).Walk a b → a.1 ∈ S → b.1 ∈ S from this _ _ p hxS
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hac _ ih => exact fun ha => ih (hS a a.2 ha c c.2 hac)
  · rintro ⟨⟨x, hx⟩, h⟩
    have key : ∀ y : B, (G.induce B).Reachable ⟨x, hx⟩ y := by
      have := h x hx {y | ∃ hy : y ∈ B, (G.induce B).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ⟨hx, .refl _⟩
        (fun u hu ⟨_, hxu⟩ v hv huv => ⟨hv, hxu.trans (SimpleGraph.Adj.reachable
          (show (G.induce B).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))⟩)
      exact fun y => (this y.2).2
    exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (key a).symm.trans (key b), ⟨⟨x, hx⟩⟩⟩

theorem connected_induce_singleton (v : V) : (G.induce {v}).Connected :=
  connected_induce_iff.2 ⟨⟨v, rfl⟩, by
    rintro _ rfl S hS - _ rfl
    exact hS⟩

/-- The union of the connected sets `C v`, `v ∈ B`, is connected if `B` is connected in a graph
whose edges come from edges between the sets. -/
theorem connected_induce_biUnion {B : Set V} (hB : (G.induce B).Connected) {C : V → Set U}
    (hC : ∀ v ∈ B, (F.induce (C v)).Connected)
    (hCe : ∀ v ∈ B, ∀ v' ∈ B, G.Adj v v' → ∃ c ∈ C v, ∃ c' ∈ C v', F.Adj c c') :
    (F.induce (⋃ v ∈ B, C v)).Connected := by
  rw [connected_induce_iff] at hB ⊢
  obtain ⟨⟨x, hx⟩, hB⟩ := hB
  have hC := fun v hv => connected_induce_iff.1 (hC v hv)
  refine ⟨(hC x hx).1.mono (subset_biUnion_of_mem hx), fun c hc S hcS hS => ?_⟩
  obtain ⟨v, hv, hcv⟩ := mem_iUnion₂.1 hc
  have hin {v : V} (hv : v ∈ B) {c : U} (hc : c ∈ C v) (hcS : c ∈ S) : C v ⊆ S :=
    (hC v hv).2 c hc S hcS fun u hu huS w hw => hS u (mem_biUnion hv hu) huS w (mem_biUnion hv hw)
  refine iUnion₂_subset (hB v hv {v | C v ⊆ S} (hin hv hcv hcS) fun a ha haS b hb hab => ?_)
  obtain ⟨c, hc, c', hc', h⟩ := hCe a ha b hb hab
  exact hin hb hc' (hS c (mem_biUnion ha hc) (haS hc) c' (mem_biUnion hb hc') h)

/-- **The minor relation is transitive.** -/
theorem IsMinorOf.trans (h₁ : IsMinorOf H G) (h₂ : IsMinorOf G F) : IsMinorOf H F := by
  obtain ⟨B, hBc, hBd, hBe⟩ := h₁
  obtain ⟨C, hCc, hCd, hCe⟩ := h₂
  refine ⟨fun w => ⋃ v ∈ B w, C v, fun w => connected_induce_biUnion (hBc w) (fun v _ => hCc v)
    (fun v _ v' _ => hCe v v'), fun w w' hw => ?_, fun w w' hw => ?_⟩
  · refine disjoint_iUnion₂_left.2 fun v hv => disjoint_iUnion₂_right.2 fun v' hv' => hCd ?_
    rintro rfl
    exact disjoint_left.1 (hBd hw) hv hv'
  · obtain ⟨v, hv, v', hv', h⟩ := hBe w w' hw
    obtain ⟨c, hc, c', hc', h'⟩ := hCe v v' h
    exact ⟨c, mem_biUnion hv hc, c', mem_biUnion hv' hc', h'⟩

/-- A graph with an injective homomorphism to `G` is a minor of `G`. -/
theorem isMinorOf_of_hom (f : H →g G) (hf : Function.Injective f) : IsMinorOf H G :=
  (isMinorOf_refl G).of_injective f hf fun _ _ => f.map_adj

/-- A graph with fewer edges is a minor. -/
theorem isMinorOf_of_le {G' : SimpleGraph V} (h : G' ≤ G) : IsMinorOf G' G :=
  (isMinorOf_refl G).of_injective id Function.injective_id fun _ _ => @h _ _

/-- An isomorphic graph is a minor. -/
theorem isMinorOf_of_iso (e : H ≃g G) : IsMinorOf H G :=
  isMinorOf_of_hom e.toHom e.injective

/-- An induced subgraph is a minor. -/
theorem isMinorOf_induce (S : Set V) : IsMinorOf (G.induce S) G :=
  (isMinorOf_refl G).of_injective Subtype.val Subtype.val_injective fun _ _ => id

/-- A set that induces a connected subgraph also does so in a larger induced subgraph. -/
theorem connected_induce_induce {S T : Set V} (h : S ⊆ T) (hS : (G.induce S).Connected) :
    ((G.induce T).induce (Subtype.val ⁻¹' S)).Connected := by
  obtain ⟨⟨x, hx⟩, hB⟩ := connected_induce_iff.1 hS
  refine connected_induce_iff.2 ⟨⟨⟨x, h hx⟩, hx⟩, fun y hy R hyR hR z hz => ?_⟩
  obtain ⟨z', hz', hzz⟩ := hB y hy (Subtype.val '' R) (mem_image_of_mem _ hyR) (by
    rintro _ hu ⟨u, huR, rfl⟩ v hv huv
    exact ⟨⟨v, h hv⟩, hR u hu huR _ hv huv, rfl⟩) hz
  exact Subtype.ext hzz ▸ hz'

/-- **Transport of branch sets**: branch sets in `G` are mapped to branch sets in `G'` by a map that
is injective on their union and preserves the edges of `G` between vertices of the branch sets. -/
theorem isMinorOf_of_injOn {V' : Type*} {G' : SimpleGraph V'} {B : W → Set V}
    (hBc : ∀ w, (G.induce (B w)).Connected) (hBd : Pairwise (Function.onFun Disjoint B))
    (hBe : ∀ w w', H.Adj w w' → ∃ v ∈ B w, ∃ v' ∈ B w', G.Adj v v') (φ : V → V')
    (hφ : InjOn φ (⋃ w, B w))
    (h : ∀ x ∈ ⋃ w, B w, ∀ y ∈ ⋃ w, B w, G.Adj x y → G'.Adj (φ x) (φ y)) : IsMinorOf H G' := by
  have h₁ : IsMinorOf H (G.induce (⋃ w, B w)) := by
    refine ⟨fun w => Subtype.val ⁻¹' B w, fun w => ?_, fun w w' hw => (hBd hw).preimage _,
      fun w w' hw => ?_⟩
    · exact connected_induce_induce (subset_iUnion B w) (hBc w)
    · obtain ⟨v, hv, v', hv', hvv⟩ := hBe w w' hw
      exact ⟨⟨v, mem_iUnion_of_mem w hv⟩, hv, ⟨v', mem_iUnion_of_mem w' hv'⟩, hv', hvv⟩
  refine h₁.trans (isMinorOf_of_hom ⟨fun x => φ x.1, fun {a b} hab => h _ a.2 _ b.2 hab⟩ ?_)
  exact fun a b hab => Subtype.ext (hφ a.2 b.2 hab)

/-! ### Contraction of an edge -/

/-- **The contraction of the edge `u v`** of a simple graph: the vertices are those different from
`v`, the vertex `u` represents both ends of the edge, and parallel edges are merged. -/
def contractEdge (G : SimpleGraph V) (u v : V) : SimpleGraph {x // x ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ (x.1 = u ∧ G.Adj v y) ∨ (y.1 = u ∧ G.Adj x v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm fun h => h.symm.imp
    (And.imp_right SimpleGraph.Adj.symm) (And.imp_right SimpleGraph.Adj.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem contractEdge_adj {u v : V} {x y : {x // x ≠ v}} : (contractEdge G u v).Adj x y ↔
    x ≠ y ∧ (G.Adj x y ∨ (x.1 = u ∧ G.Adj v y) ∨ (y.1 = u ∧ G.Adj x v)) :=
  Iff.rfl

/-- **The contraction of an edge is a minor.** -/
theorem isMinorOf_contractEdge {u v : V} (h : G.Adj u v) : IsMinorOf (contractEdge G u v) G := by
  refine ⟨fun x => {y | y = x.1 ∨ (x.1 = u ∧ y = v)}, fun x => connected_induce_iff.2
    ⟨⟨x.1, Or.inl rfl⟩, ?_⟩, fun x y hxy => disjoint_left.2 ?_, ?_⟩
  · rintro y hy S hyS hS z hz
    by_cases hx : x.1 = u
    · subst hx
      rcases hy with rfl | ⟨-, rfl⟩ <;> rcases hz with rfl | ⟨-, rfl⟩
      · exact hyS
      · exact hS _ (Or.inl rfl) hyS _ (Or.inr ⟨rfl, rfl⟩) h
      · exact hS _ (Or.inr ⟨rfl, rfl⟩) hyS _ (Or.inl rfl) h.symm
      · exact hyS
    · obtain rfl : y = x.1 := hy.resolve_right fun h => hx h.1
      obtain rfl : z = x.1 := hz.resolve_right fun h => hx h.1
      exact hyS
  · rintro z (rfl | ⟨hx, rfl⟩) (hy | ⟨hy, hy'⟩)
    · exact hxy (Subtype.ext hy)
    · exact x.2 hy'
    · exact y.2 hy.symm
    · exact hxy (Subtype.ext (hx.trans hy.symm))
  · rintro x y ⟨-, h | ⟨hx, h⟩ | ⟨hy, h⟩⟩
    · exact ⟨x, Or.inl rfl, y, Or.inl rfl, h⟩
    · exact ⟨v, Or.inr ⟨hx, rfl⟩, y, Or.inl rfl, h⟩
    · exact ⟨x, Or.inl rfl, v, Or.inr ⟨hy, rfl⟩, h⟩

/-! ### The edges of a minor -/

/-- **The edges of a minor are edges of the graph**: with branch sets `B w` there is an injective
map of the edges of the minor to the edges of the graph; the image of an edge `w w'` joins `B w` and
`B w'`. -/
theorem IsMinorOf.exists_edgeSet_injective (h : IsMinorOf H G) :
    ∃ (B : W → Set V) (f : H.edgeSet → G.edgeSet), (∀ w, (G.induce (B w)).Connected) ∧
      Pairwise (Function.onFun Disjoint B) ∧ Function.Injective f ∧
        ∀ e : H.edgeSet, ∃ w w' v v',
          e.1 = s(w, w') ∧ (f e).1 = s(v, v') ∧ v ∈ B w ∧ v' ∈ B w' := by
  obtain ⟨B, hBc, hBd, hBe⟩ := h
  have key (e : H.edgeSet) : ∃ e' : G.edgeSet, ∃ w w' v v',
      e.1 = s(w, w') ∧ e'.1 = s(v, v') ∧ v ∈ B w ∧ v' ∈ B w' := by
    obtain ⟨⟨w, w'⟩, hw⟩ := e
    obtain ⟨v, hv, v', hv', hvv⟩ := hBe w w' hw
    exact ⟨⟨s(v, v'), hvv⟩, w, w', v, v', rfl, rfl, hv, hv'⟩
  choose f hf using key
  refine ⟨B, f, hBc, hBd, fun e₁ e₂ he => Subtype.ext ?_, hf⟩
  obtain ⟨a, a', x, x', h₁, h₂, h₃, h₄⟩ := hf e₁
  obtain ⟨b, b', y, y', h₁', h₂', h₃', h₄'⟩ := hf e₂
  have hB {w w' : W} {v : V} (hv : v ∈ B w) (hv' : v ∈ B w') : w = w' := by
    by_contra hw
    exact disjoint_left.1 (hBd hw) hv hv'
  rw [he, h₂', Sym2.eq_iff] at h₂
  rw [h₁, h₁']
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hB h₃ h₃', hB h₄ h₄']
  · rw [hB h₃ h₄', hB h₄ h₃', Sym2.eq_swap]

/-- A minor of a finite graph has finitely many vertices. -/
theorem IsMinorOf.finite [Finite V] (h : IsMinorOf H G) : Finite W := by
  obtain ⟨B, hBc, hBd, -⟩ := h
  choose f hf using fun w => (connected_induce_iff.1 (hBc w)).1
  refine Finite.of_injective f fun a b hab => ?_
  by_contra h
  exact disjoint_left.1 (hBd h) (hf a) (hab ▸ hf b)

/-! ### Branch sets that cover the graph -/

/-- **Covering branch sets**: a minor `H` with at least one vertex of a finite connected graph `G`
is given by a map from the set of all vertices of `G` onto the vertices of `H` whose fibres induce
connected subgraphs. -/
theorem IsMinorOf.exists_surjective [Finite V] [Nonempty W] (hG : G.Connected)
    (h : IsMinorOf H G) : ∃ φ : V → W, Function.Surjective φ ∧
      (∀ w, (G.induce (φ ⁻¹' {w})).Connected) ∧
        ∀ w w', H.Adj w w' → ∃ v v', φ v = w ∧ φ v' = w' ∧ G.Adj v v' := by
  classical
  let P : Set V → Prop := fun S => ∃ B : W → Set V, (∀ w, (G.induce (B w)).Connected) ∧
    Pairwise (Function.onFun Disjoint B) ∧
      (∀ w w', H.Adj w w' → ∃ v ∈ B w, ∃ v' ∈ B w', G.Adj v v') ∧ ⋃ w, B w = S
  obtain ⟨S, hS⟩ := (toFinite {S | P S}).exists_maximal (by
    obtain ⟨B, h₁, h₂, h₃⟩ := h
    exact ⟨_, B, h₁, h₂, h₃, rfl⟩)
  obtain ⟨B, hBc, hBd, hBe, rfl⟩ := hS.prop
  have huniv : univ ⊆ ⋃ w, B w := by
    have hG' : (G.induce univ).Connected := G.induceUnivIso.connected_iff.2 hG
    obtain ⟨x, hx⟩ := (connected_induce_iff.1 (hBc (Classical.arbitrary W))).1
    refine (connected_induce_iff.1 hG').2 x (mem_univ x) _ (mem_iUnion_of_mem _ hx)
      fun u _ hu v _ huv => ?_
    by_contra hv
    obtain ⟨w, hw⟩ := mem_iUnion.1 hu
    have hvB (w' : W) : v ∉ B w' := fun h => hv (mem_iUnion_of_mem w' h)
    have hsub (w' : W) : B w' ⊆ Function.update B w (B w ∪ {v}) w' := by
      by_cases h : w' = w
      · subst h
        rw [Function.update_self]
        exact subset_union_left
      · rw [Function.update_of_ne h]
    have hv' : v ∈ ⋃ w', Function.update B w (B w ∪ {v}) w' :=
      mem_iUnion_of_mem w (by rw [Function.update_self]; exact Or.inr rfl)
    refine hv (hS.le_of_ge ⟨Function.update B w (B w ∪ {v}), fun w' => ?_, fun a b hab => ?_,
      fun a b hab => ?_, rfl⟩ (iUnion_mono hsub) hv')
    · by_cases h : w' = w
      · subst h
        rw [Function.update_self]
        exact induce_union_connected_of_adj (hBc _) (connected_induce_singleton v) hw rfl huv
      · rw [Function.update_of_ne h]
        exact hBc w'
    · change Disjoint _ _
      by_cases ha : a = w
      · subst ha
        rw [Function.update_self, Function.update_of_ne hab.symm, disjoint_union_left,
          disjoint_singleton_left]
        exact ⟨hBd hab, hvB b⟩
      · by_cases hb : b = w
        · subst hb
          rw [Function.update_self, Function.update_of_ne hab, disjoint_union_right,
            disjoint_singleton_right]
          exact ⟨hBd hab, hvB a⟩
        · rw [Function.update_of_ne ha, Function.update_of_ne hb]
          exact hBd hab
    · obtain ⟨p, hp, q, hq, hpq⟩ := hBe a b hab
      exact ⟨p, hsub a hp, q, hsub b hq, hpq⟩
  choose φ hφ using fun v => mem_iUnion.1 (huniv (mem_univ v))
  have hφ' {v : V} {w : W} (hv : v ∈ B w) : φ v = w := by
    by_contra hw
    exact disjoint_left.1 (hBd hw) (hφ v) hv
  have hfib (w : W) : φ ⁻¹' {w} = B w := by
    ext v
    exact ⟨fun h => h ▸ hφ v, hφ'⟩
  refine ⟨φ, fun w => ?_, fun w => (hfib w).symm ▸ hBc w, fun w w' hw => ?_⟩
  · obtain ⟨x, hx⟩ := (connected_induce_iff.1 (hBc w)).1
    exact ⟨x, hφ' hx⟩
  · obtain ⟨v, hv, v', hv', hvv⟩ := hBe w w' hw
    exact ⟨v, v', hφ' hv, hφ' hv', hvv⟩

/-! ### Sets for the vertices and sets for the edges -/

/-- **A criterion for minors with connected sets for the edges.** Let `A w` be pairwise disjoint
connected sets of vertices of `G` for the vertices `w` of `H`, and `C e` pairwise disjoint connected
sets for the edges `e` of `H`. If `C e` meets `A w` for the two ends `w` of `e` and is disjoint from
the other sets `A w`, then `H` is a minor of `G`. -/
theorem isMinorOf_of_connectors {A : W → Set V} {C : H.edgeSet → Set V}
    (hA : ∀ w, (G.induce (A w)).Connected) (hC : ∀ e, (G.induce (C e)).Connected)
    (hAd : Pairwise (Function.onFun Disjoint A)) (hCd : Pairwise (Function.onFun Disjoint C))
    (h₁ : ∀ e : H.edgeSet, ∀ w ∈ e.1, (A w ∩ C e).Nonempty)
    (h₂ : ∀ e : H.edgeSet, ∀ w ∉ e.1, Disjoint (A w) (C e)) : IsMinorOf H G := by
  classical
  -- the edges are directed from `t e` to `h e`; `D e` is a connected part of `C e` that meets
  -- `A (t e)`, avoids `A (h e)` and has a neighbour in it
  let t : H.edgeSet → W := fun e => (Quot.out e.1).1
  let h : H.edgeSet → W := fun e => (Quot.out e.1).2
  have hth (e : H.edgeSet) : s(t e, h e) = e.1 := Quot.out_eq e.1
  have hne (e : H.edgeSet) : t e ≠ h e := fun hn => H.loopless.irrefl (h e) (by
    have := e.2
    rwa [← hth e, hn] at this)
  have hte (e : H.edgeSet) : t e ∈ e.1 := hth e ▸ Sym2.mem_mk_left _ _
  have hhe (e : H.edgeSet) : h e ∈ e.1 := hth e ▸ Sym2.mem_mk_right _ _
  have key (e : H.edgeSet) : ∃ D ⊆ C e, Disjoint D (A (h e)) ∧
      (G.induce (A (t e) ∪ D)).Connected ∧ ∃ x ∈ A (t e) ∪ D, ∃ y ∈ A (h e), G.Adj x y := by
    obtain ⟨x, hxA, hxC⟩ := h₁ e _ (hte e)
    obtain ⟨y, hyA, hyC⟩ := h₁ e _ (hhe e)
    have hxh : x ∉ A (h e) := fun h' => disjoint_left.1 (hAd (hne e)) hxA h'
    -- the vertices reached from `x` in `C e` outside of `A (h e)`
    let R : Set V := {z | ∃ D ⊆ C e, x ∈ D ∧ z ∈ D ∧ Disjoint D (A (h e)) ∧
      (G.induce D).Connected}
    have hxR : x ∈ R := ⟨{x}, singleton_subset_iff.2 hxC, rfl, rfl, disjoint_singleton_left.2 hxh,
      connected_induce_singleton x⟩
    by_cases hcl : ∃ z ∈ R, ∃ y ∈ A (h e), G.Adj z y
    · obtain ⟨z, ⟨D, hD, hxD, hzD, hDd, hDc⟩, y, hy, hzy⟩ := hcl
      exact ⟨D, hD, hDd, SimpleGraph.induce_union_connected (hA _).preconnected hDc.preconnected
        ⟨x, hxA, hxD⟩, z, Or.inr hzD, y, hy, hzy⟩
    · push Not at hcl
      have := (connected_induce_iff.1 (hC e)).2 x hxC R hxR ?_ hyC
      · obtain ⟨D, -, -, hyD, hDd, -⟩ := this
        exact (disjoint_left.1 hDd hyD hyA).elim
      · rintro u hu ⟨D, hD, hxD, huD, hDd, hDc⟩ v hv huv
        have hvA : v ∉ A (h e) := fun h' => hcl u ⟨D, hD, hxD, huD, hDd, hDc⟩ v h' huv
        exact ⟨D ∪ {v}, union_subset hD (singleton_subset_iff.2 hv), Or.inl hxD, Or.inr rfl,
          disjoint_union_left.2 ⟨hDd, disjoint_singleton_left.2 hvA⟩,
          induce_union_connected_of_adj hDc (connected_induce_singleton v) huD rfl huv⟩
  choose D hDC hDA hDc hDe using key
  let B : W → Set V := fun w => A w ∪ ⋃ e, ⋃ _ : t e = w, D e
  have hAB (w : W) : A w ⊆ B w := subset_union_left
  have hDB (e : H.edgeSet) : D e ⊆ B (t e) := fun x hx =>
    Or.inr (mem_iUnion₂.2 ⟨e, rfl, hx⟩)
  have hAD {w : W} {e : H.edgeSet} (hw : t e ≠ w) : Disjoint (A w) (D e) := by
    by_cases h' : w = h e
    · exact h' ▸ (hDA e).symm
    · refine (h₂ e w fun hwe => ?_).mono_right (hDC e)
      rw [← hth e, Sym2.mem_iff] at hwe
      exact hwe.elim (fun h => hw h.symm) h'
  refine ⟨B, fun w => ?_, fun w w' hw => ?_, fun w w' hw => ?_⟩
  · obtain ⟨⟨x, hx⟩, hxA⟩ := connected_induce_iff.1 (hA w)
    refine SimpleGraph.induce_connected_of_patches x (Or.inl hx) fun {y} hy => ?_
    rcases hy with hy | hy
    · exact ⟨A w, hAB w, hx, hy, (hA w).preconnected _ _⟩
    · obtain ⟨e, rfl, hy'⟩ := mem_iUnion₂.1 hy
      exact ⟨A (t e) ∪ D e, union_subset (hAB _) (hDB e), Or.inl hx, Or.inr hy',
        (hDc e).preconnected _ _⟩
  · change Disjoint (A w ∪ _) (A w' ∪ _)
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hAd hw, ?_⟩, ?_, ?_⟩
    · exact disjoint_iUnion₂_right.2 fun e he => hAD (he ▸ hw.symm)
    · exact disjoint_iUnion₂_left.2 fun e he => (hAD (he ▸ hw)).symm
    · refine disjoint_iUnion₂_left.2 fun e he => disjoint_iUnion₂_right.2 fun e' he' => ?_
      exact (hCd fun h => hw (he.symm.trans ((congrArg t h).trans he'))).mono (hDC e) (hDC e')
  · let e : H.edgeSet := ⟨s(w, w'), hw⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hDe e
    have hx' : x ∈ B (t e) := hx.elim (fun h => hAB _ h) fun h => hDB e h
    have hy' : y ∈ B (h e) := hAB _ hy
    rcases Sym2.eq_iff.1 (hth e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨x, h₁ ▸ hx', y, h₂ ▸ hy', hxy⟩
    · exact ⟨y, h₂ ▸ hy', x, h₁ ▸ hx', hxy.symm⟩

end TopComb
