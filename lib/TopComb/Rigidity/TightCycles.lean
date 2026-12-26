module

public import TopComb.Rigidity.CliqueTrees
public import TopComb.Rigidity.Fogelsanger

/-!
# Minimal cycles with the smallest number of edges

By Fogelsanger's theorem the graph of a minimal cycle on sets with `d ≥ 3` elements has at least
`d n - C(d + 1, 2)` edges, where `n` is the number of its vertices. For `d ≥ 4` this file determines
the graphs with equality.

* `TopComb.Rigidity.isDTree_of_isMinimalChain`: **if the graph of a minimal cycle on sets with
  `d ≥ 4` elements has `d n - C(d + 1, 2)` edges, then it is a `d`-tree**: it arises from a complete
  graph on `d` vertices by successively adding vertices whose neighbours are `d` pairwise adjacent
  vertices.

The proof is by induction on the number of vertices. Let `uv` be an edge. The cycle is a sum of
lifts of minimal cycles in the contraction of `uv` and of boundaries of simplices. If each lift has
fewer vertices than the cycle, then the graph is a union of `d`-trees, and hence a `d`-tree.
Otherwise a lift has the same vertices, and a count of edges shows that `u` and `v` have at most
`d - 1` common neighbours. If this is the case for all edges, then the bound for the graphs of the
links shows that some vertex has exactly `d` neighbours, which are pairwise adjacent, and the
induction applies to the contraction of an edge at it.

## References

* J. Cruickshank, B. Jackson and S. Tanigawa, *Global rigidity of triangulated manifolds*,
  arXiv:2204.02503.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Rigidity

variable {V : Type*}

/-! ### Trees of simplices and maps of graphs -/

section Map

variable [DecidableEq V] {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- The notion of a `d`-tree depends on the edges in the given set only. -/
theorem IsDTree.congr {G H : SimpleGraph V} {S : Finset V} (h : IsDTree G d S)
    (hGH : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ H.Adj a b) : IsDTree H d S := by
  obtain ⟨Q, hQ, hadj, h⟩ := h
  have key : ∀ T, IsTreeOver G d Q T → (∀ a ∈ T, ∀ b ∈ T, G.Adj a b ↔ H.Adj a b) →
      IsTreeOver H d Q T := by
    intro T hT
    induction hT with
    | refl => exact fun _ => .refl
    | @add T w hT hw hc hcl ih =>
      intro hGH
      have hN : neighborsIn H T w = neighborsIn G T w := by
        ext a
        rw [mem_neighborsIn, mem_neighborsIn]
        exact and_congr_right fun ha =>
          (hGH w (Finset.mem_insert_self w T) a (Finset.mem_insert_of_mem ha)).symm
      refine (ih fun a ha b hb => hGH a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb)).add hw (by rw [hN, hc]) ?_
      rw [hN]
      exact fun a ha b hb hab => (hGH a (Finset.mem_insert_of_mem (neighborsIn_subset ha)) b
        (Finset.mem_insert_of_mem (neighborsIn_subset hb))).mp (hcl a ha b hb hab)
  exact ⟨Q, hQ, fun a ha b hb hab => (hGH a (h.subset ha) b (h.subset hb)).mp (hadj a ha b hb hab),
    key S h hGH⟩

omit [DecidableEq V] [DecidableEq W] in
theorem neighborsIn_map (e : W ↪ V) (he : ∀ a b, H.Adj a b ↔ G.Adj (e a) (e b)) (S : Finset W)
    (w : W) : neighborsIn G (S.map e) (e w) = (neighborsIn H S w).map e := by
  ext a
  rw [mem_neighborsIn, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h⟩
    exact ⟨b, mem_neighborsIn.mpr ⟨hb, (he w b).mpr h⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hb, h⟩ := mem_neighborsIn.mp hb
    exact ⟨⟨b, hb, rfl⟩, (he w b).mp h⟩

omit [DecidableEq V] [DecidableEq W] in
theorem adjacentPairs_map (e : W ↪ V) (he : ∀ a b, H.Adj a b ↔ G.Adj (e a) (e b)) (S : Finset W) :
    adjacentPairs G (S.map e) = adjacentPairs H S := by
  rw [adjacentPairs_eq_sum, adjacentPairs_eq_sum, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by rw [neighborsIn_map e he, Finset.card_map]

theorem IsDTree.map (e : W ↪ V) (he : ∀ a b, H.Adj a b ↔ G.Adj (e a) (e b)) {S : Finset W}
    (h : IsDTree H d S) : IsDTree G d (S.map e) := by
  have hcl : ∀ Q : Finset W, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → H.Adj a b) →
      ∀ a ∈ Q.map e, ∀ b ∈ Q.map e, a ≠ b → G.Adj a b := by
    intro Q hQ a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact (he a' b').mp (hQ a' ha' b' hb' fun h => hab (by rw [h]))
  obtain ⟨Q, hQ, hadj, h⟩ := h
  refine ⟨Q.map e, by rw [Finset.card_map, hQ], hcl Q hadj, ?_⟩
  induction h with
  | refl => exact .refl
  | @add S w hS hw hc hadj ih =>
    rw [Finset.map_insert]
    exact ih.add (fun h => hw ((Finset.mem_map' e).mp h))
      (by rw [neighborsIn_map e he, Finset.card_map, hc])
      (by rw [neighborsIn_map e he]; exact hcl _ hadj)

end Map

/-! ### Links of cycles -/

section Link

variable [LinearOrder V] {d : ℕ} {x : Finset V →₀ ZMod 2}

/-- A face of a cycle modulo two is a face of a minimal cycle that is supported on faces of the
cycle. -/
theorem exists_isMinimalChain_mem {c : Finset V →₀ ZMod 2} (hd : ∀ s ∈ c.support, s.card = d)
    (hc : bd (ZMod 2) c = 0) {s : Finset V} (hs : s ∈ c.support) :
    ∃ z, IsMinimalChain d z ∧ z.support ⊆ c.support ∧ s ∈ z.support := by
  by_contra hcon
  push Not at hcon
  have hle : Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ c.support} ≤
      LinearMap.ker (Finsupp.lapply (R := ZMod 2) s) :=
    Submodule.span_le.mpr fun z hz => Finsupp.notMem_support_iff.mp (hcon z hz.1 hz.2)
  exact Finsupp.mem_support_iff.mp hs (hle (mem_span_isMinimalChain c hd hc))

/-- The faces `s - v`, where `s` runs through the faces that contain `v`, form a cycle. Hence each
face that contains `v` gives a face of a minimal cycle in the link of `v`. -/
theorem IsMinimalChain.exists_link (hx : IsMinimalChain (d + 1) x) {v : V} {s : Finset V}
    (hs : s ∈ x.support) (hv : v ∈ s) :
    ∃ z, IsMinimalChain d z ∧ s.erase v ∈ z.support ∧ ∀ t ∈ z.support, v ∉ t ∧
      insert v t ∈ x.support := by
  let F : Finset (Finset V) := (x.support.filter (v ∈ ·)).image fun s => s.erase v
  have hF : ∀ t, t ∈ F ↔ v ∉ t ∧ insert v t ∈ x.support := by
    intro t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hv⟩ := Finset.mem_filter.mp hs
      exact ⟨Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨insert v t, Finset.mem_filter.mpr ⟨h2, Finset.mem_insert_self v t⟩,
        Finset.erase_insert h1⟩
  let c : Finset V →₀ ZMod 2 := Finsupp.indicator F fun _ _ => 1
  have hsupp : c.support = F := by
    ext s
    rw [Finsupp.mem_support_iff]
    by_cases hs : s ∈ F
    · simp [c, hs]
    · simp [c, hs]
  have hcard : ∀ t ∈ c.support, t.card = d := by
    intro t ht
    obtain ⟨h1, h2⟩ := (hF t).mp (hsupp ▸ ht)
    have := hx.card_eq _ h2
    rw [Finset.card_insert_of_notMem h1] at this
    omega
  have hbd : bd (ZMod 2) c = 0 := by
    refine (bd_eq_zero_iff hcard).mpr fun r hr => ?_
    rw [hsupp]
    by_cases hvr : v ∈ r
    · rw [Finset.card_eq_zero.mpr]
      · exact Even.zero
      · exact Finset.filter_eq_empty_iff.mpr fun t ht hrt => ((hF t).mp ht).1 (hrt hvr)
    · have h := (bd_eq_zero_iff hx.card_eq).mp hx.bd_eq_zero (insert v r)
        (by rw [Finset.card_insert_of_notMem hvr, hr])
      convert h using 1
      refine Finset.card_bij (fun t _ => insert v t) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
        fun s hs => ?_
      · obtain ⟨ht, hrt⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨((hF t).mp ht).2, Finset.insert_subset_insert v hrt⟩
      · rw [← Finset.erase_insert ((hF t).mp (Finset.mem_filter.mp ht).1).1, h,
          Finset.erase_insert ((hF t').mp (Finset.mem_filter.mp ht').1).1]
      · obtain ⟨hs, hrs⟩ := Finset.mem_filter.mp hs
        have hvs : v ∈ s := hrs (Finset.mem_insert_self v r)
        refine ⟨s.erase v, Finset.mem_filter.mpr ⟨(hF _).mpr ⟨Finset.notMem_erase v s, by
          rwa [Finset.insert_erase hvs]⟩, fun a ha => Finset.mem_erase.mpr
            ⟨ne_of_mem_of_not_mem ha hvr, hrs (Finset.mem_insert_of_mem ha)⟩⟩,
              Finset.insert_erase hvs⟩
  obtain ⟨z, hz, hzc, hsz⟩ := exists_isMinimalChain_mem hcard hbd (s := s.erase v)
    (by rw [hsupp, hF, Finset.insert_erase hv]; exact ⟨Finset.notMem_erase v s, hs⟩)
  exact ⟨z, hz, hsz, fun t ht => (hF t).mp (hsupp ▸ hzc ht)⟩

end Link

/-! ### Gluing -/

/-- Let `P` be a property of finite sets of vertices that is preserved by unions of sets with at
least `d` common elements. If a minimal cycle is a sum of cycles, each of which has its vertices in
a set with the property, then the vertices of the minimal cycle lie in a set with the property. -/
theorem IsMinimalChain.exists_superset [LinearOrder V] [Finite V] {d : ℕ} {x : Finset V →₀ ZMod 2}
    (hx : IsMinimalChain d x) {P : Finset V → Prop}
    (hP : ∀ S T, P S → P T → d ≤ (S ∩ T).card → P (S ∪ T)) {R : Set (Finset V →₀ ZMod 2)}
    (hR : ∀ z ∈ R, bd (ZMod 2) z = 0 ∧ (∀ s ∈ z.support, s.card = d) ∧
      ∃ T, P T ∧ ∀ s ∈ z.support, s ⊆ T) (h : x ∈ Submodule.span (ZMod 2) R) :
    ∃ T, P T ∧ ∀ s ∈ x.support, s ⊆ T := by
  classical
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  obtain ⟨z, hzR, hz₀⟩ : ∃ z ∈ R, s₀ ∈ z.support := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span (ZMod 2) R ≤ LinearMap.ker (Finsupp.lapply (R := ZMod 2) s₀) :=
      Submodule.span_le.mpr fun z hz => Finsupp.notMem_support_iff.mp (hcon z hz)
    exact Finsupp.mem_support_iff.mp hs₀ (hle h)
  obtain ⟨-, -, T₀, hPT₀, hT₀⟩ := hR z hzR
  -- a maximal set with the property
  obtain ⟨T, hT₀T, hT⟩ := (Set.toFinite {T | P T}).exists_le_maximal hPT₀
  refine ⟨T, hT.prop, ?_⟩
  have key : ∀ z ∈ Submodule.span (ZMod 2) R, bd (ZMod 2) (z.filter (· ⊆ T)) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => rw [Finsupp.filter_zero, map_zero]
    | add y z _ _ hy hz => rw [Finsupp.filter_add, map_add, hy, hz, add_zero]
    | smul a z _ hz => rw [Finsupp.filter_smul, map_smul, hz, smul_zero]
    | mem z hz =>
      obtain ⟨hbz, hcard, T', hPT', hT'⟩ := hR z hz
      by_cases hTT : T' ⊆ T
      · rw [(Finsupp.filter_eq_self_iff _ _).mpr, hbz]
        exact fun s hs => (hT' s (Finsupp.mem_support_iff.mpr hs)).trans hTT
      · rw [(Finsupp.filter_eq_zero_iff _ _).mpr, map_zero]
        intro s hs
        by_contra hs0
        have hs' := Finsupp.mem_support_iff.mpr hs0
        refine hTT (Finset.subset_union_right.trans (hT.le_of_ge (hP T T' hT.prop hPT' ?_)
          Finset.subset_union_left))
        rw [← hcard s hs']
        exact Finset.card_le_card (Finset.subset_inter hs (hT' s hs'))
  have hP₀ : s₀ ⊆ T := (hT₀ s₀ hz₀).trans hT₀T
  have hfil : x.filter (· ⊆ T) = x := by
    refine hx.eq_of_subset _ (fun h0 => ?_) (fun s hs => (mem_support_filter hs).1) (key x h)
    have := DFunLike.congr_fun h0 s₀
    rw [Finsupp.filter_apply_pos (· ⊆ T) x hP₀] at this
    exact Finsupp.mem_support_iff.mp hs₀ this
  exact fun s hs => (Finsupp.filter_eq_self_iff _ _).mp hfil s (Finsupp.mem_support_iff.mp hs)

/-! ### Tight cycles -/

section Tight

variable [LinearOrder V] {d : ℕ}

/-- The finite set of vertices of a chain. -/
noncomputable def chainVertices (x : Finset V →₀ ZMod 2) : Finset V :=
  (finite_vertexSet x.support).toFinset

omit [LinearOrder V] in
theorem coe_chainVertices (x : Finset V →₀ ZMod 2) :
    (chainVertices x : Set V) = vertexSet (x.support : Set (Finset V)) :=
  Set.Finite.coe_toFinset _

omit [LinearOrder V] in
theorem mem_chainVertices {x : Finset V →₀ ZMod 2} {a : V} :
    a ∈ chainVertices x ↔ ∃ s ∈ x.support, a ∈ s := Set.Finite.mem_toFinset _

theorem IsMinimalChain.le_card_chainVertices {x : Finset V →₀ ZMod 2} (hx : IsMinimalChain d x) :
    d ≤ (chainVertices x).card := by
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  rw [← hx.card_eq s hs]
  exact Finset.card_le_card fun a ha => mem_chainVertices.mpr ⟨s, hs, ha⟩

theorem IsMinimalChain.two_mul_card_le [Finite V] {x : Finset V →₀ ZMod 2} (hx : IsMinimalChain d x)
    (hd : 3 ≤ d) : 2 * d * (chainVertices x).card ≤
      adjacentPairs (facetGraph (x.support : Set (Finset V))) (chainVertices x) + d * (d + 1) := by
  have h := genericallyRigid_of_isMinimalChain (K := ℚ) hd hx
  rw [← coe_chainVertices] at h
  exact h.two_mul_card_le

/-- **The bound for the number of common neighbours.** Let `uv` be an edge of a tight minimal cycle
such that some lift of a cycle in the contraction of `uv` has the same vertices as the cycle. Then
`u` and `v` have at most `d - 1` common neighbours, and the cycle in the contraction has all
vertices except `u`. -/
theorem IsEdgeLift.card_commonNeighbors_le [Finite V] (hd : 3 ≤ d) {x c z : Finset V →₀ ZMod 2}
    {u v : V}
    (huv : (facetGraph (x.support : Set (Finset V))).Adj u v) (hc : IsMinimalChain d c)
    (hz : IsEdgeLift d x u v c z) (hzx : chainVertices z = chainVertices x)
    (ht : adjacentPairs (facetGraph (x.support : Set (Finset V))) (chainVertices x) + d * (d + 1) ≤
      2 * d * (chainVertices x).card) :
    chainVertices c = (chainVertices x).erase u ∧
      (neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) u ∩
        neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x)
          v).card + 1 ≤ d := by
  set G := facetGraph (x.support : Set (Finset V)) with hG
  set H := facetGraph (c.support : Set (Finset V)) with hH
  set S := chainVertices x with hS
  have hne : u ≠ v := huv.1
  obtain ⟨-, s₀, hs₀, hu₀, hv₀⟩ := huv
  have huS : u ∈ S := mem_chainVertices.mpr ⟨s₀, hs₀, hu₀⟩
  have hvS : v ∈ S := mem_chainVertices.mpr ⟨s₀, hs₀, hv₀⟩
  have hGuv : G.Adj u v := ⟨hne, s₀, hs₀, hu₀, hv₀⟩
  have hcS : chainVertices c = S.erase u := by
    have h1 := hz.vertexSet_eq hne
    have h2 := hz.notMem_vertexSet hne
    rw [← coe_chainVertices, ← coe_chainVertices, hzx, ← Finset.coe_insert, Finset.coe_inj] at h1
    rw [← coe_chainVertices, Finset.mem_coe] at h2
    rw [h1, Finset.erase_insert h2]
  refine ⟨hcS, ?_⟩
  -- count the edges at `u` and `v`
  set S' := (S.erase u).erase v with hS'
  have hvS' : v ∉ S' := Finset.notMem_erase _ _
  have hvS'' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, hvS⟩
  have hSv : insert v S' = S.erase u := Finset.insert_erase hvS''
  have hSu : insert u (S.erase u) = S := Finset.insert_erase huS
  have e1 : adjacentPairs G S = adjacentPairs G (S.erase u) + 2 *
      (neighborsIn G (S.erase u) u).card := by
    conv_lhs => rw [← hSu]
    exact adjacentPairs_insert (Finset.notMem_erase u S)
  have e2 : adjacentPairs G (S.erase u) = adjacentPairs G S' + 2 * (neighborsIn G S' v).card := by
    rw [← hSv]
    exact adjacentPairs_insert hvS'
  have e3 : adjacentPairs H (S.erase u) = adjacentPairs H S' + 2 * (neighborsIn H S' v).card := by
    rw [← hSv]
    exact adjacentPairs_insert hvS'
  have e4 : neighborsIn G (S.erase u) u = insert v (neighborsIn G S' u) := by
    ext a
    rw [Finset.mem_insert, mem_neighborsIn, mem_neighborsIn, ← hSv, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ha, h⟩
      · exact .inl rfl
      · exact .inr ⟨ha, h⟩
    · rintro (rfl | ⟨ha, h⟩)
      · exact ⟨.inl rfl, hGuv⟩
      · exact ⟨.inr ha, h⟩
  rw [e4, Finset.card_insert_of_notMem fun h => hvS' (neighborsIn_subset h)] at e1
  have hadj : ∀ {a b}, H.Adj a b → G.Adj a b ∨ (a = v ∧ G.Adj u b) ∨ (b = v ∧ G.Adj a u) := fun h =>
    (hz.adj_or h).imp hz.facetGraph_le
      (Or.imp (And.imp_right hz.facetGraph_le) (And.imp_right hz.facetGraph_le))
  have e5 : adjacentPairs H S' ≤ adjacentPairs G S' := by
    refine adjacentPairs_mono fun a ha b hb hab => ?_
    rcases hadj hab with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd ha hvS'
    · exact absurd hb hvS'
  have e6 : neighborsIn H S' v ⊆ neighborsIn G S' u ∪ neighborsIn G S' v := by
    intro a ha
    obtain ⟨ha, hva⟩ := mem_neighborsIn.mp ha
    rcases hadj hva with h | ⟨-, h⟩ | ⟨rfl, -⟩
    · exact Finset.mem_union_right _ (mem_neighborsIn.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_left _ (mem_neighborsIn.mpr ⟨ha, h⟩)
    · exact absurd ha hvS'
  have e7 := Finset.card_le_card e6
  have e8 := Finset.card_union_add_card_inter (neighborsIn G S' u) (neighborsIn G S' v)
  have e9 : neighborsIn G S u ∩ neighborsIn G S v ⊆ neighborsIn G S' u ∩ neighborsIn G S' v := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
    obtain ⟨h0, h1⟩ := mem_neighborsIn.mp h1
    obtain ⟨-, h2⟩ := mem_neighborsIn.mp h2
    have h3 : a ∈ S' := Finset.mem_erase.mpr ⟨h2.ne.symm, Finset.mem_erase.mpr ⟨h1.ne.symm, h0⟩⟩
    exact Finset.mem_inter.mpr ⟨mem_neighborsIn.mpr ⟨h3, h1⟩, mem_neighborsIn.mpr ⟨h3, h2⟩⟩
  have e10 := Finset.card_le_card e9
  have e11 := hc.two_mul_card_le hd
  rw [hcS, ← hH] at e11
  have e12 : 2 * d * S.card = 2 * d * (S.erase u).card + 2 * d := by
    rw [← Finset.card_erase_add_one huS, mul_add, mul_one]
  omega

/-- If any two adjacent vertices of a tight minimal cycle on sets with `d ≥ 4` elements have at most
`d - 1` common neighbours, then some vertex has exactly `d` neighbours, and these are pairwise
adjacent. -/
theorem IsMinimalChain.exists_simplicial [Finite V] (hd : 4 ≤ d) {x : Finset V →₀ ZMod 2}
    (hx : IsMinimalChain d x)
    (ht : adjacentPairs (facetGraph (x.support : Set (Finset V))) (chainVertices x) + d * (d + 1) ≤
      2 * d * (chainVertices x).card)
    (hcom : ∀ u v, (facetGraph (x.support : Set (Finset V))).Adj u v →
      (neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) u ∩
        neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) v).card + 1 ≤ d) :
    ∃ v ∈ chainVertices x,
      (neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) v).card = d ∧
      ∀ a ∈ neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) v,
        ∀ b ∈ neighborsIn (facetGraph (x.support : Set (Finset V))) (chainVertices x) v, a ≠ b →
          (facetGraph (x.support : Set (Finset V))).Adj a b := by
  set G := facetGraph (x.support : Set (Finset V)) with hG
  set S := chainVertices x with hS
  -- a vertex with less than `2 d` neighbours
  obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, (neighborsIn G S v).card < 2 * d := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_nsmul_le_sum S _ _ hcon
    rw [← adjacentPairs_eq_sum, smul_eq_mul, mul_comm] at h1
    have : 0 < d * (d + 1) := by positivity
    omega
  -- the neighbours of `v` lie in cliques with `d` elements that contain the common neighbours
  have hblock : ∀ u ∈ neighborsIn G S v, ∃ B : Finset V, B.card = d ∧ u ∈ B ∧
      B ⊆ neighborsIn G S v ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) ∧
      ∀ a ∈ B, ∀ b ∈ neighborsIn G S v, G.Adj a b → b ∈ B := by
    intro u hu
    obtain ⟨-, hne, s, hs, hvs, hus⟩ := mem_neighborsIn.mp hu
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    obtain ⟨z, hz, hsz, hzx⟩ := hx.exists_link hs hvs
    set B := chainVertices z with hB
    have huB : u ∈ B := mem_chainVertices.mpr ⟨_, hsz, Finset.mem_erase.mpr ⟨hne.symm, hus⟩⟩
    have hBN : B ⊆ neighborsIn G S v := by
      intro a ha
      obtain ⟨t, ht, hat⟩ := mem_chainVertices.mp ha
      obtain ⟨hvt, htx⟩ := hzx t ht
      exact mem_neighborsIn.mpr ⟨mem_chainVertices.mpr ⟨_, htx, Finset.mem_insert_of_mem hat⟩,
        (ne_of_mem_of_not_mem hat hvt).symm, _, htx, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem hat⟩
    let H := facetGraph (z.support : Set (Finset V))
    have hHG : ∀ {a b}, H.Adj a b → G.Adj a b := fun ⟨hab, t, ht, hat, hbt⟩ =>
      ⟨hab, _, (hzx t ht).2, Finset.mem_insert_of_mem hat, Finset.mem_insert_of_mem hbt⟩
    have hdeg : ∀ a ∈ B, neighborsIn H B a ⊆ neighborsIn G S a ∩ neighborsIn G S v ∧
        (neighborsIn G S a ∩ neighborsIn G S v).card ≤ m := by
      intro a ha
      have hva := (mem_neighborsIn.mp (hBN ha)).2
      refine ⟨fun b hb => ?_, by have := hcom a v hva.symm; omega⟩
      obtain ⟨hb, hab⟩ := mem_neighborsIn.mp hb
      exact Finset.mem_inter.mpr ⟨mem_neighborsIn.mpr ⟨(mem_neighborsIn.mp (hBN hb)).1, hHG hab⟩,
        hBN hb⟩
    have hdeg' : ∀ a ∈ B, (neighborsIn H B a).card ≤ m := fun a ha =>
      (Finset.card_le_card (hdeg a ha).1).trans (hdeg a ha).2
    have h1 := hz.two_mul_card_le (by omega)
    have h2 : adjacentPairs H B ≤ B.card * m := by
      rw [adjacentPairs_eq_sum]
      exact Finset.sum_le_card_nsmul _ _ _ hdeg'
    -- the cycle has at least `m + 1` vertices
    have hBm : m + 1 ≤ B.card := by
      obtain ⟨w, hw⟩ : (s.erase v).Nonempty := ⟨u, Finset.mem_erase.mpr ⟨hne.symm, hus⟩⟩
      obtain ⟨t, ht, hts, w', hw', hww⟩ := exists_ne_of_bd_eq_zero hz.bd_eq_zero hsz hw
      by_contra hlt
      have h3 : ∀ t ∈ z.support, t = B := fun t ht => Finset.eq_of_subset_of_card_le
        (fun a ha => mem_chainVertices.mpr ⟨t, ht, ha⟩) (by rw [hz.card_eq t ht]; omega)
      exact hts ((h3 t ht).trans (h3 _ hsz).symm)
    have hBcard : B.card = m + 1 := by
      have h3 : 2 * m * B.card ≤ B.card * m + m * (m + 1) := h1.trans (Nat.add_le_add_right h2 _)
      have h4 : m * B.card ≤ m * (m + 1) := by linarith
      exact le_antisymm (Nat.le_of_mul_le_mul_left h4 (by omega)) hBm
    have hdeg'' : ∀ a ∈ B, (neighborsIn H B a).card = m := by
      have h5 : ∑ a ∈ B, (neighborsIn H B a).card = ∑ a ∈ B, m := by
        refine le_antisymm (Finset.sum_le_sum hdeg') ?_
        rw [← adjacentPairs_eq_sum, Finset.sum_const, smul_eq_mul]
        change 2 * m * B.card ≤ adjacentPairs H B + m * (m + 1) at h1
        rw [hBcard] at h1 ⊢
        linarith
      exact (Finset.sum_eq_sum_iff_of_le hdeg').mp h5
    refine ⟨B, hBcard, huB, hBN, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · have h6 : neighborsIn H B a = B.erase a := by
        refine Finset.eq_of_subset_of_card_le (fun c hc => Finset.mem_erase.mpr
          ⟨(mem_neighborsIn.mp hc).2.1.symm, neighborsIn_subset hc⟩) ?_
        rw [hdeg'' a ha, Finset.card_erase_of_mem ha, hBcard]
        rfl
      have h7 : b ∈ neighborsIn H B a := by
        rw [h6]
        exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      exact hHG (mem_neighborsIn.mp h7).2
    · have h6 := Finset.eq_of_subset_of_card_le (hdeg a ha).1
        (by rw [hdeg'' a ha]; exact (hdeg a ha).2)
      have h7 : b ∈ neighborsIn G S a ∩ neighborsIn G S v :=
        Finset.mem_inter.mpr ⟨mem_neighborsIn.mpr ⟨(mem_neighborsIn.mp hb).1, hab⟩, hb⟩
      rw [← h6] at h7
      exact neighborsIn_subset h7
  obtain ⟨s, hs, hvs⟩ := mem_chainVertices.mp hvS
  obtain ⟨u, hu⟩ : (s.erase v).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hvs, hx.card_eq s hs]; omega)
  obtain ⟨huv, hus⟩ := Finset.mem_erase.mp hu
  obtain ⟨B, hB, -, hBN, hBcl, hBcom⟩ := hblock u (mem_neighborsIn.mpr
    ⟨mem_chainVertices.mpr ⟨s, hs, hus⟩, huv.symm, s, hs, hvs, hus⟩)
  have hBeq : B = neighborsIn G S v := by
    refine Finset.Subset.antisymm hBN fun u' hu' => ?_
    by_contra hu'B
    obtain ⟨B', hB', hu'B', hB'N, hB'cl, hB'com⟩ := hblock u' hu'
    have hdis : Disjoint B B' := Finset.disjoint_left.mpr fun a ha ha' =>
      hu'B (hBcom a ha u' hu' (hB'cl a ha' u' hu'B' (ne_of_mem_of_not_mem ha hu'B)))
    have h1 := Finset.card_le_card (Finset.union_subset hBN hB'N)
    rw [Finset.card_union_of_disjoint hdis] at h1
    omega
  exact ⟨v, hvS, hBeq ▸ hB, hBeq ▸ hBcl⟩

/-- **Minimal cycles with the smallest number of edges.** If the graph of a minimal cycle on sets
with `d ≥ 4` elements has at most `d n - C(d + 1, 2)` edges, where `n` is the number of vertices,
then the graph is a `d`-tree. -/
theorem isDTree_of_isMinimalChain [Finite V] (hd : 4 ≤ d) {x : Finset V →₀ ZMod 2}
    (hx : IsMinimalChain d x)
    (ht : adjacentPairs (facetGraph (x.support : Set (Finset V))) (chainVertices x) + d * (d + 1) ≤
      2 * d * (chainVertices x).card) :
    IsDTree (facetGraph (x.support : Set (Finset V))) d (chainVertices x) := by
  induction hn : (chainVertices x).card using Nat.strong_induction_on generalizing x with
    | _ n ih => ?_
  subst hn
  set G := facetGraph (x.support : Set (Finset V)) with hG
  set S := chainVertices x with hS
  have hsp : IsSparse G d S := by
    have h := genericallyRigid_of_isMinimalChain (K := ℚ) (by omega) hx
    rw [← coe_chainVertices] at h
    exact isSparse_of_genericallyRigid h ht
  -- cycles with fewer vertices
  have hsmall : ∀ z, IsMinimalChain d z → chainVertices z ⊆ S →
      (∀ a ∈ chainVertices z, ∀ b ∈ chainVertices z,
        (facetGraph (z.support : Set (Finset V))).Adj a b → G.Adj a b) →
      (chainVertices z).card < S.card → IsDTree G d (chainVertices z) := by
    intro z hz hzS hzG hlt
    have h1 := hz.two_mul_card_le (by omega)
    have h2 := hsp _ hzS hz.le_card_chainVertices
    have h3 := adjacentPairs_mono hzG
    refine (ih _ hlt hz (by omega) rfl).congr fun a ha b hb => ⟨hzG a ha b hb, fun h => ?_⟩
    exact adj_of_adjacentPairs_le hzG (by omega) ha hb h
  by_contra hcon
  -- each edge has a lift with the same vertices
  have hlift : ∀ u v, G.Adj u v → ∃ c z, IsMinimalChain d c ∧ IsEdgeLift d x u v c z ∧
      chainVertices z = S := by
    rintro u v ⟨huv, s₀, hs₀, hu₀, hv₀⟩
    by_contra hno
    push Not at hno
    let P : Finset V → Prop := fun T => T ⊆ S ∧ IsDTree G d T
    have hR : ∀ z ∈ {z | ∃ c, IsMinimalChain d c ∧ IsEdgeLift d x u v c z} ∪
        {z | ∃ s ∈ x.support, u ∈ s ∧ v ∉ s ∧ insert v (s.erase u) ∈ x.support ∧
          z = bdFace (ZMod 2) (insert v s)}, bd (ZMod 2) z = 0 ∧ (∀ s ∈ z.support, s.card = d) ∧
        ∃ T, P T ∧ ∀ s ∈ z.support, s ⊆ T := by
      rintro z (⟨c, hc, hz⟩ | ⟨s, hs, hus, hvs, hs', rfl⟩)
      · have hzS : chainVertices z ⊆ S := by
          rw [← Finset.coe_subset, coe_chainVertices, coe_chainVertices]
          exact hz.vertexSet_subset hs₀ hu₀
        refine ⟨hz.isMinimalChain.bd_eq_zero, hz.isMinimalChain.card_eq, chainVertices z,
          ⟨hzS, hsmall z hz.isMinimalChain hzS (fun a _ b _ h => hz.facetGraph_le h) ?_⟩,
          fun s hs a ha => mem_chainVertices.mpr ⟨s, hs, ha⟩⟩
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hzS, hno c z hc hz⟩)
      · have hface : ∀ t ∈ (bdFace (ZMod 2) (insert v s)).support, t ⊆ insert v s ∧ t.card = d := by
          intro t ht
          rw [← bd_single_one] at ht
          obtain ⟨t', ht', w, hw, rfl⟩ := exists_of_mem_support_bd ht
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
          exact ⟨Finset.erase_subset _ _, by
            rw [Finset.card_erase_of_mem hw, Finset.card_insert_of_notMem hvs, hx.card_eq s hs,
              Nat.add_sub_cancel]⟩
        have hcl : ∀ a ∈ insert v s, ∀ b ∈ insert v s, a ≠ b → G.Adj a b := fun a ha b hb hab =>
          adj_of_mem_insert hs₀ hu₀ hv₀ hs hvs hs' ha hb hab
        have hN : neighborsIn G s v = s := Finset.Subset.antisymm neighborsIn_subset fun a ha =>
          mem_neighborsIn.mpr ⟨ha, hcl v (Finset.mem_insert_self v s) a
            (Finset.mem_insert_of_mem ha)
            (ne_of_mem_of_not_mem ha hvs).symm⟩
        have hscl : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b := fun a ha b hb =>
          hcl a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
        refine ⟨bd_bdFace _ _, fun t ht => (hface t ht).2, insert v s,
          ⟨Finset.insert_subset (mem_chainVertices.mpr ⟨s₀, hs₀, hv₀⟩) fun a ha =>
            mem_chainVertices.mpr ⟨s, hs, ha⟩, s, hx.card_eq s hs, hscl, ?_⟩,
          fun t ht => (hface t ht).1⟩
        exact IsTreeOver.refl.add hvs (by rw [hN, hx.card_eq s hs]) (by rw [hN]; exact hscl)
    obtain ⟨T, ⟨hTS, hT⟩, hxT⟩ := hx.exists_superset (P := P)
      (fun T T' hT hT' h => ⟨Finset.union_subset hT.1 hT'.1, hT.2.union hT'.2
        (hsp.mono (Finset.union_subset hT.1 hT'.1)) h⟩) hR (mem_span_edgeLifts hx huv hs₀ hu₀ hv₀)
    refine hcon ?_
    rwa [Finset.Subset.antisymm hTS fun a ha => by
      obtain ⟨s, hs, ha⟩ := mem_chainVertices.mp ha
      exact hxT s hs ha] at hT
  -- a vertex whose neighbours are `d` pairwise adjacent vertices
  obtain ⟨u, huS, hNu, hcl⟩ := hx.exists_simplicial hd ht fun u v huv => by
    obtain ⟨c, z, hc, hz, hzS⟩ := hlift u v huv
    exact (hz.card_commonNeighbors_le (by omega) huv hc hzS ht).2
  obtain ⟨v, hv⟩ : (neighborsIn G S u).Nonempty :=
    Finset.card_pos.mp (hNu.symm ▸ (by omega : 0 < d))
  have huv := (mem_neighborsIn.mp hv).2
  obtain ⟨c, z, hc, hz, hzS⟩ := hlift u v huv
  have hcS := (hz.card_commonNeighbors_le (by omega) huv hc hzS ht).1
  have huS' := Finset.notMem_erase u S
  have hSu : insert u (S.erase u) = S := Finset.insert_erase huS
  have hN : neighborsIn G (S.erase u) u = neighborsIn G S u := by
    ext a
    rw [mem_neighborsIn, mem_neighborsIn, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  refine hcon ?_
  have h1 : IsDTree G d (S.erase u) := by
    rw [← hcS]
    refine hsmall c hc (hcS ▸ Finset.erase_subset _ _) (fun a ha b hb hab => ?_)
      (hcS ▸ Finset.card_erase_lt_of_mem huS)
    rw [hcS] at ha hb
    rcases hz.adj_or hab with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hz.facetGraph_le h
    · exact hcl _ hv b (mem_neighborsIn.mpr ⟨Finset.mem_of_mem_erase hb, hz.facetGraph_le h⟩) hab.ne
    · exact hcl a (mem_neighborsIn.mpr ⟨Finset.mem_of_mem_erase ha, (hz.facetGraph_le h).symm⟩) _ hv
        hab.ne
  obtain ⟨Q, hQ, hadj, h1⟩ := h1
  refine ⟨Q, hQ, hadj, ?_⟩
  rw [← hSu]
  exact h1.add huS' (by rw [hN, hNu]) (by rw [hN]; exact hcl)

end Tight

end TopComb.Rigidity
