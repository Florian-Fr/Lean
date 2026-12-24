module

public import TopComb.Combinatorics.LaminarTrees

/-!
# Contraction of an internal edge of a tree with labelled leaves

Let `T` be an `n`-tree and `e` an internal edge, between a vertex `v` and its child `c`.

* `TopComb.LabeledTree.IsContraction T T' e φ`: the map `φ` from the vertices of `T` to those of
  `T'` describes `T'` as the tree that arises from `T` by the contraction of the edge `e`.
* `TopComb.LabeledTree.exists_isContraction`: the contraction exists, and it is unique up to
  isomorphism (`TopComb.LabeledTree.IsContraction.exists_iso`).
* `TopComb.LabeledTree.IsContraction.internalClusters_eq`: **the contraction of `e` removes the
  cluster of `c` from the laminar family of the tree** and keeps all other clusters.

## References

* C. Semple, M. Steel, *Phylogenetics*, Oxford University Press, 2003, Section 3.5.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.2.6, p. 145.
-/

@[expose] public section

open SimpleGraph Set

namespace TopComb.LabeledTree

variable {n : ℕ} {T T' T'' : LabeledTree n}

/-- The tree `T'` arises from the tree `T` by the **contraction** of the edge `e`, with the quotient
map `φ` on the vertices: `φ` is surjective and preserves the labels of the leaves, it identifies
only the two ends of `e`, and two different vertices of `T'` are adjacent if and only if they have
adjacent preimages. -/
structure IsContraction (T T' : LabeledTree n) (e : Sym2 T.V) (φ : T.V → T'.V) : Prop where
  /-- Every vertex of `T'` is the image of a vertex of `T`. -/
  surjective : Function.Surjective φ
  /-- The labels of the leaves are preserved. -/
  map_leaf : ∀ i, φ (T.leaf i) = T'.leaf i
  /-- Exactly the two ends of `e` are identified. -/
  eq_iff : ∀ u v, φ u = φ v ↔ u = v ∨ s(u, v) = e
  /-- The edges of `T'` are the images of the edges of `T`. -/
  adj_iff : ∀ u v, T'.graph.Adj (φ u) (φ v) ↔
    φ u ≠ φ v ∧ ∃ u' v', φ u' = φ u ∧ φ v' = φ v ∧ T.graph.Adj u' v'

/-- The contraction of an edge is unique up to isomorphism. -/
theorem IsContraction.exists_iso {e : Sym2 T.V} {φ : T.V → T'.V} {ψ : T.V → T''.V}
    (h : IsContraction T T' e φ) (h' : IsContraction T T'' e ψ) :
    ∃ f : T'.graph ≃g T''.graph, (∀ u, f (φ u) = ψ u) ∧ ∀ i, f (T'.leaf i) = T''.leaf i := by
  have heq : ∀ u v, φ u = φ v ↔ ψ u = ψ v := fun u v => (h.eq_iff u v).trans (h'.eq_iff u v).symm
  choose g hg using h.surjective
  have hf : ∀ u, ψ (g (φ u)) = ψ u := fun u => (heq _ _).1 (hg _)
  have hbij : Function.Bijective fun a => ψ (g a) := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · rw [← hg a, ← hg b]
      exact (heq _ _).2 hab
    · obtain ⟨u, rfl⟩ := h'.surjective b
      exact ⟨φ u, hf u⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, fun {a b} => ?_⟩, hf, fun i => ?_⟩
  · obtain ⟨u, rfl⟩ := h.surjective a
    obtain ⟨v, rfl⟩ := h.surjective b
    change T''.graph.Adj (ψ (g (φ u))) (ψ (g (φ v))) ↔ _
    rw [hf, hf, h.adj_iff, h'.adj_iff]
    simp only [heq, ne_eq]
  · rw [← h.map_leaf, ← h'.map_leaf]
    exact hf _

section Existence

variable {v c : T.V}

/-- Without the cluster of `c`, the family of the clusters of the other vertices remains. -/
theorem mem_allClusters_sdiff_iff (hc : T.cluster c ∈ T.internalClusters)
    {S : Finset (Fin (n + 1))} : S ∈ allClusters (T.internalClusters \ {T.cluster c}) ↔
      ∃ u ≠ c, T.cluster u = S := by
  constructor
  · intro h
    have hS : S ∈ range T.cluster := by
      rw [T.range_cluster]
      rcases h with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr h.1))]
    obtain ⟨u, rfl⟩ := hS
    refine ⟨u, ?_, rfl⟩
    rintro rfl
    obtain ⟨-, h0, h2, h3⟩ := hc
    rcases h with h | h | ⟨i, -, h⟩ | h
    · exact h0 (h ▸ Finset.mem_univ _)
    · rw [h, card_erase_zero] at h3
      exact lt_irrefl _ h3
    · rw [h, Finset.card_singleton] at h2
      omega
    · exact h.2 rfl
  · rintro ⟨u, hu, rfl⟩
    have h : T.cluster u ∈ allClusters T.internalClusters := T.range_cluster ▸ ⟨u, rfl⟩
    rcases h with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr ⟨h, fun h' => hu (T.cluster_injective h')⟩))]

/-- **Contractions exist.** Let `v` and its child `c` be vertices of an `n`-tree that are not
leaves. There is a tree `T'` that arises by the contraction of the edge between `v` and `c`. The
images of the vertices different from `c` keep their clusters. -/
theorem exists_isContraction (hn : 2 ≤ n) (hvc : T.graph.Adj v c) (hvc' : T.Anc v c)
    (hv : v ∉ range T.leaf) (hc : c ∉ range T.leaf) :
    ∃ (T' : LabeledTree n) (φ : T.V → T'.V), IsContraction T T' s(v, c) φ ∧
      (∀ u ≠ c, T'.cluster (φ u) = T.cluster u) ∧
      T'.internalClusters = T.internalClusters \ {T.cluster c} := by
  classical
  have hcF := cluster_mem_internalClusters hvc hvc' hv hc
  have hF : IsLaminarFamily n (T.internalClusters \ {T.cluster c}) :=
    T.isLaminarFamily_internalClusters.mono sdiff_subset
  let ρ : T.V → T.V := fun u => if u = c then v else u
  have hρc : ρ c = v := ite_eq_left rfl
  have hρ : ∀ {u}, u ≠ c → ρ u = u := fun h => ite_eq_right h
  have hρne : ∀ u, ρ u ≠ c := fun u => by
    by_cases h : u = c
    · rw [h, hρc]
      exact hvc.ne
    · rwa [hρ h]
  let ψ : {u // u ≠ c} → allClusters (T.internalClusters \ {T.cluster c}) := fun u =>
    ⟨T.cluster u, (mem_allClusters_sdiff_iff hcF).2 ⟨u, u.2, rfl⟩⟩
  have hψs : Function.Surjective ψ := by
    rintro ⟨S, hS⟩
    obtain ⟨u, hu, rfl⟩ := (mem_allClusters_sdiff_iff hcF).1 hS
    exact ⟨⟨u, hu⟩, rfl⟩
  have hψ : ∀ {u u'}, ψ u = ψ u' ↔ u = u' := fun {u u'} =>
    ⟨fun h => Subtype.ext (T.cluster_injective (congrArg Subtype.val h)), fun h => h ▸ rfl⟩
  have hle : ∀ {u u'}, ψ u ≤ ψ u' ↔ T.Anc u'.1 u.1 := cluster_subset_cluster_iff
  have hlt : ∀ {u u'}, ψ u < ψ u' ↔ T.Anc u'.1 u.1 ∧ u.1 ≠ u'.1 := fun {u u'} => by
    rw [lt_iff_le_and_ne, hle, ne_eq, hψ, Subtype.ext_iff]
  -- coverings among the vertices different from `c`
  have hcov : ∀ {a b : {u // u ≠ c}}, ψ a ⋖ ψ b ↔ a.1 ≠ b.1 ∧
      ∃ a' b', ρ a' = a ∧ ρ b' = b ∧ T.graph.Adj a' b' ∧ T.Anc b' a' := by
    intro a b
    constructor
    · intro h
      obtain ⟨hba, hab⟩ := hlt.1 h.lt
      have hno : ∀ w ≠ c, T.Anc b.1 w → T.Anc w a.1 → w = b ∨ w = a := by
        intro w hw h1 h2
        rcases h.eq_or_eq (c := ψ ⟨w, hw⟩) (hle.2 h2) (hle.2 h1) with h' | h'
        · exact Or.inr (congrArg Subtype.val (hψ.1 h'))
        · exact Or.inl (congrArg Subtype.val (hψ.1 h'))
      refine ⟨hab, ?_⟩
      by_cases hbc : T.Anc b.1 c ∧ T.Anc c a.1
      · have hbv : T.Anc b.1 v := ((IsAncestor.iff_of_adj T.isTree hvc fun h' =>
          hvc.ne (IsAncestor.antisymm T.isTree.connected hvc' h')).1 hbc.1).resolve_left b.2
        have hvb : v = b.1 := (hno v hvc.ne hbv (hvc'.trans hbc.2)).resolve_right fun h' =>
          hvc.ne (IsAncestor.antisymm T.isTree.connected hvc' (h' ▸ hbc.2))
        refine ⟨a, c, hρ a.2, hρc.trans hvb, ?_, hbc.2⟩
        refine ((IsAncestor.adj_iff (r := T.root) T.isTree).2
          ⟨a.2.symm, Or.inl ⟨hbc.2, fun w h1 h2 => ?_⟩⟩).symm
        by_cases hw : w = c
        · exact Or.inl hw
        · refine Or.inr ((hno w hw (hbc.1.trans h1) h2).resolve_left ?_)
          rintro rfl
          exact b.2 (IsAncestor.antisymm T.isTree.connected hbc.1 h1)
      · refine ⟨a, b, hρ a.2, hρ b.2, ((IsAncestor.adj_iff (r := T.root) T.isTree).2
          ⟨hab.symm, Or.inl ⟨hba, fun w h1 h2 => ?_⟩⟩).symm, hba⟩
        refine hno w ?_ h1 h2
        rintro rfl
        exact hbc ⟨h1, h2⟩
    · rintro ⟨hab, a', b', ha', hb', hadj, hanc⟩
      have hcase : (T.Anc b.1 a.1) ∧ ∀ w ≠ c, T.Anc b.1 w → T.Anc w a.1 → w = b ∨ w = a := by
        by_cases hac : a' = c
        · exfalso
          subst hac
          have h1 : b' = v := IsAncestor.eq_of_adj T.isTree hadj.symm hvc hanc hvc'
          rw [← ha', hρc, ← hb', h1, hρ hvc.ne] at hab
          exact hab rfl
        · rw [hρ hac] at ha'
          subst ha'
          by_cases hbc : b' = c
          · subst hbc
            rw [hρc] at hb'
            rw [← hb']
            refine ⟨hvc'.trans hanc, fun w hw h1 h2 => ?_⟩
            rcases (IsAncestor.iff_of_adj T.isTree hadj.symm fun h' =>
              hadj.ne' (IsAncestor.antisymm T.isTree.connected hanc h')).1 h2 with h3 | h3
            · exact Or.inr h3
            · exact Or.inl ((IsAncestor.eq_or_eq_of_adj T.isTree hvc hvc' h1 h3).resolve_right hw)
          · rw [hρ hbc] at hb'
            rw [← hb']
            exact ⟨hanc, fun w _ h1 h2 => IsAncestor.eq_or_eq_of_adj T.isTree hadj.symm hanc h1 h2⟩
      refine ⟨hlt.2 ⟨hcase.1, hab⟩, fun S h1 h2 => ?_⟩
      obtain ⟨w, rfl⟩ := hψs S
      obtain ⟨h1, h1'⟩ := hlt.1 h1
      obtain ⟨h2, h2'⟩ := hlt.1 h2
      exact (hcase.2 w w.2 h2 h1).elim h2' h1'.symm
  let φ : T.V → allClusters (T.internalClusters \ {T.cluster c}) := fun u => ψ ⟨ρ u, hρne u⟩
  have hφ : ∀ {u u'}, φ u = φ u' ↔ ρ u = ρ u' := hψ.trans Subtype.ext_iff
  refine ⟨hF.toLabeledTree hn, φ, ⟨?_, ?_, ?_, ?_⟩, fun u hu => ?_, ?_⟩
  · intro S
    obtain ⟨u, rfl⟩ := hψs S
    exact ⟨u.1, hψ.2 (Subtype.ext (hρ u.2))⟩
  · intro i
    have hi : T.leaf i ≠ c := fun h => hc ⟨i, h⟩
    refine Subtype.ext ?_
    change T.cluster (ρ (T.leaf i)) = (IsLaminarFamily.leafCluster _ i).1
    rw [hρ hi]
    rcases eq_or_ne i 0 with rfl | h0
    · rw [IsLaminarFamily.leafCluster_zero]
      exact cluster_root
    · rw [IsLaminarFamily.coe_leafCluster h0, cluster_leaf h0]
  · intro u w
    refine hφ.trans ?_
    rw [Sym2.eq_iff]
    by_cases hu : u = c <;> by_cases hw : w = c
    · exact iff_of_true (by rw [hu, hw]) (Or.inl (hu.trans hw.symm))
    · rw [hu, hρc, hρ hw]
      exact ⟨fun h => Or.inr (Or.inr ⟨rfl, h.symm⟩), by
        rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        exacts [(hw h.symm).elim, (hvc.ne h.symm).elim, h.symm]⟩
    · rw [hw, hρc, hρ hu]
      exact ⟨fun h => Or.inr (Or.inl ⟨h, rfl⟩), by
        rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        exacts [(hu h).elim, h, (hvc.ne h.symm).elim]⟩
    · rw [hρ hu, hρ hw]
      exact ⟨Or.inl, by
        rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        exacts [h, (hw h).elim, (hu h).elim]⟩
  · intro u w
    change φ u ⋖ φ w ∨ φ w ⋖ φ u ↔ φ u ≠ φ w ∧ ∃ u' w', φ u' = φ u ∧ φ w' = φ w ∧ _
    simp only [ne_eq, hφ]
    constructor
    · rintro (h | h)
      · obtain ⟨h1, a, b, h2, h3, h4, -⟩ := hcov.1 h
        exact ⟨h1, a, b, h2, h3, h4⟩
      · obtain ⟨h1, a, b, h2, h3, h4, -⟩ := hcov.1 h
        exact ⟨fun h => h1 h.symm, b, a, h3, h2, h4.symm⟩
    · rintro ⟨h1, a, b, h2, h3, h4⟩
      rcases IsAncestor.or_of_adj (r := T.root) T.isTree h4 with h | h
      · exact Or.inr (hcov.2 ⟨fun h => h1 h.symm, b, a, h3, h2, h4.symm, h⟩)
      · exact Or.inl (hcov.2 ⟨h1, a, b, h2, h3, h4, h⟩)
  · refine (hF.cluster_toLabeledTree hn _).trans ?_
    exact congrArg T.cluster (hρ hu)
  · exact hF.internalClusters_toLabeledTree hn

end Existence

namespace IsContraction

variable {v c : T.V} {φ : T.V → T'.V}

/-- The images of the vertices different from `c` keep their clusters if the edge between `v` and
its child `c` is contracted. -/
theorem cluster_eq (h : IsContraction T T' s(v, c) φ) (hn : 2 ≤ n) (hvc : T.graph.Adj v c)
    (hvc' : T.Anc v c) (hv : v ∉ range T.leaf) (hc : c ∉ range T.leaf) {u : T.V} (hu : u ≠ c) :
    T'.cluster (φ u) = T.cluster u := by
  obtain ⟨T'', ψ, hψ, hcl, -⟩ := exists_isContraction hn hvc hvc' hv hc
  obtain ⟨f, hf, hf'⟩ := h.exists_iso hψ
  rw [← cluster_eq_of_iso f hf', hf, hcl u hu]

/-- **The contraction of the edge between `v` and its child `c` removes the cluster of `c`** from
the laminar family of the tree. -/
theorem internalClusters_eq (h : IsContraction T T' s(v, c) φ) (hn : 2 ≤ n)
    (hvc : T.graph.Adj v c) (hvc' : T.Anc v c) (hv : v ∉ range T.leaf) (hc : c ∉ range T.leaf) :
    T'.internalClusters = T.internalClusters \ {T.cluster c} := by
  obtain ⟨T'', ψ, hψ, -, hcl⟩ := exists_isContraction hn hvc hvc' hv hc
  obtain ⟨f, -, hf'⟩ := h.exists_iso hψ
  rw [← hcl]
  exact isIsomorphic_iff_internalClusters.1 ⟨f, hf'⟩

/-- The image of an internal edge between `x` and its child `y`, different from the contracted edge,
is an internal edge, and the image of `x` is an ancestor of the image of `y`. -/
theorem map_internalEdge (h : IsContraction T T' s(v, c) φ) (hn : 2 ≤ n)
    (hvc : T.graph.Adj v c) (hvc' : T.Anc v c) (hv : v ∉ range T.leaf) (hc : c ∉ range T.leaf)
    {x y : T.V} (hxy : s(x, y) ∈ T.internalEdges) (hxy' : T.Anc x y) (hyc : y ≠ c) :
    s(φ x, φ y) ∈ T'.internalEdges ∧ T'.Anc (φ x) (φ y) := by
  have hleaf : ∀ {z}, z ∉ range T.leaf → φ z ∉ range T'.leaf := by
    rintro z hz ⟨i, hi⟩
    rw [← h.map_leaf, h.eq_iff] at hi
    rcases hi with hi | hi
    · exact hz ⟨i, hi⟩
    · rcases Sym2.eq_iff.1 hi with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [hv ⟨i, h1⟩, hc ⟨i, h1⟩]
  have hne : φ x ≠ φ y := by
    rw [ne_eq, h.eq_iff, not_or, Sym2.eq_iff]
    refine ⟨hxy.1.ne, ?_⟩
    rintro (⟨-, h1⟩ | ⟨h1, h2⟩)
    · exact hyc h1
    · rw [h1, h2] at hxy'
      exact hvc.ne (IsAncestor.antisymm T.isTree.connected hvc' hxy')
  refine ⟨⟨(h.adj_iff x y).2 ⟨hne, x, y, rfl, rfl, hxy.1⟩, fun z hz => ?_⟩, ?_⟩
  · rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [hleaf (hxy.2 x (Sym2.mem_mk_left x y)), hleaf (hxy.2 y (Sym2.mem_mk_right x y))]
  · rw [← cluster_subset_cluster_iff, h.cluster_eq hn hvc hvc' hv hc hyc]
    by_cases hx : x = c
    · have hφ : φ x = φ v := (h.eq_iff _ _).2 (Or.inr (by rw [hx, Sym2.eq_swap]))
      rw [hφ, h.cluster_eq hn hvc hvc' hv hc hvc.ne]
      exact cluster_mono (hvc'.trans (hx ▸ hxy'))
    · rw [h.cluster_eq hn hvc hvc' hv hc hx]
      exact cluster_mono hxy'

end IsContraction

end TopComb.LabeledTree
