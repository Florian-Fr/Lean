module

public import TopComb.HomologicalConnectivity.Basic
public import TopComb.Nerve.MappingCylinder
public import TopComb.Tverberg.GraphConstraint

/-!
# Independence complexes and vertices whose neighbors are pairwise adjacent

Let `x` be a vertex of a graph `Λ` whose neighbors are pairwise adjacent. If the independence
complex of `Λ - (N[x] ∪ N[u])` is homologically `(τ - 1)`-connected for every neighbor `u` of `x`,
then the independence complex of `Λ` is homologically `τ`-connected (Lemma 3.8 of arXiv:2611.41670,
the homological form of a lemma of A. Björner and A. Engström). A complex is homologically
`τ`-connected if its reduced homology vanishes in the degrees `-1, …, τ`; this is
`TopComb.IsAcyclicBelow R _ (τ + 2)`.

* `TopComb.IsAcyclicBelow.of_link_of_cone`: the statement for a simplicial complex `K`: if every
  face of `K` that contains no vertex of a finite set `U` can be extended by `x`, no two vertices of
  `U` form an edge of `K`, and the links of the vertices of `U` have vanishing homology below a
  degree, then the homology of `K` vanishes below the next degree;
* `TopComb.IndCx.isAcyclicBelow_of_clique_nbhd`: **Lemma 3.8 of arXiv:2611.41670**. The statement
  for the homotopy groups is `TopComb.IndCx.isConnBelow_of_clique_nbhd`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.Nerve

namespace TopComb

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Let `x` be a vertex of the complex `K` and `U` a finite set of vertices such that every face
disjoint from `U` can be extended by `x` and no two vertices of `U` form an edge of `K`. If the
reduced homology of the links of all `u ∈ U` vanishes in the degrees below `m - 1`, then the reduced
homology of `K` vanishes in the degrees below `m`. -/
theorem IsAcyclicBelow.of_link_of_cone {ι : Type*} [DecidableEq ι] {x : ι} {U : Finset ι} :
    ∀ {K : PreAbstractSimplicialComplex ι}, {x} ∈ K → x ∉ U →
      (∀ s ∈ K, Disjoint s U → insert x s ∈ K) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → {u, v} ∉ K) →
      (∀ u ∈ U, IsAcyclicBelow R (link K {u}) m) → IsAcyclicBelow R K (m + 1) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro K hx _ h _ _
    exact isAcyclicBelow_of_cone_homologicalConnectivity hx (fun s hs => h s hs (disjoint_empty_right s)) _
  | insert u U hu ih =>
    intro K hx hxU h hUK hlk
    have hxu : x ≠ u := fun h => hxU (h ▸ mem_insert_self _ _)
    have hmem (τ : Finset ι) : τ ∈ fullSub K {u}ᶜ ↔ τ ∈ K ∧ u ∉ τ := by
      rw [mem_fullSub, Set.subset_compl_singleton_iff, mem_coe]
    refine .of_deletion_link (x := u) hmem (ih ?_ (fun h => hxU (mem_insert_of_mem h)) ?_ ?_ ?_) ?_
    · exact (hmem _).2 ⟨hx, fun h => hxu (mem_singleton.1 h).symm⟩
    · intro s hs hsU
      obtain ⟨hs, hus⟩ := (hmem s).1 hs
      refine (hmem _).2 ⟨h s hs (disjoint_insert_right.2 ⟨hus, hsU⟩), fun h => ?_⟩
      exact (mem_insert.1 h).elim (fun h => hxu h.symm) hus
    · exact fun a ha b hb hab hK =>
        hUK a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab ((hmem _).1 hK).1
    · intro v hv
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      have hlink : link (fullSub K {u}ᶜ) {v} = link K {v} := by
        refine SetLike.ext fun s => ?_
        rw [mem_link_nonempty, mem_link_nonempty, hmem]
        refine and_congr_right fun _ => and_congr_right fun _ =>
          and_iff_left_of_imp fun hs hus => ?_
        refine hUK v (mem_insert_of_mem hv) u (mem_insert_self _ _) hvu
          ((K.isRelLowerSet_faces hs).2 ?_ (insert_nonempty _ _))
        exact insert_subset (mem_union_right _ (mem_singleton_self v)) (singleton_subset_iff.2 hus)
      rw [hlink]
      exact hlk v (mem_insert_of_mem hv)
    · exact hlk u (mem_insert_self _ _)

namespace IndCx

variable {W : Type} [DecidableEq W] {Λ : SimpleGraph W} [DecidableRel Λ.Adj]

/-- **Lemma 3.8 of arXiv:2611.41670.** Let `x` be a vertex of a finite graph whose neighbors are
pairwise adjacent. If the independence complex of the graph without the vertices of `N[x] ∪ N[u]` is
homologically `(τ - 1)`-connected for every neighbor `u` of `x`, `τ ≥ -1`, then the independence
complex of the graph is homologically `τ`-connected (`m = τ + 1`). The finite graph is the subgraph
of `Λ` induced on `A`, and `N[z]` consists of `z` and its neighbors. -/
theorem isAcyclicBelow_of_clique_nbhd {A : Finset W} {x : W} (hx : x ∈ A)
    (hclique : ∀ y ∈ A, ∀ z ∈ A, Λ.Adj x y → Λ.Adj x z → y ≠ z → Λ.Adj y z)
    (h : ∀ u ∈ A, Λ.Adj x u → IsAcyclicBelow R
      (indPre Λ {z ∈ A | ¬((z = x ∨ Λ.Adj x z) ∨ (z = u ∨ Λ.Adj u z))}) m) :
    IsAcyclicBelow R (indPre Λ A) (m + 1) := by
  refine .of_link_of_cone (x := x) (U := {y ∈ A | Λ.Adj x y}) ?_ (by simp) ?_ ?_ ?_
  · exact ⟨singleton_nonempty x, singleton_subset_iff.2 hx, by simp⟩
  · rintro s ⟨h0, hsA, hs⟩ hsU
    have hxs (y : W) (hy : y ∈ s) : ¬Λ.Adj x y := fun hxy =>
      disjoint_left.1 hsU hy (mem_filter.2 ⟨hsA hy, hxy⟩)
    refine ⟨insert_nonempty _ _, insert_subset hx hsA, fun a ha b hb => ?_⟩
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · rw [ha', hb']
      exact Λ.loopless.irrefl _
    · exact ha' ▸ hxs b hb'
    · exact fun hab => hxs a ha' (hb' ▸ hab.symm)
    · exact hs a ha' b hb'
  · rintro u hu v hv huv ⟨-, -, hind⟩
    obtain ⟨hu, hxu⟩ := mem_filter.1 hu
    obtain ⟨hv, hxv⟩ := mem_filter.1 hv
    exact hind u (by simp) v (by simp) (hclique u hu v hv hxu hxv huv)
  · intro u hu
    obtain ⟨hu, hxu⟩ := mem_filter.1 hu
    convert h u hu hxu using 1
    refine SetLike.ext fun s => ?_
    rw [mem_link_nonempty, mem_indPre, mem_indPre]
    refine and_congr_right fun h0 => ?_
    rw [disjoint_singleton_right]
    constructor
    · rintro ⟨hus, -, hsA, hs⟩
      have hmem : u ∈ s ∪ {u} := mem_union_right _ (mem_singleton_self u)
      refine ⟨fun z hz => mem_filter.2 ⟨hsA (mem_union_left _ hz), ?_⟩,
        fun a ha b hb => hs a (mem_union_left _ ha) b (mem_union_left _ hb)⟩
      have hzu : z ≠ u := fun h => hus (h ▸ hz)
      have huz : ¬Λ.Adj u z := hs u hmem z (mem_union_left _ hz)
      rintro ((rfl | hxz) | (rfl | h))
      · exact huz hxu.symm
      · exact huz (hclique u hu z (hsA (mem_union_left _ hz)) hxu hxz hzu.symm)
      · exact hzu rfl
      · exact huz h
    · rintro ⟨hsA, hs⟩
      have hsu (z : W) (hz : z ∈ s) : z ≠ u ∧ ¬Λ.Adj u z := by
        have := (mem_filter.1 (hsA hz)).2
        tauto
      refine ⟨fun h => (hsu u h).1 rfl, h0.mono subset_union_left,
        union_subset (hsA.trans (filter_subset _ _)) (singleton_subset_iff.2 hu), ?_⟩
      intro a ha b hb
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hs a ha b hb
      · rw [mem_singleton.1 hb]
        exact fun h => (hsu a ha).2 h.symm
      · rw [mem_singleton.1 ha]
        exact (hsu b hb).2
      · rw [mem_singleton.1 ha, mem_singleton.1 hb]
        exact Λ.loopless.irrefl _

end IndCx

end TopComb
