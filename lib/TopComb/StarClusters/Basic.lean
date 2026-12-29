module

public import TopComb.HomPlus.Independence
public import TopComb.Nerve.ContractibleUnions
public import TopComb.Nerve.JoinInvariance
public import TopComb.Nerve.TwoCones
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Star clusters in flag complexes and in independence complexes of graphs

The star cluster of a simplex `σ` of a simplicial complex `K` is the union of the closed stars of
the vertices of `σ` (`TopComb.starCluster`). The independence complex of a graph `G` is
`TopComb.indepComplex G.Adj`; its faces are the nonempty finite independent sets.

The results are due to J. A. Barmak, with the exception of the theorem of Jonsson:

* `TopComb.contractibleSpace_iSup_iInf_closedStar`: in a flag complex, a union of intersections of
  closed stars of vertices of one simplex is contractible;
* `TopComb.contractibleSpace_starCluster`: star clusters in flag complexes are contractible;
* `TopComb.nonempty_homotopyEquiv_suspension_neighborFinset`: if a vertex `v` is not isolated and
  lies in no triangle, then the independence complex is homotopy equivalent to the suspension of the
  intersection of the star of `v` and the star cluster of the set of neighbors of `v`;
* `TopComb.exists_homotopyEquiv_suspension`: if some vertex lies in no triangle, then the
  independence complex is homotopy equivalent to a suspension;
* `TopComb.exists_bipartite_homotopyEquiv_suspension`: the theorem of Jonsson, by which every
  suspension of a finite complex is homotopy equivalent to the independence complex of a bipartite
  graph;
* `TopComb.tfae_homotopyEquiv_indepComplex`: the homotopy types of the independence complexes of
  bipartite graphs, of triangle-free graphs and of graphs with a vertex in no triangle, and those of
  suspensions, are the same;
* `TopComb.contractibleSpace_indepComplex_of_forall_exists_adj`,
  `TopComb.contractibleSpace_orderComplex_of_chain`: conditions under which an independence complex
  or an order complex is contractible.

## References

* J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418, Sections 3
  and 4.
* J. Jonsson, *On the topology of independence complexes of triangle-free graphs*, preprint.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb

/-! ### Star clusters -/

section StarCluster

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- The star cluster of a finite set `σ` in `K`: the union of the closed stars of the elements of
`σ`. -/
def starCluster (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι := ⨆ v ∈ σ, K.closedStar {v}

theorem mem_closedStar_singleton_iff {v : ι} {τ : Finset ι} :
    τ ∈ K.closedStar {v} ↔ τ.Nonempty ∧ insert v τ ∈ K := by
  rw [mem_closedStar, union_comm, ← insert_eq]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨(K.isRelLowerSet_faces h₁).1, h₂⟩, fun ⟨h₁, h₂⟩ =>
    ⟨(K.isRelLowerSet_faces h₂).2 (subset_insert _ _) h₁, h₂⟩⟩

theorem mem_starCluster_iff {σ τ : Finset ι} :
    τ ∈ starCluster K σ ↔ τ.Nonempty ∧ ∃ v ∈ σ, insert v τ ∈ K := by
  simp only [starCluster, mem_iSup_iff, exists_prop, mem_closedStar_singleton_iff]
  exact ⟨fun ⟨v, h₁, h₂, h₃⟩ => ⟨h₂, v, h₁, h₃⟩, fun ⟨h₂, v, h₁, h₃⟩ => ⟨v, h₁, h₂, h₃⟩⟩

theorem starCluster_le (σ : Finset ι) : starCluster K σ ≤ K := fun _ hτ =>
  have ⟨h, _, _, h'⟩ := mem_starCluster_iff.mp hτ
  (K.isRelLowerSet_faces h').2 (subset_insert _ _) h

/-- In a flag complex, a face that extends to every vertex of a subset of a face extends to the
whole subset. -/
theorem union_mem_of_isFlag (hK : K.IsFlag) {σ J τ : Finset ι} (hσ : σ ∈ K) (hJ : J ⊆ σ)
    (hJne : J.Nonempty) (hτ : ∀ v ∈ J, insert v τ ∈ K) : τ ∪ J ∈ K := by
  rw [isFlag_def] at hK
  refine hK (hJne.mono subset_union_right) fun ρ hρ hsub hcard => ?_
  by_cases h : ρ ⊆ J
  · exact (K.isRelLowerSet_faces hσ).2 (h.trans hJ) hρ
  · obtain ⟨x, hx, hxJ⟩ := not_subset.mp h
    have hxτ : x ∈ τ := (mem_union.mp (hsub hx)).resolve_right hxJ
    -- at most one element of `ρ` lies outside `τ`
    have hcard' : #(ρ.erase x) ≤ 1 := by
      rw [card_erase_of_mem hx]
      omega
    rcases (ρ.erase x).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · obtain ⟨v, hv⟩ := hJne
      refine (K.isRelLowerSet_faces (hτ v hv)).2 (fun z hz => ?_) hρ
      have : z = x := by
        by_contra hzx
        exact notMem_empty z (he ▸ mem_erase.mpr ⟨hzx, hz⟩)
      exact mem_insert_of_mem (this ▸ hxτ)
    · have hall : ∀ z ∈ ρ, z = x ∨ z = y := fun z hz => or_iff_not_imp_left.mpr fun hzx =>
        card_le_one.mp hcard' z (mem_erase.mpr ⟨hzx, hz⟩) y hy
      rcases mem_union.mp (hsub (mem_of_mem_erase hy)) with hyτ | hyJ
      · obtain ⟨v, hv⟩ := hJne
        refine (K.isRelLowerSet_faces (hτ v hv)).2 (fun z hz => mem_insert_of_mem ?_) hρ
        rcases hall z hz with rfl | rfl
        · exact hxτ
        · exact hyτ
      · refine (K.isRelLowerSet_faces (hτ y hyJ)).2 (fun z hz => ?_) hρ
        rcases hall z hz with rfl | rfl
        · exact mem_insert_of_mem hxτ
        · exact mem_insert_self _ _

/-- **Lemma 3.2 of arXiv:1007.0418** (J. A. Barmak). Let `σ` be a simplex of a flag complex and let
`σ_0, …, σ_r` be nonempty subsets of `σ`. Then the union of the intersections of the closed stars of
the vertices of `σ_i` is contractible. -/
theorem contractibleSpace_iSup_iInf_closedStar (hK : K.IsFlag) {σ : Finset ι} (hσ : σ ∈ K) {r : ℕ}
    (s : Fin (r + 1) → Finset ι) (hs : ∀ i, (s i).Nonempty ∧ s i ⊆ σ) :
    ContractibleSpace (Poly (⨆ i, ⨅ v ∈ s i, K.closedStar {v})) := by
  refine contractibleSpace_iSup _ fun I hI => ?_
  set J := I.biUnion s with hJ
  obtain ⟨i₀, hi₀⟩ := hI
  have hJσ : J ⊆ σ := biUnion_subset.mpr fun i _ => (hs i).2
  have hJne : J.Nonempty := (hs i₀).1.mono (subset_biUnion_of_mem s hi₀)
  have hmem : ∀ τ, τ ∈ ⨅ i ∈ I, ⨅ v ∈ s i, K.closedStar {v} ↔ τ.Nonempty ∧ τ ∪ J ∈ K := by
    intro τ
    rw [Nerve.mem_iInf_finset]
    refine and_congr_right fun hτ => ⟨fun h => ?_, fun h i hi => ?_⟩
    · refine union_mem_of_isFlag hK hσ hJσ hJne fun v hv => ?_
      obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
      exact (mem_closedStar_singleton_iff.mp ((Nerve.mem_iInf_finset.mp (h i hi)).2 v hv)).2
    · refine Nerve.mem_iInf_finset.mpr ⟨hτ, fun v hv => mem_closedStar_singleton_iff.mpr ⟨hτ, ?_⟩⟩
      exact (K.isRelLowerSet_faces h).2 (insert_subset (mem_union_right _
        (mem_biUnion.mpr ⟨i, hi, hv⟩)) subset_union_left) (insert_nonempty _ _)
  obtain ⟨v, hv⟩ := hJne
  refine contractibleSpace_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) (v := v)
    ⟨(hmem _).mpr ⟨singleton_nonempty v, ?_⟩, fun τ hτ => (hmem _).mpr ⟨insert_nonempty _ _, ?_⟩⟩
  · rw [union_eq_right.mpr (singleton_subset_iff.mpr hv)]
    exact (K.isRelLowerSet_faces hσ).2 hJσ ⟨v, hv⟩
  · rw [insert_union, insert_eq_of_mem (mem_union_right _ hv)]
    exact ((hmem _).mp hτ).2

/-- **Star clusters are contractible** (Lemma 3.2 of arXiv:1007.0418, J. A. Barmak): the star
cluster of a simplex in a flag complex is contractible. -/
theorem contractibleSpace_starCluster (hK : K.IsFlag) {σ : Finset ι} (hσ : σ ∈ K) :
    ContractibleSpace (Poly (starCluster K σ)) := by
  have hne := (K.isRelLowerSet_faces hσ).1
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  let e := (σ.equivFinOfCardEq hr).symm
  have h := contractibleSpace_iSup_iInf_closedStar hK hσ (fun i : Fin (r + 1) => {(e i).1})
    fun i => ⟨singleton_nonempty _, singleton_subset_iff.mpr (e i).2⟩
  have he : (⨆ i, ⨅ v ∈ ({(e i).1} : Finset ι), K.closedStar {v}) = starCluster K σ := by
    refine SetLike.ext fun τ => ?_
    simp only [starCluster, mem_iSup_iff, exists_prop, mem_singleton, iInf_iInf_eq_left]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, (e i).2, hi⟩, fun ⟨v, hv, h⟩ => ⟨e.symm ⟨v, hv⟩, by simpa using h⟩⟩
  rwa [he] at h

/-- If every simplex of a flag complex extends to a vertex of the simplex `σ`, then the complex is
contractible. -/
theorem contractibleSpace_of_forall_insert_mem (hK : K.IsFlag) {σ : Finset ι} (hσ : σ ∈ K)
    (h : ∀ τ ∈ K, ∃ v ∈ σ, insert v τ ∈ K) : ContractibleSpace (Poly K) := by
  have he : starCluster K σ = K := le_antisymm (starCluster_le σ) fun τ hτ =>
    mem_starCluster_iff.mpr ⟨(K.isRelLowerSet_faces hτ).1, h τ hτ⟩
  exact he ▸ contractibleSpace_starCluster hK hσ

end StarCluster

/-! ### Independence complexes -/

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- The independence complex of a graph is a flag complex. -/
theorem isFlag_indepComplex (r : V → V → Prop) : (indepComplex r).IsFlag := by
  classical
  rw [isFlag_def]
  refine fun σ hσ h => ⟨hσ, fun x hx y hy => ?_⟩
  exact (h (insert_nonempty x {y}) (insert_subset hx (singleton_subset_iff.mpr hy))
    card_le_two).2 x (by simp) y (by simp)

/-- An independent set can be extended to a vertex if no element is adjacent to the vertex. -/
theorem insert_mem_indepComplex_iff [DecidableEq V] {τ : Finset V} {v : V} (hτ : τ.Nonempty) :
    insert v τ ∈ indepComplex G.Adj ↔ τ ∈ indepComplex G.Adj ∧ ∀ w ∈ τ, ¬ G.Adj v w := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨⟨hτ, fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩,
      fun w hw => h v (mem_insert_self _ _) w (mem_insert_of_mem hw)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨insert_nonempty _ _, fun x hx y hy => ?_⟩
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.irrefl
    · exact h₂ y hy'
    · exact fun h => h₂ x hx' h.symm
    · exact h₁.2 x hx' y hy'

variable [DecidableEq V]

/-- **Theorem 3.5 of arXiv:1007.0418** (J. A. Barmak). Let `v` be a vertex of `G` that is not
isolated and lies in no triangle. Then the set `N(v)` of its neighbors is a simplex of the
independence complex of `G`, and this complex is homotopy equivalent to the suspension of
`st(v) ∩ SC(N(v))`. -/
theorem nonempty_homotopyEquiv_suspension_neighborFinset {v : V} [Fintype (G.neighborSet v)]
    (hne : ∃ w, G.Adj v w) (hv : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) :
    G.neighborFinset v ∈ indepComplex G.Adj ∧ Nonempty (Poly (indepComplex G.Adj) ≃ₕ
      Poly (suspension ((indepComplex G.Adj).closedStar {v} ⊓
        starCluster (indepComplex G.Adj) (G.neighborFinset v)))) := by
  have hN : G.neighborFinset v ∈ indepComplex G.Adj := by
    obtain ⟨w, hw⟩ := hne
    refine ⟨⟨w, (G.mem_neighborFinset v w).mpr hw⟩, fun a ha b hb => ?_⟩
    exact hv a b ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb)
  have h₁ := contractibleSpace_starCluster (isFlag_indepComplex G.Adj) hN
  have h₂ : ContractibleSpace (Poly ((indepComplex G.Adj).closedStar {v})) := by
    have := contractibleSpace_starCluster (isFlag_indepComplex G.Adj) (σ := {v})
      ⟨singleton_nonempty v, by simp⟩
    rwa [starCluster, Finset.iSup_singleton] at this
  refine ⟨hN, nonempty_homotopyEquiv_suspension_inf (le_antisymm (sup_le (fun τ hτ => ?_)
    (starCluster_le _)) fun τ hτ => ?_)⟩
  · exact (mem_closedStar.mp hτ).1
  · by_cases h : ∃ w ∈ τ, G.Adj v w
    · obtain ⟨w, hw, hvw⟩ := h
      refine Or.inr (mem_starCluster_iff.mpr ⟨hτ.1, w, (G.mem_neighborFinset v w).mpr hvw, ?_⟩)
      rwa [insert_eq_of_mem hw]
    · push Not at h
      exact Or.inl (mem_closedStar_singleton_iff.mpr
        ⟨hτ.1, (insert_mem_indepComplex_iff hτ.1).mpr ⟨hτ, h⟩⟩)

/-- **Theorem 3.4 of arXiv:1007.0418** (J. A. Barmak). If a vertex `v` of a graph lies in no
triangle, then the independence complex of the graph has the homotopy type of a suspension. -/
theorem exists_homotopyEquiv_suspension {v : V} [Fintype (G.neighborSet v)]
    (hv : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) :
    ∃ L : PreAbstractSimplicialComplex V, L ≤ indepComplex G.Adj ∧
      Nonempty (Poly (indepComplex G.Adj) ≃ₕ Poly (suspension L)) := by
  by_cases hne : ∃ w, G.Adj v w
  · exact ⟨_, inf_le_right.trans (starCluster_le _),
      (nonempty_homotopyEquiv_suspension_neighborFinset hne hv).2⟩
  · push Not at hne
    have h : ContractibleSpace (Poly (indepComplex G.Adj)) :=
      contractibleSpace_of_forall_insert_mem (isFlag_indepComplex G.Adj) (σ := {v})
        ⟨singleton_nonempty v, by simp⟩ fun τ hτ => ⟨v, mem_singleton_self v,
          (insert_mem_indepComplex_iff hτ.1).mpr ⟨hτ, fun w _ => hne w⟩⟩
    have := contractibleSpace_suspension (indepComplex G.Adj)
    exact ⟨_, le_rfl, ContractibleSpace.hequiv _ _⟩

/-- **Theorem 3.4 of arXiv:1007.0418** (J. A. Barmak), triangle-free graphs: the independence
complex of a finite triangle-free graph with at least one vertex has the homotopy type of a
suspension. -/
theorem exists_homotopyEquiv_suspension_of_cliqueFree [Fintype V] [Nonempty V]
    (hG : G.CliqueFree 3) : ∃ L : PreAbstractSimplicialComplex V, L ≤ indepComplex G.Adj ∧
      Nonempty (Poly (indepComplex G.Adj) ≃ₕ Poly (suspension L)) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  exact exists_homotopyEquiv_suspension (v := v) fun a b ha hb hab =>
    hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)

/-! ### Contractibility -/

/-- **A criterion for contractibility** (Remark 4.2 of arXiv:1007.0418, J. A. Barmak). Let `S` be a
nonempty independent set of vertices such that for every choice of a neighbor `f v` of each `v ∈ S`
two of the chosen vertices are adjacent. Then the independence complex is contractible. The source
considers vertices with pairwise distance at least `3`; such a set is independent. -/
theorem contractibleSpace_indepComplex_of_forall_exists_adj {S : Finset V}
    (hS : S ∈ indepComplex G.Adj)
    (h : ∀ f : V → V, (∀ v ∈ S, G.Adj v (f v)) → ∃ v ∈ S, ∃ w ∈ S, G.Adj (f v) (f w)) :
    ContractibleSpace (Poly (indepComplex G.Adj)) := by
  refine contractibleSpace_of_forall_insert_mem (isFlag_indepComplex G.Adj) hS fun τ hτ => ?_
  by_contra! hcon
  have hex : ∀ v ∈ S, ∃ w ∈ τ, G.Adj v w := fun v hv => by
    have := hcon v hv
    rw [insert_mem_indepComplex_iff hτ.1] at this
    push Not at this
    exact this hτ
  have : ∀ v, ∃ w, v ∈ S → w ∈ τ ∧ G.Adj v w := fun v => by
    by_cases hv : v ∈ S
    · obtain ⟨w, hw⟩ := hex v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose f hf using this
  obtain ⟨v, hv, w, hw, hvw⟩ := h f fun v hv => (hf v hv).2
  exact hτ.2 _ (hf v hv).1 _ (hf w hw).1 hvw

/-- **Proposition 4.16 of arXiv:1007.0418** (J. A. Barmak). If some chain of a partially ordered set
meets all maximal chains, then the order complex is contractible. -/
theorem contractibleSpace_orderComplex_of_chain {P : Type*} [PartialOrder P] [Nonempty P]
    {σ : Finset P} (hσ : IsChain (· ≤ ·) (σ : Set P)) (h : ∀ s : Flag P, ∃ x ∈ σ, x ∈ s) :
    ContractibleSpace (Poly (orderComplex P).toPreAbstractSimplicialComplex) := by
  classical
  have hmem : ∀ {τ : Finset P}, τ ∈ (orderComplex P).toPreAbstractSimplicialComplex ↔
      τ.Nonempty ∧ IsChain (· ≤ ·) (τ : Set P) := mem_orderComplex_iff
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨s₀, -⟩ := Flag.exists_mem p
  obtain ⟨x₀, hx₀, -⟩ := h s₀
  refine contractibleSpace_of_forall_insert_mem ((isFlag_def _).mpr
    fun τ hτ hsub => hmem.mpr ⟨hτ, ?_⟩) (hmem.mpr ⟨⟨x₀, hx₀⟩, hσ⟩) fun τ hτ => ?_
  · intro x hx y hy hxy
    have := (hmem.mp (hsub (insert_nonempty x {y})
      (insert_subset hx (singleton_subset_iff.mpr hy)) card_le_two)).2
    exact this (by simp) (by simp) hxy
  · obtain ⟨s, hs⟩ := (hmem.mp hτ).2.exists_subset_flag
    obtain ⟨x, hx, hxs⟩ := h s
    refine ⟨x, hx, hmem.mpr ⟨insert_nonempty _ _, s.chain_le.mono ?_⟩⟩
    rw [coe_insert]
    exact Set.insert_subset hxs hs

end Graph

/-! ### Suspensions and bipartite graphs -/

section Bipartite

universe u

variable {V : Type u}

/-- The bipartite graph of a relation `r` between `V` and `J`: the edges are the related pairs. -/
def relationGraph {J : Type*} (r : V → J → Prop) : SimpleGraph (V ⊕ J) where
  Adj
    | .inl v, .inr j => r v j
    | .inr j, .inl v => r v j
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

theorem isBipartite_relationGraph {J : Type*} (r : V → J → Prop) : (relationGraph r).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun x => if x.isLeft then 0 else 1) (by
    rintro (a | a) (b | b) h
    · exact h.elim
    · simp
    · simp
    · exact h.elim)⟩

/-- Let `r` be a relation between the nonempty finite sets `V` and `J`, and let `K` be the complex
of the nonempty subsets of `V` for which some element of `J` is related to none of the elements. The
independence complex of the bipartite graph of `r` is homotopy equivalent to the suspension of `K`.
-/
theorem nonempty_homotopyEquiv_relationGraph [Finite V] [Nonempty V] {J : Type u} [Finite J]
    [Nonempty J] (r : V → J → Prop) {K : PreAbstractSimplicialComplex V}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, ∀ x ∈ σ, ¬ r x j) :
    Nonempty (Poly (indepComplex (relationGraph r).Adj) ≃ₕ Poly (suspension K)) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite J
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set I := indepComplex (relationGraph r).Adj with hI
  let A : Finset (V ⊕ J) := univ.map Function.Embedding.inl
  let B : Finset (V ⊕ J) := univ.map Function.Embedding.inr
  have hA : A ∈ I := by
    refine ⟨⟨_, mem_map_of_mem _ (mem_univ v₀)⟩, ?_⟩
    simp only [A, mem_map, mem_univ, true_and]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact h
  have hB : B ∈ I := by
    refine ⟨⟨_, mem_map_of_mem _ (mem_univ j₀)⟩, ?_⟩
    simp only [B, mem_map, mem_univ, true_and]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact h
  have h₁ : ContractibleSpace (Poly (simplex A)) :=
    contractibleSpace_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (v := Sum.inl v₀) ⟨mem_simplex.mpr ⟨singleton_nonempty _, by simp [A]⟩, fun σ hσ =>
        mem_simplex.mpr ⟨insert_nonempty _ _, insert_subset (by simp [A]) (mem_simplex.mp hσ).2⟩⟩
  have h₂ := contractibleSpace_starCluster (isFlag_indepComplex _) hB
  have hcov : simplex A ⊔ starCluster I B = I := by
    refine le_antisymm (sup_le (fun τ hτ => ?_) (starCluster_le _)) fun τ hτ => ?_
    · exact (I.isRelLowerSet_faces hA).2 (mem_simplex.mp hτ).2 (mem_simplex.mp hτ).1
    · by_cases h : ∃ w, Sum.inr w ∈ τ
      · obtain ⟨w, hw⟩ := h
        exact Or.inr (mem_starCluster_iff.mpr ⟨hτ.1, Sum.inr w, by simp [B], by
          rwa [insert_eq_of_mem hw]⟩)
      · push Not at h
        refine Or.inl (mem_simplex.mpr ⟨hτ.1, fun x hx => ?_⟩)
        rcases x with x | x
        · simp [A]
        · exact (h x hx).elim
  have hinf : simplex A ⊓ starCluster I B = K.map Function.Embedding.inl := by
    refine SetLike.ext fun τ => ?_
    change τ ∈ simplex A ∧ τ ∈ starCluster I B ↔ _
    rw [mem_map_iff, mem_simplex, mem_starCluster_iff]
    constructor
    · rintro ⟨⟨hne, hsub⟩, -, w, hw, hwτ⟩
      obtain ⟨σ, -, rfl⟩ := (subset_map_iff (f := Function.Embedding.inl)).mp hsub
      obtain ⟨j, -, rfl⟩ := mem_map.mp hw
      refine ⟨σ, (hK σ).mpr ⟨map_nonempty.mp hne, j, fun x hx hxj => ?_⟩, (map_eq_image _ _).symm⟩
      exact hwτ.2 (Sum.inr j) (mem_insert_self _ _) (Sum.inl x)
        (mem_insert_of_mem (mem_map_of_mem _ hx)) hxj
    · rintro ⟨σ, hσ, rfl⟩
      rw [← map_eq_image]
      obtain ⟨hσ₁, j, hj⟩ := (hK σ).mp hσ
      have hne : (σ.map Function.Embedding.inl : Finset (V ⊕ J)).Nonempty := map_nonempty.mpr hσ₁
      refine ⟨⟨hne, map_subset_map.mpr (subset_univ _)⟩, hne, Sum.inr j, by simp [B], ?_⟩
      refine (insert_mem_indepComplex_iff hne).mpr ⟨(I.isRelLowerSet_faces hA).2
        (map_subset_map.mpr (subset_univ _)) hne, fun w hw h => ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
      exact hj x hx h
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_suspension_inf hcov
  rw [hinf] at e₁
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv
    (polyRelabelHomeomorph K Function.Embedding.inl (K := (⊤ : AbstractSimplicialComplex V))
      (L := (⊤ : AbstractSimplicialComplex (V ⊕ J)))
      (PreAbstractSimplicialComplex.le_top _)
      (PreAbstractSimplicialComplex.le_top _)).toHomotopyEquiv
  exact ⟨e₁.trans e₂.symm⟩

/-- **Theorem of Jonsson** (Theorem 3.7 of arXiv:1007.0418) for a nonempty complex: the independence
complex of the bipartite graph of the non-incidences between the points and the faces of `K` is
homotopy equivalent to the suspension of `K`. -/
theorem nonempty_homotopyEquiv_nonIncidenceGraph [Finite V] {K : PreAbstractSimplicialComplex V}
    (hK : K ≠ ⊥) : Nonempty (Poly (indepComplex
      (relationGraph fun (x : V) (τ : {τ // τ ∈ K}) => x ∉ τ.1).Adj) ≃ₕ Poly (suspension K)) := by
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, τ ∈ K := by
    by_contra! h
    exact hK (bot_unique fun τ hτ => (h τ hτ).elim)
  obtain ⟨v₀, -⟩ := (K.isRelLowerSet_faces hτ₀).1
  have : Nonempty V := ⟨v₀⟩
  have : Nonempty {τ // τ ∈ K} := ⟨⟨τ₀, hτ₀⟩⟩
  refine nonempty_homotopyEquiv_relationGraph _ fun σ => ⟨fun hσ => ?_, fun ⟨hne, τ, hτ⟩ => ?_⟩
  · exact ⟨(K.isRelLowerSet_faces hσ).1, ⟨σ, hσ⟩, fun x hx h => h hx⟩
  · exact (K.isRelLowerSet_faces τ.2).2 (fun x hx => not_not.mp (hτ x hx)) hne

/-- The complex of two points is the suspension of the void complex, up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_suspension_bot : Nonempty
    (Poly (indepComplex (⊤ : SimpleGraph (ULift.{u} Bool)).Adj) ≃ₕ
      Poly (suspension (⊥ : PreAbstractSimplicialComplex V))) := by
  classical
  let v : ULift.{u} Bool := ⟨true⟩
  let w : ULift.{u} Bool := ⟨false⟩
  have hall : ∀ x : ULift.{u} Bool, x = v ∨ x = w := by
    rintro ⟨_ | _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hvw : (⊤ : SimpleGraph (ULift.{u} Bool)).Adj v w := fun h => by
    simpa [v, w] using congrArg ULift.down h
  have hN : ∀ a, (⊤ : SimpleGraph (ULift.{u} Bool)).Adj v a → a = w := fun a ha =>
    (hall a).resolve_left fun h => ha h.symm
  obtain ⟨-, ⟨e⟩⟩ := nonempty_homotopyEquiv_suspension_neighborFinset ⟨w, hvw⟩
    fun a b ha hb hab => hab ((hN a ha).trans (hN b hb).symm)
  refine ⟨e.trans (nonempty_homotopyEquiv_suspension_of_homotopyEquiv
    (Homeomorph.toHomotopyEquiv ?_)).some⟩
  have h₁ : IsEmpty (Poly ((indepComplex (⊤ : SimpleGraph (ULift.{u} Bool)).Adj).closedStar {v} ⊓
      starCluster (indepComplex (⊤ : SimpleGraph (ULift.{u} Bool)).Adj)
        ((⊤ : SimpleGraph (ULift.{u} Bool)).neighborFinset v))) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨hy₁, hy₂⟩ := y.2
    obtain ⟨⟨x, hx⟩, z, hz, hz'⟩ := mem_starCluster_iff.mp hy₂
    have hz := hN z ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
    have h₁ := (mem_closedStar_singleton_iff.mp hy₁).2.2 x (mem_insert_of_mem hx) v
      (mem_insert_self _ _)
    have h₂ := hz'.2 x (mem_insert_of_mem hx) z (mem_insert_self _ _)
    rcases hall x with rfl | rfl
    · exact h₂ (hz ▸ hvw)
    · exact h₁ hvw.symm
  have h₂ : IsEmpty (Poly (⊥ : PreAbstractSimplicialComplex V)) := ⟨fun y => y.2⟩
  exact Homeomorph.empty

/-- **Theorem of Jonsson** (Theorem 3.7 of arXiv:1007.0418). For every finite complex `K` there is a
finite bipartite graph whose independence complex is homotopy equivalent to the suspension of `K`.
-/
theorem exists_bipartite_homotopyEquiv_suspension [Finite V]
    (K : PreAbstractSimplicialComplex V) : ∃ (W : Type u) (_ : Finite W) (_ : Nonempty W)
      (G : SimpleGraph W), G.IsBipartite ∧
        Nonempty (Poly (indepComplex G.Adj) ≃ₕ Poly (suspension K)) := by
  by_cases hK : K = ⊥
  · subst hK
    refine ⟨ULift Bool, inferInstance, inferInstance, ⊤, ⟨SimpleGraph.Coloring.mk
      (fun x => if x.down then 0 else 1) ?_⟩, nonempty_homotopyEquiv_suspension_bot⟩
    rintro ⟨a⟩ ⟨b⟩ h
    have : a ≠ b := fun h' => h (by rw [h'])
    revert this
    cases a <;> cases b <;> simp
  · have hne : Nonempty {τ // τ ∈ K} := by
      by_contra h
      exact hK (bot_unique fun τ hτ => (h ⟨⟨τ, hτ⟩⟩).elim)
    exact ⟨_, inferInstance, inferInstance, _,
      isBipartite_relationGraph _, nonempty_homotopyEquiv_nonIncidenceGraph hK⟩

/-- **Corollary 3.8 of arXiv:1007.0418** (J. A. Barmak). The homotopy types of the independence
complexes of finite bipartite graphs, of finite triangle-free graphs and of finite graphs with a
vertex in no triangle, and the homotopy types of the suspensions of finite complexes, are the same.
In (1) and (2) the graphs have at least one vertex. -/
theorem tfae_homotopyEquiv_indepComplex (X : Type*) [TopologicalSpace X] : List.TFAE [
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V), G.IsBipartite ∧
      Nonempty (X ≃ₕ Poly (indepComplex G.Adj)),
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      Nonempty (X ≃ₕ Poly (indepComplex G.Adj)),
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      (∃ v, ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) ∧
        Nonempty (X ≃ₕ Poly (indepComplex G.Adj)),
    ∃ (V : Type) (_ : Finite V) (K : PreAbstractSimplicialComplex V),
      Nonempty (X ≃ₕ Poly (suspension K))] := by
  classical
  tfae_have 1 → 2 := fun ⟨V, h₁, h₂, G, hG, h⟩ => ⟨V, h₁, h₂, G, hG.cliqueFree (by omega), h⟩
  tfae_have 2 → 3 := fun ⟨V, h₁, ⟨v⟩, G, hG, h⟩ => ⟨V, h₁, G, ⟨v, fun a b ha hb hab =>
    hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)⟩, h⟩
  tfae_have 3 → 4 := fun ⟨V, h₁, G, ⟨v, hv⟩, ⟨e⟩⟩ => by
    have := Fintype.ofFinite V
    obtain ⟨L, -, ⟨e'⟩⟩ := exists_homotopyEquiv_suspension hv
    exact ⟨V, h₁, L, ⟨e.trans e'⟩⟩
  tfae_have 4 → 1 := fun ⟨V, h₁, K, ⟨e⟩⟩ => by
    obtain ⟨W, h₁, h₂, G, hG, ⟨e'⟩⟩ := exists_bipartite_homotopyEquiv_suspension K
    exact ⟨W, h₁, h₂, G, hG, ⟨e.trans e'.symm⟩⟩
  tfae_finish

end Bipartite

end TopComb
