module

public import TopComb.Connectivity.NerveConn
public import TopComb.Connectivity.Join
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

/-!
# Common neighbours and the connectivity of clique complexes

For a graph `Γ` on `β` and a set `A` of vertices, `TopComb.CliqueConn.cliqueCx Γ A` is the clique
complex of the subgraph induced on `A` (as a precomplex on `β`). For finite sets `W`, `J` of
vertices, `TopComb.CliqueConn.commonNbhd Γ W J` is the set of vertices of `W` adjacent to every
vertex of `J`. In a clique complex the intersection of the links of the vertices of `J` is the
clique complex of their common neighbourhood.

* `TopComb.isConnBelow_cliqueCx_meshulam`: **Meshulam's theorem** (R. Meshulam, *The clique
  complex and hypergraph matching*, Combinatorica 21 (2001), Theorem 1.2 (1); cited as Theorem 3.1
  in M. Kahle, *Topology of random clique complexes*, Discrete Math. 309 (2009)): if every set of
  at most `m` vertices of `W` has a common neighbour in `W`, the clique complex on `W` is
  `(⌊m/2⌋ - 1)`-connected; with `m = 2k + 2`, it is `k`-connected.
* `TopComb.isConnBelow_cliqueCx_of_commonNbhd`: **Kahle's Lemma 4.2** (Kahle, *Topology of random
  clique complexes*, Lemma 4.2), in the symmetric form of Lemma 12 of arXiv:2210.11316 (Frick,
  Newman): let `anti` be a partial pairing of the vertices such that paired vertices are not
  adjacent and have no common neighbour. If every admissible set (no paired vertices) of at most
  `2k + 1` vertices has a common neighbour, every admissible set of `2k` vertices has a
  path-connected common link, and there is an unpaired vertex or at least `2k + 4` vertices, then
  the clique complex is `k`-connected. With no pairs this is Kahle's lemma.
* `TopComb.isConnBelow_one_cliqueCx_of_connected`: a connected induced graph has path-connected
  clique complex.
* `TopComb.CliqueConn.cliqueCx_collapsesTo_diff`: a vertex dominated by a neighbour (every other
  neighbour of it is a neighbour of that neighbour) is removed by collapses (TauCeti's
  `collapsesTo_deletion_vertex_of_dominated`).

Both proofs cover the clique complex by closed vertex stars and apply the gluing form of Björner's
nerve theorem, `TopComb.isConnBelow_poly_biSup_of_antiRel`: an intersection of stars is a cone
when one of the vertices is adjacent to all others, and otherwise the clique complex of the common
neighbourhood, whose connectivity comes from the induction (Meshulam for three or more vertices,
the lemma itself for two).
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex

namespace TopComb

open NerveConn

namespace CliqueConn

variable {β : Type} (Γ : SimpleGraph β)

/-- The clique complex of the subgraph of `Γ` induced on `A`: the nonempty finite cliques of `Γ`
contained in `A`. -/
def cliqueCx (A : Set β) : PreAbstractSimplicialComplex β where
  faces := {σ | σ.Nonempty ∧ (σ : Set β) ⊆ A ∧ Γ.IsClique (σ : Set β)}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hA, hc⟩
    exact ⟨hne, fun τ hτ hτne => ⟨hτne, (Finset.coe_subset.2 hτ).trans hA,
      hc.subset (Finset.coe_subset.2 hτ)⟩⟩

theorem mem_cliqueCx {A : Set β} {σ : Finset β} :
    σ ∈ cliqueCx Γ A ↔ σ.Nonempty ∧ (σ : Set β) ⊆ A ∧ Γ.IsClique (σ : Set β) :=
  Iff.rfl

/-- The closed neighbourhood of `v`. -/
def cnbhd (v : β) : Set β := {x | x = v ∨ Γ.Adj x v}

open scoped Classical in
/-- The common neighbourhood in `W` of the vertices of `J`. -/
def commonNbhd (W J : Finset β) : Finset β :=
  W.filter fun x => ∀ v ∈ J, Γ.Adj x v

variable {Γ}

open scoped Classical in
theorem mem_commonNbhd {W J : Finset β} {x : β} :
    x ∈ commonNbhd Γ W J ↔ x ∈ W ∧ ∀ v ∈ J, Γ.Adj x v := by
  unfold commonNbhd
  exact Finset.mem_filter

theorem commonNbhd_subset (W J : Finset β) : commonNbhd Γ W J ⊆ W :=
  fun _ hx => (mem_commonNbhd.1 hx).1

theorem commonNbhd_empty (W : Finset β) : commonNbhd Γ W ∅ = W := by
  ext x
  simp [mem_commonNbhd]

theorem commonNbhd_commonNbhd [DecidableEq β] (W J S : Finset β) :
    commonNbhd Γ (commonNbhd Γ W J) S = commonNbhd Γ W (S ∪ J) := by
  ext x
  simp only [mem_commonNbhd, Finset.mem_union]
  constructor
  · rintro ⟨⟨hW, hJ⟩, hS⟩
    exact ⟨hW, fun v hv => hv.elim (hS v) (hJ v)⟩
  · rintro ⟨hW, h⟩
    exact ⟨⟨hW, fun v hv => h v (Or.inr hv)⟩, fun v hv => h v (Or.inl hv)⟩

theorem notMem_of_mem_commonNbhd {W J : Finset β} {x : β} (hx : x ∈ commonNbhd Γ W J) :
    x ∉ J :=
  fun h => Γ.loopless.irrefl x ((mem_commonNbhd.1 hx).2 x h)

theorem disjoint_commonNbhd {W J S : Finset β} (hS : S ⊆ commonNbhd Γ W J) : Disjoint S J :=
  Finset.disjoint_left.2 fun _ hx => notMem_of_mem_commonNbhd (hS hx)

/-- A clique complex on a nonempty set has nonempty polyhedron. -/
theorem nonempty_poly_cliqueCx {A : Set β} {x : β} (hx : x ∈ A) :
    Nonempty (Nerve.Poly (cliqueCx Γ A)) :=
  nonempty_poly_of_mem (σ := {x})
    ⟨Finset.singleton_nonempty x, by simpa using hx, by simp⟩

/-- The clique complex on `W` is the union of the closed stars of the vertices of `W`. -/
theorem biSup_cliqueCx_cnbhd (W : Finset β) :
    (⨆ v ∈ W, cliqueCx Γ (↑W ∩ cnbhd Γ v)) = cliqueCx Γ ↑W := by
  refine SetLike.ext fun σ => ?_
  rw [mem_biSup_finset]
  constructor
  · rintro ⟨v, -, hne, hsub, hc⟩
    exact ⟨hne, hsub.trans Set.inter_subset_left, hc⟩
  · rintro ⟨hne, hsub, hc⟩
    have ⟨x, hx⟩ := hne
    refine ⟨x, hsub hx, hne, fun y hy => ⟨hsub hy, ?_⟩, hc⟩
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr (hc hy hx hyx)

/-- A finite intersection of clique complexes is the clique complex of the intersection. -/
theorem biInf_cliqueCx {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) (A : ι → Set β) :
    (⨅ v ∈ J, cliqueCx Γ (A v)) = cliqueCx Γ (⋂ v ∈ J, A v) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_biInf_finset]
  constructor
  · rintro ⟨hne, h⟩
    obtain ⟨j, hj⟩ := hJ
    exact ⟨hne, Set.subset_iInter₂ fun v hv => (h v hv).2.1, (h j hj).2.2⟩
  · rintro ⟨hne, hsub, hc⟩
    exact ⟨hne, fun v hv => ⟨hne, hsub.trans (Set.iInter₂_subset v hv), hc⟩⟩

variable [DecidableEq β]

/-- A clique complex on a set with a vertex adjacent to all others is a cone. -/
theorem isCone_cliqueCx {A : Set β} {d : β} (hd : d ∈ A) (h : ∀ x ∈ A, x ≠ d → Γ.Adj x d) :
    PreAbstractSimplicialComplex.IsCone (cliqueCx Γ A) d where
  apex_mem := ⟨Finset.singleton_nonempty d, by simpa using hd, by simp⟩
  insert_mem := by
    rintro σ ⟨_, hsub, hc⟩
    refine ⟨Finset.insert_nonempty d σ, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hd hsub
    · rw [Finset.coe_insert]
      exact hc.insert fun x hx hxd => Γ.adj_symm (h x (hsub hx) (Ne.symm hxd))

/-- An intersection of closed stars: a cone if one of the vertices lies in all the closed stars,
and otherwise the clique complex of the common neighbourhood. -/
theorem biInf_star_cases (W J : Finset β) (hJ : J.Nonempty) :
    (∃ d ∈ J, PreAbstractSimplicialComplex.IsCone
      (⨅ v ∈ J, cliqueCx Γ (↑W ∩ cnbhd Γ v)) d) ∨
    ((⨅ v ∈ J, cliqueCx Γ (↑W ∩ cnbhd Γ v)) = cliqueCx Γ ↑(commonNbhd Γ W J) ∧
      ∀ d ∈ J, ¬ d ∈ ⋂ v ∈ J, (↑W ∩ cnbhd Γ v)) := by
  rw [biInf_cliqueCx hJ]
  by_cases hd : ∃ d ∈ J, d ∈ ⋂ v ∈ J, (↑W ∩ cnbhd Γ v)
  · obtain ⟨d, hdJ, hd⟩ := hd
    refine Or.inl ⟨d, hdJ, isCone_cliqueCx hd fun x hx hxd => ?_⟩
    rcases (Set.mem_iInter₂.1 hx d hdJ).2 with h | h
    · exact absurd h hxd
    · exact h
  · push Not at hd
    refine Or.inr ⟨?_, hd⟩
    congr 1
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_coe, mem_commonNbhd]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hJ
      refine ⟨(h j hj).1, fun v hv => ?_⟩
      rcases (h v hv).2 with rfl | h'
      · exact absurd (Set.mem_iInter₂.2 h) (hd x hv)
      · exact h'
    · rintro ⟨hW, h⟩ v hv
      exact ⟨hW, Or.inr (h v hv)⟩

omit [DecidableEq β] in
/-- If no vertex of `J` lies in the closed stars of all vertices of `J`, then `J` has at least two
vertices (the closed star of a vertex contains it). -/
theorem two_le_card_of_not_cone {W J : Finset β} (hJW : J ⊆ W) (hJ : J.Nonempty)
    (h : ∀ d ∈ J, ¬ d ∈ ⋂ v ∈ J, (↑W ∩ cnbhd Γ v)) : 2 ≤ J.card := by
  by_contra hlt
  have hc1 : J.card = 1 := by have := hJ.card_pos; omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc1
  refine h v (Finset.mem_singleton_self v) (Set.mem_iInter₂.2 fun w hw => ?_)
  rw [Finset.mem_singleton] at hw
  subst hw
  exact ⟨hJW (Finset.mem_singleton_self _), Or.inl rfl⟩

open PreAbstractSimplicialComplex in
/-- **Removing a dominated vertex by collapses.** In the clique complex of `Γ` on `A`, a vertex
`v ∈ A` dominated by a neighbour `w ∈ A` (every neighbour of `v` in `A` other than `w` is a
neighbour of `w`) can be removed by collapses. -/
theorem cliqueCx_collapsesTo_diff [Finite β] {A : Set β} {v w : β} (hw : w ∈ A)
    (hvw : Γ.Adj v w) (hdom : ∀ x ∈ A, x ≠ w → Γ.Adj x v → Γ.Adj x w) :
    (cliqueCx Γ A).CollapsesTo (cliqueCx Γ (A \ {v})) := by
  have hdel : deletion (cliqueCx Γ A) {v} = cliqueCx Γ (A \ {v}) := by
    refine SetLike.ext fun σ => ?_
    simp only [mem_deletion, mem_cliqueCx, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨⟨hne, hA, hc⟩, hv⟩
      exact ⟨hne, fun x hx => ⟨hA hx, fun h => hv (h ▸ hx)⟩, hc⟩
    · rintro ⟨hne, hA, hc⟩
      exact ⟨⟨hne, fun x hx => (hA hx).1, hc⟩, fun h => (hA h).2 rfl⟩
  rw [← hdel]
  refine collapsesTo_deletion_vertex_of_dominated (w := w) (fun h => Γ.loopless.irrefl v (h ▸ hvw))
    (Set.toFinite _) ?_
  rintro σ ⟨hne, hA, hc⟩ hv
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · rw [Finset.coe_insert]; exact Set.insert_subset hw hA
  · rw [Finset.coe_insert]
    refine hc.insert fun x hx hwx => ?_
    by_cases hxv : x = v
    · exact hxv ▸ hvw.symm
    · exact (hdom x (hA hx) (Ne.symm hwx) (hc hx hv hxv)).symm

end CliqueConn

open CliqueConn

variable {β : Type} {Γ : SimpleGraph β} [DecidableEq β]

/-- **Meshulam's theorem.** If every set of at most `m` vertices of `W` has a common neighbour in
`W`, the clique complex on `W` is `(⌊m/2⌋ - 1)`-connected. -/
theorem isConnBelow_cliqueCx_meshulam (m : ℕ) (W : Finset β)
    (h : ∀ S ⊆ W, S.card ≤ m → (commonNbhd Γ W S).Nonempty) :
    IsConnBelow (m / 2) (Nerve.Poly (cliqueCx Γ ↑W)) := by
  induction m using Nat.strong_induction_on generalizing W with
  | _ m ih =>
  obtain ⟨x, hx⟩ : W.Nonempty := by
    simpa [commonNbhd_empty] using h ∅ (Finset.empty_subset _) (Nat.zero_le _)
  by_cases hm : m / 2 = 0
  · rw [hm, isConnBelow_zero]
    exact nonempty_poly_cliqueCx (Finset.mem_coe.2 hx)
  rw [← biSup_cliqueCx_cnbhd]
  refine isConnBelow_poly_biSup_of_antiRel (anti := fun _ _ => False) ⟨fun _ _ h => h, fun _ h => h,
    fun _ _ _ h => h.elim⟩ _ (fun _ _ h => h.elim) (m / 2) W
    (Or.inl ⟨x, hx, fun _ _ h => h⟩) fun J hJW hJ hJc _ => ?_
  rcases biInf_star_cases W J hJ with ⟨d, -, hcone⟩ | ⟨heq, hnd⟩
  · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _
  rw [heq]
  have h2 := two_le_card_of_not_cone hJW hJ hnd
  have hlt : m - J.card < m := by omega
  refine (ih (m - J.card) hlt (commonNbhd Γ W J) fun S hS hSc => ?_).mono (by omega)
  rw [commonNbhd_commonNbhd]
  refine h _ (Finset.union_subset (hS.trans (commonNbhd_subset _ _)) hJW) ?_
  have := Finset.card_union_le S J
  omega

/-- Adjoining to `J` a set of common neighbours of `J` keeps admissibility, since paired vertices
are not adjacent. -/
theorem NerveConn.Adm.union_commonNbhd {anti : β → β → Prop} (ha : AntiRel anti)
    (hadj : ∀ u v, anti u v → ¬ Γ.Adj u v) {W J S : Finset β} (hJ : Adm anti J)
    (hS : Adm anti S) (hSJ : S ⊆ commonNbhd Γ W J) : Adm anti (S ∪ J) := by
  have hc : ∀ s ∈ S, ∀ v ∈ J, ¬ anti s v := fun s hs v hv hsv =>
    hadj s v hsv ((mem_commonNbhd.1 (hSJ hs)).2 v hv)
  intro a ha' b hb'
  rw [Finset.mem_union] at ha' hb'
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact hS a ha' b hb'
  · exact hc a ha' b hb'
  · exact fun h => hc b hb' a ha' (ha.symm a b h)
  · exact hJ a ha' b hb'

/-- **Kahle's Lemma 4.2, symmetric form** (Lemma 12 of arXiv:2210.11316 for a general partial
pairing `anti`). Paired vertices are non-adjacent and have no common neighbour. If every
admissible set of at most `2k + 1` vertices of `W` has a common neighbour in `W`, every
admissible set of exactly `2k` vertices has path-connected common link (the clique complex of its
common neighbourhood), and `W` has an unpaired vertex or at least `2k + 4` vertices, then the
clique complex on `W` is `k`-connected. -/
theorem isConnBelow_cliqueCx_of_commonNbhd {anti : β → β → Prop} [DecidableRel anti]
    (ha : AntiRel anti) (hadj : ∀ u v, anti u v → ¬ Γ.Adj u v)
    (hcn : ∀ u v x, anti u v → ¬ (Γ.Adj x u ∧ Γ.Adj x v)) (k : ℕ) (W : Finset β)
    (hCN : ∀ S ⊆ W, Adm anti S → S.card ≤ 2 * k + 1 → (commonNbhd Γ W S).Nonempty)
    (hCC : ∀ S ⊆ W, Adm anti S → S.card = 2 * k →
      IsConnBelow 1 (Nerve.Poly (cliqueCx Γ ↑(commonNbhd Γ W S))))
    (hW : (∃ i ∈ W, ∀ j ∈ W, ¬ anti i j) ∨ 2 * k + 4 ≤ W.card) :
    IsConnBelow (k + 1) (Nerve.Poly (cliqueCx Γ ↑W)) := by
  induction k generalizing W with
  | zero =>
    have h := hCC ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _)) rfl
    rwa [commonNbhd_empty] at h
  | succ k ih =>
  rw [← biSup_cliqueCx_cnbhd]
  refine isConnBelow_poly_biSup_of_antiRel ha _ ?_ (k + 1 + 1) W (by omega)
    fun J hJW hJ hJc hJa => ?_
  · intro u v huv
    refine le_bot_iff.1 fun σ hσ => ?_
    obtain ⟨⟨hne, hu, -⟩, ⟨-, hv, -⟩⟩ := hσ
    obtain ⟨x, hx⟩ := hne
    rcases (hu hx).2 with rfl | hxu <;> rcases (hv hx).2 with h | hxv
    · exact ha.irrefl _ (h ▸ huv)
    · exact hadj _ _ huv hxv
    · subst h
      exact hadj _ _ huv (Γ.adj_symm hxu)
    · exact hcn u v x huv ⟨hxu, hxv⟩
  rcases biInf_star_cases W J hJ with ⟨d, -, hcone⟩ | ⟨heq, hnd⟩
  · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _
  rw [heq]
  have h2 := two_le_card_of_not_cone hJW hJ hnd
  -- common neighbours of `S ∪ J` for admissible `S` in the common neighbourhood of `J`
  have hCN' : ∀ S ⊆ commonNbhd Γ W J, Adm anti S → S.card + J.card ≤ 2 * (k + 1) + 1 →
      (commonNbhd Γ (commonNbhd Γ W J) S).Nonempty := by
    intro S hS hSa hSc
    rw [commonNbhd_commonNbhd]
    refine hCN _ (Finset.union_subset (hS.trans (commonNbhd_subset _ _)) hJW)
      (Adm.union_commonNbhd ha hadj hJa hSa hS) ?_
    have := Finset.card_union_le S J
    omega
  by_cases hJ2 : J.card = 2
  · -- two vertices: the lemma one dimension lower
    refine (ih (commonNbhd Γ W J) (fun S hS hSa hSc => hCN' S hS hSa (by omega))
      (fun S hS hSa hSc => ?_) ?_).mono (by omega)
    · rw [commonNbhd_commonNbhd]
      refine hCC _ (Finset.union_subset (hS.trans (commonNbhd_subset _ _)) hJW)
        (Adm.union_commonNbhd ha hadj hJa hSa hS) ?_
      rw [Finset.card_union_of_disjoint (disjoint_commonNbhd hS)]
      omega
    · obtain ⟨x, hx⟩ := hCN J hJW hJa (by omega)
      obtain ⟨v, hv⟩ := hJ
      exact Or.inl ⟨x, hx, fun j hj hxj =>
        hcn x j v hxj ⟨Γ.adj_symm ((mem_commonNbhd.1 hx).2 v hv),
          Γ.adj_symm ((mem_commonNbhd.1 hj).2 v hv)⟩⟩
  · -- three or more vertices: Meshulam's theorem
    refine (isConnBelow_cliqueCx_meshulam (2 * (k + 1) + 1 - J.card) (commonNbhd Γ W J)
      fun S hS hSc => hCN' S hS ?_ (by omega)).mono (by omega)
    intro a haS b hbS hab
    obtain ⟨v, hv⟩ := hJ
    exact hcn a b v hab ⟨Γ.adj_symm ((mem_commonNbhd.1 (hS haS)).2 v hv),
      Γ.adj_symm ((mem_commonNbhd.1 (hS hbS)).2 v hv)⟩

/-- **Induced subcomplexes of the boundary of a cross-polytope.** Let `anti` be a partial pairing
and let `Γ` join two distinct vertices iff they are not paired (the cocktail party graph), so that
the clique complex of `Γ` is the deleted join of a simplex, the boundary of a cross-polytope. Its
induced subcomplex on a nonempty finite set `W` is `(⌊|W|/2⌋ - 2)`-connected: a cone if `W`
contains an unpaired vertex, and the boundary of a cross-polytope on `|W|/2` pairs, a sphere of
dimension `|W|/2 - 1`, otherwise. -/
theorem isConnBelow_cliqueCx_of_adj_iff {anti : β → β → Prop} (ha : AntiRel anti)
    (hΓ : ∀ u w, Γ.Adj u w ↔ u ≠ w ∧ ¬ anti u w) (W : Finset β) (hW : W.Nonempty) :
    IsConnBelow (W.card / 2 - 1) (Nerve.Poly (cliqueCx Γ ↑W)) := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst hn
  by_cases hA : ∃ y ∈ W, ∀ j ∈ W, ¬ anti y j
  · obtain ⟨y, hy, hy'⟩ := hA
    refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (isCone_cliqueCx (Finset.mem_coe.2 hy) fun x hx hxy => ?_) _
    exact (hΓ x y).2 ⟨hxy, fun h => hy' x hx (ha.symm x y h)⟩
  push Not at hA
  obtain ⟨y, hy⟩ := hW
  obtain ⟨y', hy', hyy'⟩ := hA y hy
  have hne : y ≠ y' := fun h => ha.irrefl y (h ▸ hyy')
  by_cases hsmall : W.card / 2 - 1 = 0
  · rw [hsmall, isConnBelow_zero]
    exact nonempty_poly_cliqueCx (Finset.mem_coe.2 hy)
  -- `W = (W ∖ {y'}) ∪ (W ∖ {y})`, two cones meeting in `W ∖ {y, y'}`
  set A := cliqueCx Γ ↑(W.erase y')
  set B := cliqueCx Γ ↑(W.erase y)
  have hsup : A ⊔ B = cliqueCx Γ ↑W := by
    refine SetLike.ext fun σ => ?_
    change σ ∈ A ∨ σ ∈ B ↔ _
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2.trans (by simp), h3⟩
      · exact ⟨h1, h2.trans (by simp), h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hy'σ : y' ∈ σ
      · refine Or.inr ⟨h1, fun x hx => ?_, h3⟩
        refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun hxy => ?_, h2 hx⟩)
        subst hxy
        exact ((hΓ x y').1 (h3 hx hy'σ hne)).2 hyy'
      · exact Or.inl ⟨h1, fun x hx => Finset.mem_coe.2 (Finset.mem_erase.2
          ⟨fun hxy => hy'σ (hxy ▸ hx), h2 hx⟩), h3⟩
  have hinf : A ⊓ B = cliqueCx Γ ↑((W.erase y').erase y) := by
    refine SetLike.ext fun σ => ?_
    change σ ∈ A ∧ σ ∈ B ↔ _
    simp only [A, B, mem_cliqueCx, Finset.coe_erase]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨-, h2', -⟩⟩
      exact ⟨h1, fun x hx => ⟨h2 hx, (h2' hx).2⟩, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun x hx => (h2 hx).1, h3⟩,
        ⟨h1, fun x hx => ⟨((h2 hx).1).1, (h2 hx).2⟩, h3⟩⟩
  have hyW : y ∈ W.erase y' := Finset.mem_erase.2 ⟨hne, hy⟩
  have hcard : ((W.erase y').erase y).card = W.card - 2 := by
    rw [Finset.card_erase_of_mem hyW, Finset.card_erase_of_mem hy']
    omega
  have hm : W.card / 2 - 1 = (W.card / 2 - 2) + 1 := by omega
  rw [← hsup, hm]
  refine isConnBelow_poly_sup ⊤ ?_ ?_ ?_
  · refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (isCone_cliqueCx (Finset.mem_coe.2 hyW) fun x hx hxy => ?_) _
    refine (hΓ x y).2 ⟨hxy, fun h => ?_⟩
    have hx' := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    exact hx'.1 (ha.unique y x y' (ha.symm x y h) hyy')
  · refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (isCone_cliqueCx (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne.symm, hy'⟩))
        fun x hx hxy => ?_) _
    refine (hΓ x y').2 ⟨hxy, fun h => ?_⟩
    have hx' := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    exact hx'.1 (ha.unique y' x y (ha.symm x y' h) (ha.symm y y' hyy'))
  · rw [hinf]
    have hne' : ((W.erase y').erase y).Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    exact (ih _ (by omega) ((W.erase y').erase y) hne' hcard).mono (by omega)

omit [DecidableEq β] in
/-- A connected induced graph has a path-connected clique complex. -/
theorem isConnBelow_one_cliqueCx_of_connected [Finite β] {A : Set β}
    (h : (Γ.induce A).Connected) : IsConnBelow 1 (Nerve.Poly (cliqueCx Γ A)) := by
  classical
  set P := cliqueCx Γ A
  have hv : ∀ a : β, ({a} : Finset β) ∈ P ↔ a ∈ A := fun a =>
    ⟨fun ha => ha.2.1 (by simp), fun ha => ⟨Finset.singleton_nonempty a, by simpa using ha,
      by simp⟩⟩
  obtain ⟨⟨a₀, ha₀⟩⟩ := h.nonempty
  have : Nonempty {a : β // ({a} : Finset β) ∈ P} := ⟨⟨a₀, (hv a₀).2 ha₀⟩⟩
  refine (IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph ⊤
    (PreAbstractSimplicialComplex.le_top P)) 1).1 (isConnBelow_one_of_connected_graph _ ?_)
  -- vertices joined by a walk of the induced graph lie in one edge component
  have hwalk : ∀ (u w : A) (p : (Γ.induce A).Walk u w),
      VertexComponents.ofVertex (PreCx.toCx P) ⟨u.1, (hv u.1).2 u.2⟩ =
        VertexComponents.ofVertex (PreCx.toCx P) ⟨w.1, (hv w.1).2 w.2⟩ := by
    intro u w p
    induction p with
    | nil => rfl
    | @cons u u' w hadj p ih =>
      refine Eq.trans (Quot.sound ?_) ih
      change Finset.map _ _ ∈ P
      rw [Finset.map_insert, Finset.map_singleton]
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact u.2
        · exact u'.2
      · rw [Finset.coe_insert, Finset.coe_singleton]
        exact SimpleGraph.isClique_pair.2 fun _ => hadj
  intro v w
  obtain ⟨p⟩ := h.preconnected ⟨v.1, (hv v.1).1 v.2⟩ ⟨w.1, (hv w.1).1 w.2⟩
  exact hwalk _ _ p

end TopComb
