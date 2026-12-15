module

public import TopComb.Tverberg.HellMatching
public import TopComb.Tverberg.HellPaths
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tverberg's theorem with graph constraints

The common frame of Hell (arXiv:0704.2713) and Engström (arXiv:1002.3447): for a graph `G` on
the vertices of `Δ_N`, the `r`-fold deleted join of the complex of faces containing no edge of `G`
is the independence complex of `G □ K_r`. If `r` is a prime power and this complex is
`((r - 1) * k - 1)`-connected, the deleted join has no `𝔖_r`-map to `W_r^{⊕k} ∖ {0}`
(`TopComb.not_exists_srMap_deletedJoin_avoidEdges`). Hence, if the complex is `(N - 1)`-connected,
every continuous map `Δ_N → ℝ^d` with `(r - 1) * (d + 1) ≤ N` has `r` pairwise disjoint faces with
a common image point, none containing an edge of `G` (`TopComb.tverbergCx_avoidGraph`).

With the connectivity lemmas of `TopComb.Tverberg.Engstrom` and `TopComb.Tverberg.HellPaths` this
gives Engström's Theorem 4.8 of arXiv:1710.09434 (`TopComb.tverbergCx_engstrom`), graphs of
maximum degree two for `r ≥ 7` as a case of Engström's theorem
(`TopComb.tverbergCx_avoidMaxDegTwo`; `TopComb.Tverberg.HellCycles` proves this for `r ≥ 5`,
Theorem 3.3 of arXiv:1710.09434), and Hell's Theorem 3.3 for disjoint unions of paths and `r ≥ 4`
(`TopComb.tverbergCx_avoidPaths`).
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace AbstractSimplicialComplex TopComb.IndCx

namespace TopComb

variable {r N d : ℕ}

/-- The independence complex of `G □ K_r`: a vertex `(v, i)` puts the vertex `v` of `Δ_N` into
the `i`-th face, and a face uses each vertex of `Δ_N` once and no edge of `G` within one part. -/
abbrev graphBoxCx (G : SimpleGraph (Fin (N + 1))) (r : ℕ) :
    AbstractSimplicialComplex (Σ _ : Fin (N + 1), Fin r) :=
  indCx (boxGraph G r)

/-- The faces of `Δ_N` containing no edge of `G`. -/
abbrev Cx.avoidEdges (G : SimpleGraph (Fin (N + 1))) : Cx N :=
  (Cx.full N).avoid {e | ∃ v w, G.Adj v w ∧ e = {v, w}}

variable {G : SimpleGraph (Fin (N + 1))}

/-- Barycentric coordinates of a point of `Ind(G □ K_r)`, grouped by their part. -/
def graphBoxToJ (x : (graphBoxCx G r).Realization) : Fin r → Fin (N + 1) → ℝ :=
  fun i v => x.1 ⟨v, i⟩

theorem continuous_graphBoxToJ :
    Continuous (graphBoxToJ : (graphBoxCx G r).Realization → _) :=
  continuous_pi fun i => continuous_pi fun v =>
    (continuous_apply (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r)).comp (continuous_realization_coe _)

private theorem not_adj_of_ne_zero (x : (graphBoxCx G r).Realization)
    {a b : Σ _ : Fin (N + 1), Fin r} (ha : x.1 a ≠ 0) (hb : x.1 b ≠ 0) :
    ¬ (boxGraph G r).Adj a b :=
  (support_mem _ x).2 a (Finsupp.mem_support_iff.2 ha) b (Finsupp.mem_support_iff.2 hb)

theorem graphBoxToJ_mem_J (x : (graphBoxCx G r).Realization) : graphBoxToJ x ∈ J r N := by
  refine ⟨fun i v => Realization.nonneg _ x _, ?_, ?_⟩
  · have h := Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro i j hij
    apply disjoint_left.2
    intro v hvi hvj
    exact not_adj_of_ne_zero (a := ⟨v, i⟩) (b := ⟨v, j⟩) x
      (mem_supp.1 hvi : graphBoxToJ x i v ≠ 0) (mem_supp.1 hvj : graphBoxToJ x j v ≠ 0)
      (Or.inl ⟨rfl, hij⟩)

/-- Points of `Ind(G □ K_r)` have no edge of `G` in the support of any part. -/
theorem graphBoxToJ_mem_SigmaK (x : (graphBoxCx G r).Realization) :
    graphBoxToJ x ∈ SigmaK (Cx.avoidEdges G) (fun _ => N) := by
  refine ⟨⟨graphBoxToJ_mem_J x, 1, fun i => ?_⟩, fun i hne => ⟨hne, ?_⟩⟩
  · exact (card_le_univ _).trans (by simp)
  · rintro e ⟨v, w, hvw, rfl⟩ hsub
    exact not_adj_of_ne_zero (a := ⟨v, i⟩) (b := ⟨w, i⟩) x
      (mem_supp.1 (hsub (mem_insert_self v {w})) : graphBoxToJ x i v ≠ 0)
      (mem_supp.1 (hsub (by simp : w ∈ ({v, w} : Finset _))) : graphBoxToJ x i w ≠ 0)
      (Or.inr ⟨hvw, rfl⟩)

/-- Permuting the parts acts simplicially on `Ind(G □ K_r)`. -/
instance graphBoxCx_isSimplicialAction {H : Type*} [Group H] [MulAction H (Fin r)] :
    (graphBoxCx G r).IsSimplicialAction H := by
  refine ⟨fun g σ hσ => ⟨hσ.1.map, fun a ha b hb hab => ?_⟩⟩
  obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
  refine hσ.2 a' ha' b' hb' ?_
  obtain ⟨a₁, a₂⟩ := a'
  obtain ⟨b₁, b₂⟩ := b'
  simp only [Function.Embedding.coeFn_mk, Sigma.smul_mk, boxGraph_adj] at hab
  rw [boxGraph_adj]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun h => h2 (congrArg (g • ·) h)⟩
  · exact Or.inr ⟨h1, MulAction.injective g h2⟩

/-- The coordinate map from `Ind(G □ K_r)` commutes with permutations of the parts. -/
theorem graphBoxToJ_eq_tupAct {H : Type*} [Group H] [MulAction H (Fin r)] (g : H)
    (x y : (graphBoxCx G r).Realization) (h : y.1 = Finsupp.mapDomain (g • ·) x.1) :
    graphBoxToJ y = tupAct (MulAction.toPerm g) (graphBoxToJ x) := by
  funext i v
  have hv : (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r) = g • ⟨v, g⁻¹ • i⟩ := by
    simp only [Sigma.smul_mk, smul_inv_smul]
  change y.1 ⟨v, i⟩ = _
  rw [h, hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  rfl

/-- **The equivariant obstruction behind Hell's reduction** (arXiv:0704.2713; §2 of
arXiv:1002.3447): for a prime power `r` and `k ≥ 1`, if the independence complex of `G □ K_r` is
`((r - 1) * k - 1)`-connected, there is no `𝔖_r`-map from the `r`-fold deleted join of the faces
of `Δ_N` containing no edge of `G` to `W_r^{⊕k} ∖ {0}`. -/
theorem not_exists_srMap_deletedJoin_avoidEdges (hpp : IsPrimePow r) {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin (N + 1)))
    (hconn : IsConnBelow ((r - 1) * k) (graphBoxCx G r).Realization) :
    ¬ ∃ F : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin k → ℝ,
      IsSrMap tupAct tupAct (SigmaK (Cx.avoidEdges G) (fun _ => N)) (Wne r k) F := by
  classical
  rintro ⟨F, hF⟩
  have hr : 2 ≤ r := hpp.two_le
  let _ : MulAction (Equiv.Perm (Fin r)) (graphBoxCx G r).Realization :=
    (graphBoxCx G r).realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) (graphBoxCx G r).Realization :=
    (graphBoxCx G r).continuousConstSMul_realization _
  have hconn' : IsNConnected ((r - 1) * k - 1) (graphBoxCx G r).Realization := by
    apply isConnBelow_succ_iff_isNConnected.1
    exact hconn.mono (by
      have : 0 < (r - 1) * k := Nat.mul_pos (by omega) (by omega)
      omega)
  have hmem := graphBoxToJ_mem_SigmaK (G := G) (r := r)
  apply not_isNConnected_of_map_Wne hpp (Volovikov.not_equivariant_of_isNConnected r k)
    (hF.continuousOn.comp_continuous continuous_graphBoxToJ hmem)
    (fun x => hF.mapsTo (hmem x)) (fun π x => ?_) hconn'
  have hx := graphBoxToJ_eq_tupAct π x (π • x) (realizationMulAction_smul_val _ π x)
  have hπ : MulAction.toPerm π = π := Equiv.ext fun _ => rfl
  rw [hπ] at hx
  change F (graphBoxToJ (π • x)) = tupAct π (F (graphBoxToJ x))
  rw [hx, hF.equivariant π (hmem x)]

/-- **Hell's reduction** (arXiv:0704.2713; §2 of arXiv:1002.3447): for a prime power `r`, if
the independence complex of `G □ K_r` is `(N - 1)`-connected, then forbidding the edges of `G`
preserves the Tverberg property of every simplex of dimension at least `(r - 1) * (d + 1)`. -/
theorem tverbergCx_avoidGraph (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1) ≤ N)
    (G : SimpleGraph (Fin (N + 1))) (hconn : IsConnBelow N (graphBoxCx G r).Realization) :
    TverbergCx r d (Cx.avoidEdges G) := by
  classical
  have hr : 2 ≤ r := hpp.two_le
  intro f hf
  by_contra hno
  have hno' : NoCoincidence (Cx.avoidEdges G) (fun _ : Fin r => N) f := by
    intro σ hσ hK hm
    exact hno ⟨σ, hK, hσ.2, hm⟩
  exact not_exists_srMap_deletedJoin_avoidEdges hpp (Nat.succ_pos d) G (hconn.mono hN)
    (exists_srMap_SigmaK_of_PiK (by omega) (Cx.avoidEdges G) (isSrMap_testPi_PiK hf hno'))

/-- **Engström's theorem**, Theorem 4.8 of arXiv:1710.09434 (arXiv:1002.3447, Theorem 3.7):
for a prime power `r` and a graph `G` on the vertices of `Δ_N` with `2|N(v)| + |N²(v)| < r` for
every vertex `v`, forbidding the edges of `G` preserves the Tverberg property of every simplex of
dimension at least `(r - 1) * (d + 1)`. Here `N²(v)` is the set of vertices at distance two. -/
theorem tverbergCx_engstrom (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1) ≤ N)
    (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (h : ∀ v, 2 * (nbr G univ v).card + (nbr2 G univ v).card < r) :
    TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_avoidGraph hpp hN G ?_
  simpa using isConnBelow_indCx_boxGraph_of_engstrom (q := r) h

/-- In a graph of maximum degree two, every vertex has at most two vertices at distance two. -/
theorem card_nbr2_le_of_maxDeg_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, (nbr G univ v).card ≤ 2) (v : V) :
    (nbr2 G univ v).card ≤ 2 := by
  have hsub : nbr2 G univ v ⊆ (nbr G univ v).biUnion fun w => (nbr G univ w).erase v := by
    intro u hu
    obtain ⟨-, huv, -, w, -, hvw, hwu⟩ := mem_filter.1 hu
    exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hvw⟩,
      mem_erase.2 ⟨huv, mem_filter.2 ⟨mem_univ _, hwu⟩⟩⟩
  have hone : ∀ w ∈ nbr G univ v, ((nbr G univ w).erase v).card ≤ 1 := by
    intro w hw
    have hvw : v ∈ nbr G univ w := mem_filter.2 ⟨mem_univ _, G.adj_symm (mem_filter.1 hw).2⟩
    rw [card_erase_of_mem hvw]
    have := hdeg w
    omega
  calc (nbr2 G univ v).card ≤ _ := card_le_card hsub
    _ ≤ ∑ w ∈ nbr G univ v, ((nbr G univ w).erase v).card := card_biUnion_le
    _ ≤ ∑ _w ∈ nbr G univ v, 1 := sum_le_sum hone
    _ ≤ 2 := by simpa using hdeg v

/-- Graphs of maximum degree two for `r ≥ 7`, as a case of Engström's theorem: for a prime power
`r ≥ 7` and a graph `G` of maximum degree two on the vertices of `Δ_N`, forbidding the edges of
`G` preserves the Tverberg property of every simplex of dimension at least `(r - 1) * (d + 1)`.
`TopComb.Tverberg.HellCycles` proves this for `r ≥ 5` (Theorem 3.3 of arXiv:1710.09434,
`TopComb.tverbergCx_avoidMaxDegTwo_of_five_le`). -/
theorem tverbergCx_avoidMaxDegTwo (hpp : IsPrimePow r) (hr : 7 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hdeg : ∀ v, (nbr G univ v).card ≤ 2) : TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_engstrom hpp hN G fun v => ?_
  have := hdeg v
  have := card_nbr2_le_of_maxDeg_two hdeg v
  omega

/-- **Hell's theorem for paths**, Theorem 3.3 of arXiv:1710.09434: for a prime power `r ≥ 4`
and a disjoint union of paths `G` on the vertices of `Δ_N` (every induced subgraph has maximum
degree at most two and a vertex of degree at most one), forbidding the edges of `G` preserves the
Tverberg property of every simplex of dimension at least `(r - 1) * (d + 1)`. -/
theorem tverbergCx_avoidPaths (hpp : IsPrimePow r) (hr : 4 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hdeg : ∀ (U : Finset (Fin (N + 1))) z, (nbr G U z).card ≤ 2)
    (hleaf : ∀ U : Finset (Fin (N + 1)), U.Nonempty → ∃ v ∈ U, (nbr G U v).card ≤ 1) :
    TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_avoidGraph hpp hN G ?_
  simpa using isConnBelow_indCx_boxGraph_of_paths (q := r) hr hdeg hleaf

/-- Hell's theorem for paths (Theorem 3.3 of arXiv:1710.09434), for a graph given with an
injective rank in which every vertex has at most one neighbour of larger and at most one of
smaller rank. -/
theorem tverbergCx_avoidPaths_of_rank (hpp : IsPrimePow r) (hr : 4 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (φ : Fin (N + 1) → ℕ) (hφ : Function.Injective φ)
    (hup : ∀ x y z, G.Adj x y → G.Adj x z → φ x < φ y → φ x < φ z → y = z)
    (hdown : ∀ x y z, G.Adj x y → G.Adj x z → φ y < φ x → φ z < φ x → y = z) :
    TverbergCx r d (Cx.avoidEdges G) :=
  have h := pathConditions_of_rank φ hφ hup hdown
  tverbergCx_avoidPaths hpp hr hN G h.1 h.2

section LinearForest

variable {V : Type} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

theorem nbr_univ_eq_neighborFinset (v : V) : nbr H univ v = H.neighborFinset v := by
  ext u
  simp [mem_nbr]

/-- Every nonempty set of vertices of a forest contains a vertex with at most one neighbour in
the set. -/
theorem exists_card_nbr_le_one_of_isAcyclic (h : H.IsAcyclic) (U : Finset V)
    (hU : U.Nonempty) : ∃ v ∈ U, (nbr H U v).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  let K := H.induce (U : Set V)
  have hK : K.IsAcyclic := h.induce _
  have : Nonempty (U : Set V) := ⟨⟨_, hU.choose_spec⟩⟩
  have hdeg : ∀ x : (U : Set V), K.degree x = (nbr H U x).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact mem_nbr.2 ⟨y.2, hy⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro u hu
      obtain ⟨hu, hadj⟩ := mem_nbr.1 hu
      exact ⟨⟨u, hu⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hadj, rfl⟩
  have hsum := K.sum_degrees_eq_twice_card_edges
  have hedge := hK.ncard_edgeSet_add_one_le_card
  rw [Set.ncard_eq_toFinset_card' K.edgeSet, Nat.card_eq_fintype_card] at hedge
  have hlow : ∑ x : (U : Set V), 2 ≤ ∑ x : (U : Set V), K.degree x :=
    sum_le_sum fun x _ => by rw [hdeg]; exact hcon x x.2
  rw [sum_const, card_univ, smul_eq_mul] at hlow
  change _ = 2 * K.edgeSet.toFinset.card at hsum
  omega

end LinearForest

/-- **Hell's theorem for paths**, Theorem 3.3 of arXiv:1710.09434, for a forest `G` of maximum
degree at most two (a disjoint union of paths) on the vertices of `Δ_N` and a prime power
`r ≥ 4`. -/
theorem tverbergCx_avoidLinearForest (hpp : IsPrimePow r) (hr : 4 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2) : TverbergCx r d (Cx.avoidEdges G) := by
  refine tverbergCx_avoidPaths hpp hr hN G (fun U z => ?_)
    (exists_card_nbr_le_one_of_isAcyclic hacyc)
  calc (nbr G U z).card ≤ (nbr G univ z).card :=
        card_le_card (filter_subset_filter _ (subset_univ U))
    _ ≤ 2 := by rw [nbr_univ_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
                exact hdeg z

end TopComb
