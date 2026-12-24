module

public import TopComb.Hom.HomologyTestBound
public import TopComb.Hom.PathComponents

@[expose] public section

/-!
# Homology tests for a graph glued from two graphs

Let `G` be the union of two graphs `G₁` and `G₂` that share `t ≥ 1` vertices, such that any two of
the common vertices have distance at least `3` in `G` (`HomComplex.IsFarUnion`).

* `HomComplex.IsFarUnion.homeomorphTriangle`: if `G₂` has no triangle, then
  `Hom(K₃, G) ≅ Hom(K₃, G₁)`; the homology tests with `K₃` for `G` and `G₁` give the same bound.
* `HomComplex.IsFarUnion.not_isZero_reducedHomology_one`: if `G₁` and `G₂` are connected and not
  bipartite, then `H̃₁(Hom(K₂, G); 𝔽₂) ≠ 0`. The homology test with `K₂` gives the bound `3`
  (`HomComplex.IsFarUnion.homologyTestBound_edge`), for all chromatic numbers of `G₁` and `G₂`.
* `HomComplex.glueGraph`: the graph obtained from `G₁` and `G₂` by identifying the vertices `f i`
  of `G₁` with the vertices `g i` of `G₂`.

For the second statement, the points of `Hom(K₂, G)` that have an edge of `G₁` in the product of
their supports form a path-connected open set, and so do those with an edge of `G₂`. In a point of
the intersection one of the two vectors is concentrated in a common vertex `v`. So the intersection
is not connected: one part consists of the points whose first vector is concentrated in `v`. The
Mayer–Vietoris sequence gives a class in degree `1`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 19.19, pp. 345–346.
-/

noncomputable section

namespace TopComb.HomComplex

open Finset CategoryTheory CategoryTheory.Limits TauCeti

variable {V V₁ V₂ : Type}

/-! ### Unions of two graphs with few common vertices -/

/-- The graph `G` is the union of the graphs `G₁` and `G₂`, embedded by `j₁` and `j₂`; every vertex
of `G` belongs to one of them, and two different common vertices have distance at least `3`
in `G`. -/
structure IsFarUnion (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G : SimpleGraph V) (j₁ : V₁ ↪ V)
    (j₂ : V₂ ↪ V) : Prop where
  /-- The edges of `G` are the edges of the two graphs. -/
  eq_sup : G = G₁.map j₁ ⊔ G₂.map j₂
  /-- The vertices of `G` are the vertices of the two graphs. -/
  cover : ∀ v, v ∈ Set.range j₁ ∨ v ∈ Set.range j₂
  /-- Two different common vertices have distance at least `3`. -/
  far : ∀ u ∈ Set.range j₁ ∩ Set.range j₂, ∀ v ∈ Set.range j₁ ∩ Set.range j₂, u ≠ v → 3 ≤ G.dist u v

namespace IsFarUnion

variable {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G : SimpleGraph V} {j₁ : V₁ ↪ V} {j₂ : V₂ ↪ V}

theorem adj_iff (h : IsFarUnion G₁ G₂ G j₁ j₂) {u v : V} :
    G.Adj u v ↔ (G₁.map j₁).Adj u v ∨ (G₂.map j₂).Adj u v := by rw [h.eq_sup]; rfl

/-- The roles of the two graphs can be exchanged. -/
theorem symm (h : IsFarUnion G₁ G₂ G j₁ j₂) : IsFarUnion G₂ G₁ G j₂ j₁ :=
  ⟨by rw [h.eq_sup, sup_comm], fun v => (h.cover v).symm,
    fun u hu v hv => h.far u hu.symm v hv.symm⟩

/-- The inclusion of the first graph. -/
def homLeft (h : IsFarUnion G₁ G₂ G j₁ j₂) : G₁.Adj →r G.Adj :=
  ⟨j₁, fun hab => h.adj_iff.mpr (Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hab, rfl, rfl⟩))⟩

theorem mem_range_of_adj {W : Type} {H : SimpleGraph W} {j : W ↪ V} {u v : V}
    (h : (H.map j).Adj u v) : u ∈ Set.range j ∧ v ∈ Set.range j := by
  obtain ⟨a, b, -, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

/-- Two common vertices are not adjacent. -/
theorem not_adj (h : IsFarUnion G₁ G₂ G j₁ j₂) {u v : V} (hu : u ∈ Set.range j₁ ∩ Set.range j₂)
    (hv : v ∈ Set.range j₁ ∩ Set.range j₂) : ¬ G.Adj u v := fun hadj => by
  have := h.far u hu v hv hadj.ne
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
  omega

/-- Two different common vertices have no common neighbour. -/
theorem eq_of_adj_adj (h : IsFarUnion G₁ G₂ G j₁ j₂) {u v w : V}
    (hu : u ∈ Set.range j₁ ∩ Set.range j₂) (hv : v ∈ Set.range j₁ ∩ Set.range j₂)
    (huw : G.Adj u w) (hvw : G.Adj v w) : u = v := by
  by_contra hne
  have := h.far u hu v hv hne
  have h2 := G.dist_le (.cons huw (.cons hvw.symm .nil))
  simp at h2
  omega

/-- If a vertex has neighbours along an edge of `G₁` and along an edge of `G₂`, it is a common
vertex, and every other common neighbour of these two neighbours is equal to it. -/
theorem eq_of_mixed (h : IsFarUnion G₁ G₂ G j₁ j₂) {a a' b₁ b₂ : V} (h₁ : (G₁.map j₁).Adj a b₁)
    (h₂ : (G₂.map j₂).Adj a b₂) (h₁' : G.Adj a' b₁) (h₂' : G.Adj a' b₂) : a' = a := by
  have ha : a ∈ Set.range j₁ ∩ Set.range j₂ := ⟨(mem_range_of_adj h₁).1, (mem_range_of_adj h₂).1⟩
  have hab₁ : G.Adj a b₁ := h.adj_iff.mpr (Or.inl h₁)
  have hab₂ : G.Adj a b₂ := h.adj_iff.mpr (Or.inr h₂)
  rcases h.adj_iff.mp h₁' with h₃ | h₃
  · rcases h.adj_iff.mp h₂' with h₄ | h₄
    · exact (h.not_adj ha ⟨(mem_range_of_adj h₄).2, (mem_range_of_adj h₂).2⟩ hab₂).elim
    · exact h.eq_of_adj_adj ⟨(mem_range_of_adj h₃).1, (mem_range_of_adj h₄).1⟩ ha h₁' hab₁
  · exact (h.not_adj ha ⟨(mem_range_of_adj h₁).2, (mem_range_of_adj h₃).2⟩ hab₁).elim

/-- The union of two connected graphs with a common vertex is connected. -/
theorem connected (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (hne : (Set.range j₁ ∩ Set.range j₂).Nonempty) : G.Connected := by
  obtain ⟨v, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := hne
  have key : ∀ u, G.Reachable u (j₁ a) := fun u => by
    rcases h.cover u with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (h₁.preconnected c a).map h.homLeft
    · rw [← hb]
      exact (h₂.preconnected c b).map h.symm.homLeft
  have : Nonempty V := ⟨j₁ a⟩
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-- A union is not bipartite if one of the graphs is not. -/
theorem not_colorable_two (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₁ : ¬ G₁.Colorable 2) :
    ¬ G.Colorable 2 := fun hc => h₁ (hc.of_hom h.homLeft)

/-! ### Triangles -/

/-- Every triangle of `G` is a triangle of `G₁` if `G₂` has no triangles. -/
theorem exists_factor_triangle (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₂ : G₂.CliqueFree 3)
    (φ : (⊤ : SimpleGraph (Fin 3)).Adj →r G.Adj) :
    ∃ ψ : (⊤ : SimpleGraph (Fin 3)).Adj →r G₁.Adj, ∀ v, h.homLeft (ψ v) = φ v := by
  -- two edges with a common vertex belong to the same graph if they lie in a triangle
  have key {x y z : V} (hxy : (G₂.map j₂).Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
      (G₂.map j₂).Adj x z := by
    refine (h.adj_iff.mp hxz).resolve_left fun h₁ => ?_
    have hx : x ∈ Set.range j₁ ∩ Set.range j₂ := ⟨(mem_range_of_adj h₁).1, (mem_range_of_adj hxy).1⟩
    rcases h.adj_iff.mp hyz with h₃ | h₃
    · exact h.not_adj hx ⟨(mem_range_of_adj h₃).1, (mem_range_of_adj hxy).2⟩
        (h.adj_iff.mpr (Or.inr hxy))
    · exact h.not_adj hx ⟨(mem_range_of_adj h₁).2, (mem_range_of_adj h₃).2⟩ hxz
  have hφ {i k : Fin 3} (hik : i ≠ k) : G.Adj (φ i) (φ k) := φ.map_rel hik
  -- no edge of the triangle belongs to `G₂`
  have hno {i k l : Fin 3} (hik : i ≠ k) (hkl : k ≠ l) (hil : i ≠ l) :
      ¬ (G₂.map j₂).Adj (φ i) (φ k) := fun h' => by
    have h₃ := key h' (hφ hkl) (hφ hil)
    have h₄ := key h'.symm (hφ hil) (hφ hkl)
    obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp h'
    obtain ⟨a', c, hac, ha', hc⟩ := (SimpleGraph.map_adj _ _ _ _).mp h₃
    obtain ⟨b', c', hbc, hb', hc'⟩ := (SimpleGraph.map_adj _ _ _ _).mp h₄
    obtain rfl := j₂.injective (ha.trans ha'.symm)
    obtain rfl := j₂.injective (hb.trans hb'.symm)
    obtain rfl := j₂.injective (hc.trans hc'.symm)
    classical
    exact h₂ {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  have h3 : ∀ i k : Fin 3, i ≠ k → ∃ l, k ≠ l ∧ i ≠ l := by decide
  have hG₁ {i k : Fin 3} (hik : i ≠ k) : (G₁.map j₁).Adj (φ i) (φ k) :=
    let ⟨_, hkl, hil⟩ := h3 i k hik
    (h.adj_iff.mp (hφ hik)).resolve_right (hno hik hkl hil)
  have hr (i : Fin 3) : ∃ a, j₁ a = φ i :=
    let ⟨k, hk⟩ := exists_ne i
    (mem_range_of_adj (hG₁ hk.symm)).1
  choose ψ hψ using hr
  refine ⟨⟨ψ, fun {i k} hik => ?_⟩, hψ⟩
  obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp (hG₁ hik)
  rwa [j₁.injective (ha.trans (hψ i).symm), j₁.injective (hb.trans (hψ k).symm)] at hab

variable [Fintype V] [Fintype V₁]

/-- **`Hom(K₃, G) ≅ Hom(K₃, G₁)`** if `G₂` has no triangles. -/
def homeomorphTriangle (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₂ : G₂.CliqueFree 3) :
    HomSp (⊤ : SimpleGraph (Fin 3)).Adj G₁.Adj ≃ₜ HomSp (⊤ : SimpleGraph (Fin 3)).Adj G.Adj := by
  classical
  exact HomSp.mapHomeomorph h.homLeft j₁.injective (h.exists_factor_triangle h₂)

/-- **The homology test with `K₃`** gives the same bound for `G` and for `G₁` if `G₂` has no
triangles. -/
theorem homologyTestBound_triangle (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₂ : G₂.CliqueFree 3) :
    homologyTestBound (⊤ : SimpleGraph (Fin 3)) G =
      homologyTestBound (⊤ : SimpleGraph (Fin 3)) G₁ :=
  (homologyTestBound_congr (h.homeomorphTriangle h₂).toHomotopyEquiv).symm

/-! ### Edges -/

/-- The points of `Hom(K₂, G)` with an edge of the graph `H` in the product of their supports. -/
def edgeRegion (G H : SimpleGraph V) : Set (HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj) :=
  {x | ∃ u v, H.Adj u v ∧ x.pt 0 u ≠ 0 ∧ x.pt 1 v ≠ 0}

omit [Fintype V₁] in
theorem isOpen_edgeRegion (G H : SimpleGraph V) : IsOpen (edgeRegion G H) := by
  have hc (i : Fin 2) (u : V) :
      Continuous fun x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj => x.pt i u :=
    (continuous_apply u).comp (HomSp.continuous_pt_apply i)
  have : edgeRegion G H = ⋃ (u : V) (v : V) (_ : H.Adj u v),
      {x | x.pt 0 u ≠ 0} ∩ {x | x.pt 1 v ≠ 0} := by
    ext x
    simp only [edgeRegion, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  rw [this]
  exact isOpen_iUnion fun u => isOpen_iUnion fun v => isOpen_iUnion fun _ =>
    (isOpen_ne_fun (hc 0 u) continuous_const).inter (isOpen_ne_fun (hc 1 v) continuous_const)

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- The points with an edge of `G₁` in the product of their supports form a path-connected set, for
a connected graph `G₁` that is not bipartite. -/
theorem isPathConnected_edgeRegion (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₁ : G₁.Connected)
    (h₁' : ¬ G₁.Colorable 2) : IsPathConnected (edgeRegion G (G₁.map j₁)) := by
  classical
  have := HomSp.pathConnectedSpace_edge h₁ h₁'
  let F := HomSp.map (r := (⊤ : SimpleGraph (Fin 2)).Adj) h.homLeft
  have hF : IsPathConnected (Set.range F) := isPathConnected_range F.continuous
  have hsub : Set.range F ⊆ edgeRegion G (G₁.map j₁) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := x.exists_pt_ne_zero 0
    obtain ⟨v, hv⟩ := x.exists_pt_ne_zero 1
    refine ⟨j₁ u, j₁ v, (SimpleGraph.map_adj _ _ _ _).mpr ⟨u, v, x.rel (by simp) hu hv, rfl, rfl⟩,
      ?_, ?_⟩
    · exact (HomSp.pt_map_apply (f := h.homLeft) j₁.injective x 0 u).trans_ne hu
    · exact (HomSp.pt_map_apply (f := h.homLeft) j₁.injective x 1 v).trans_ne hv
  obtain ⟨x₀, hx₀, hj⟩ := hF
  refine ⟨x₀, hsub hx₀, fun {y} hy => ?_⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
  -- the vertex given by the edge
  let z := HomSp.ofAdj hab
  have hz (i : Fin 2) (w : V) (hw : (F z).pt i w ≠ 0) : y.pt i w ≠ 0 := by
    by_cases hr : w ∈ Set.range j₁
    · obtain ⟨c, rfl⟩ := hr
      have hc : z.pt i c ≠ 0 :=
        fun hc => hw ((HomSp.pt_map_apply (f := h.homLeft) j₁.injective z i c).trans hc)
      obtain rfl := HomSp.pt_ofRelHom_ne_zero.mp hc
      rcases fin_two i with rfl | rfl
      exacts [hu, hv]
    · refine (hw ?_).elim
      exact (sum_congr (filter_false_of_mem fun c _ hc => hr ⟨c, hc⟩) fun _ _ => rfl).trans
        sum_empty
  have hz' (i : Fin 2) : (F z).pt i (j₁ (edgeHom hab i)) ≠ 0 :=
    (HomSp.pt_map_apply (f := h.homLeft) j₁.injective z i _).trans_ne
      (HomSp.pt_ofRelHom_ne_zero.mpr rfl)
  obtain ⟨γ, hγ⟩ := HomSp.exists_path_of_rel (x := F z) (y := y) fun i k hik c d hc hd =>
    y.rel hik (hc.elim (hz i c) id) (hd.elim (hz k d) id)
  refine ((hj ⟨z, rfl⟩).mono hsub).trans ⟨γ, fun t => ⟨j₁ a, j₁ b, huv, ?_, ?_⟩⟩
  · exact hγ t 0 _ (hz' 0) hu
  · exact hγ t 1 _ (hz' 1) hv

omit [Fintype V₁] in
/-- In a point with edges of both graphs in the product of the supports one of the two vectors is
concentrated in a common vertex. -/
theorem exists_concentrated (h : IsFarUnion G₁ G₂ G j₁ j₂)
    {x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj} (h₁ : x ∈ edgeRegion G (G₁.map j₁))
    (h₂ : x ∈ edgeRegion G (G₂.map j₂)) :
    ∃ v ∈ Set.range j₁ ∩ Set.range j₂,
      (∀ w, x.pt 0 w ≠ 0 → w = v) ∨ (∀ w, x.pt 1 w ≠ 0 → w = v) := by
  obtain ⟨u, v, huv, hu, hv⟩ := h₁
  obtain ⟨u', v', huv', hu', hv'⟩ := h₂
  have hadj {a b : V} (ha : x.pt 0 a ≠ 0) (hb : x.pt 1 b ≠ 0) : G.Adj a b := x.rel (by simp) ha hb
  rcases h.adj_iff.mp (hadj hu hv') with h₃ | h₃
  · -- the vertex `v'` has neighbours in both graphs
    exact ⟨v', ⟨(mem_range_of_adj h₃).2, (mem_range_of_adj huv').2⟩, Or.inr fun w hw =>
      h.eq_of_mixed h₃.symm huv'.symm (hadj hu hw).symm (hadj hu' hw).symm⟩
  · exact ⟨u, ⟨(mem_range_of_adj huv).1, (mem_range_of_adj h₃).1⟩, Or.inl fun w hw =>
      h.eq_of_mixed huv h₃ (hadj hw hv) (hadj hw hv')⟩

/-- **The first homology of `Hom(K₂, G)`**: if `G₁` and `G₂` are connected, not bipartite and have a
common vertex, then `H̃₁(Hom(K₂, G); K) ≠ 0`. -/
theorem not_isZero_reducedHomology_one [Fintype V₂] (h : IsFarUnion G₁ G₂ G j₁ j₂)
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (h₁' : ¬ G₁.Colorable 2) (h₂' : ¬ G₂.Colorable 2)
    (hne : (Set.range j₁ ∩ Set.range j₂).Nonempty) (K : Type) [Ring K] [Nontrivial K] :
    ¬ IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) 1).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj))) := by
  classical
  obtain ⟨v, hv⟩ := hne
  -- neighbours of the common vertex in the two graphs
  have hnb {W : Type} {H : SimpleGraph W} (hc : H.Connected) (h2 : ¬ H.Colorable 2) (j : W ↪ V)
      (hv : v ∈ Set.range j) : ∃ b, (H.map j).Adj v b := by
    obtain ⟨a, rfl⟩ := hv
    have : Nontrivial W := by
      by_contra hs
      rw [not_nontrivial_iff_subsingleton] at hs
      exact h2 ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} hab =>
        (hab.ne (Subsingleton.elim a b)).elim⟩
    obtain ⟨b, hb⟩ := hc.preconnected.exists_adj_of_nontrivial a
    exact ⟨j b, (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, hb, rfl, rfl⟩⟩
  obtain ⟨b₁, hb₁⟩ := hnb h₁ h₁' j₁ hv.1
  obtain ⟨b₂, hb₂⟩ := hnb h₂ h₂' j₂ hv.2
  have ha₁ : G.Adj v b₁ := h.adj_iff.mpr (Or.inl hb₁)
  have ha₂ : G.Adj v b₂ := h.adj_iff.mpr (Or.inr hb₂)
  -- the two points in the intersection
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  obtain ⟨p, hp₀, hp₁⟩ : ∃ p : HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj,
      (∀ w, p.pt 0 w ≠ 0 ↔ w = v) ∧ ∀ w, p.pt 1 w ≠ 0 ↔ w = b₁ ∨ w = b₂ := by
    let η : HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj :=
      ⟨fun i => if i = 0 then ⟨{v}, singleton_nonempty v⟩ else ⟨{b₁, b₂}, insert_nonempty _ _⟩, by
        intro i k hik a ha b hb
        have h2 : ∀ i k : Fin 2, i ≠ k → i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by decide
        rcases h2 i k hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha hb
        · rcases hb with rfl | rfl <;> subst ha <;> assumption
        · rcases ha with rfl | rfl <;> subst hb <;> exact G.adj_symm ‹_›⟩
    obtain ⟨p, hp⟩ := HomSp.cell_surjective η
    refine ⟨p, fun w => ?_, fun w => ?_⟩ <;> rw [← HomSp.mem_cell, hp] <;> simp [η]
  let q := HomSp.comap (swapInvolution 0).toRelHom p
  have hq₀ (w : V) : q.pt 0 w = p.pt 1 w := rfl
  have hq₁ (w : V) : q.pt 1 w = p.pt 0 w := rfl
  have hA := isOpen_edgeRegion G (G₁.map j₁)
  have hB := isOpen_edgeRegion G (G₂.map j₂)
  have hp : p ∈ edgeRegion G (G₁.map j₁) ∩ edgeRegion G (G₂.map j₂) :=
    ⟨⟨v, b₁, hb₁, (hp₀ v).mpr rfl, (hp₁ b₁).mpr (Or.inl rfl)⟩,
      ⟨v, b₂, hb₂, (hp₀ v).mpr rfl, (hp₁ b₂).mpr (Or.inr rfl)⟩⟩
  have hq : q ∈ edgeRegion G (G₁.map j₁) ∩ edgeRegion G (G₂.map j₂) :=
    ⟨⟨b₁, v, hb₁.symm, (hp₁ b₁).mpr (Or.inl rfl), (hp₀ v).mpr rfl⟩,
      ⟨b₂, v, hb₂.symm, (hp₁ b₂).mpr (Or.inr rfl), (hp₀ v).mpr rfl⟩⟩
  refine not_isZero_reducedHomology_one_of_isOpen_cover K hA hB ?_
    (h.isPathConnected_edgeRegion h₁ h₁') (h.symm.isPathConnected_edgeRegion h₂ h₂') ⟨p, hp⟩ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨u, hu⟩ := x.exists_pt_ne_zero 0
    obtain ⟨w, hw⟩ := x.exists_pt_ne_zero 1
    exact (h.adj_iff.mp (x.rel h01 hu hw)).imp (fun h' => ⟨u, w, h', hu, hw⟩)
      fun h' => ⟨u, w, h', hu, hw⟩
  · intro hc
    -- on the intersection the weight of `v` in the first vector is `0` or `1`
    have hval : ∀ x ∈ edgeRegion G (G₁.map j₁) ∩ edgeRegion G (G₂.map j₂),
        x.pt 0 v = 0 ∨ x.pt 0 v = 1 := by
      intro x hx
      obtain ⟨v', hv', h' | h'⟩ := h.exists_concentrated hx.1 hx.2
      · by_cases hvv : v = v'
        · refine Or.inr ?_
          rw [← x.sum_pt 0]
          exact (sum_eq_single_of_mem v (mem_univ v) fun w _ hw =>
            by_contra fun hne => hw ((h' w hne).trans hvv.symm)).symm
        · exact Or.inl (by_contra fun hne => hvv (h' v hne))
      · refine Or.inl (by_contra fun hne => ?_)
        obtain ⟨w, hw⟩ := x.exists_pt_ne_zero 1
        obtain rfl := h' w hw
        exact h.not_adj hv hv' (x.rel h01 hne hw)
    have hcont : Continuous fun x : HomSp (⊤ : SimpleGraph (Fin 2)).Adj G.Adj => x.pt 0 v :=
      (continuous_apply v).comp (HomSp.continuous_pt_apply 0)
    have himg := (hc.isConnected.isPreconnected.image _ hcont.continuousOn).ordConnected
    have h0 : q.pt 0 v = 0 := by
      by_contra hne
      exact (hp₁ v).mp hne |>.elim (fun e => ha₁.ne e) fun e => ha₂.ne e
    have h1 : p.pt 0 v = 1 := (hval p hp).resolve_left ((hp₀ v).mpr rfl)
    obtain ⟨x, hx, hxv⟩ := himg.out ⟨q, hq, h0⟩ ⟨p, hp, h1⟩
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    rcases hval x hx with h' | h' <;> simp only [h'] at hxv <;> norm_num at hxv

/-- **The homology test with `K₂` gives the bound `3`** for the union `G` of two connected graphs
that are not bipartite and have at least one common vertex, any two of them with distance at least
`3`. -/
theorem homologyTestBound_edge [Fintype V₂] (h : IsFarUnion G₁ G₂ G j₁ j₂) (h₁ : G₁.Connected)
    (h₂ : G₂.Connected) (h₁' : ¬ G₁.Colorable 2) (h₂' : ¬ G₂.Colorable 2)
    (hne : (Set.range j₁ ∩ Set.range j₂).Nonempty) :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) G = 3 := by
  rw [homologyTestBound_of_pathConnectedSpace
    (HomSp.pathConnectedSpace_edge (h.connected h₁ h₂ hne) (h.not_colorable_two h₁'))
    (h.not_isZero_reducedHomology_one h₁ h₂ h₁' h₂' hne Height.F), SimpleGraph.chromaticNumber_top,
    Fintype.card_fin]
  rfl

end IsFarUnion

/-! ### Identification of vertices -/

section Glue

variable {ι : Type}

open Classical in
/-- The map from the vertices of the second graph to the vertices of the graph obtained by
identifying `f i` with `g i` for all `i`. -/
def glueInr (f : ι ↪ V₁) (g : ι ↪ V₂) : V₂ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range g} where
  toFun w := if h : w ∈ Set.range g then Sum.inl (f h.choose) else Sum.inr ⟨w, h⟩
  inj' w w' h := by
    by_cases hw : w ∈ Set.range g <;> by_cases hw' : w' ∈ Set.range g <;> simp only [hw, hw',
      dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Subtype.mk.injEq] at h
    · rw [← hw.choose_spec, ← hw'.choose_spec, f.injective h]
    · exact h

/-- **The graph obtained from `G₁` and `G₂` by identifying the vertex `f i` of `G₁` with the vertex
`g i` of `G₂`, for all `i`.** Its vertices are those of `G₁` and the vertices of `G₂` that are not
of the form `g i`. -/
def glueGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (f : ι ↪ V₁) (g : ι ↪ V₂) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ∉ Set.range g}) :=
  G₁.map Function.Embedding.inl ⊔ G₂.map (glueInr f g)

@[simp] theorem glueInr_apply (f : ι ↪ V₁) (g : ι ↪ V₂) (i : ι) :
    glueInr f g (g i) = Sum.inl (f i) := by
  have h : g i ∈ Set.range g := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg (fun k => Sum.inl (f k)) (g.injective h.choose_spec))

theorem glueInr_of_notMem {f : ι ↪ V₁} {g : ι ↪ V₂} {w : V₂} (h : w ∉ Set.range g) :
    glueInr f g w = Sum.inr ⟨w, h⟩ := dite_eq_right h

/-- The common vertices are the vertices `f i`. -/
theorem range_inl_inter_range_glueInr (f : ι ↪ V₁) (g : ι ↪ V₂) :
    Set.range (Function.Embedding.inl : V₁ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range g}) ∩
      Set.range (glueInr f g) = Set.range fun i => Sum.inl (f i) := by
  ext v
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨w, hw⟩⟩
    by_cases h : w ∈ Set.range g
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, (glueInr_apply f g i).symm.trans hw⟩
    · rw [glueInr_of_notMem h] at hw
      cases hw
  · rintro ⟨i, rfl⟩
    exact ⟨⟨f i, rfl⟩, ⟨g i, glueInr_apply f g i⟩⟩

/-- If the common vertices have pairwise distance at least `3` in the glued graph, the glued graph
is a union in the sense of `IsFarUnion`. -/
theorem isFarUnion_glueGraph {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {f : ι ↪ V₁} {g : ι ↪ V₂}
    (h : ∀ i k, i ≠ k → 3 ≤ (glueGraph G₁ G₂ f g).dist (Sum.inl (f i)) (Sum.inl (f k))) :
    IsFarUnion G₁ G₂ (glueGraph G₁ G₂ f g) Function.Embedding.inl (glueInr f g) where
  eq_sup := rfl
  cover v := by
    cases v with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr w => exact Or.inr ⟨w.1, glueInr_of_notMem w.2⟩
  far := by
    rw [range_inl_inter_range_glueInr]
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne
    exact h i k fun e => hne (e ▸ rfl)

end Glue

end TopComb.HomComplex
