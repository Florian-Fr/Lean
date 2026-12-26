module

public import TopComb.CubeComplexes.FinsetModel
public import TopComb.CubeComplexes.Quadrangle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Int.Interval

/-!
# Examples of median graphs

* `TopComb.CubeComplexes.IsMedianGraph.of_iso`: graphs isomorphic to median graphs.
* `TopComb.CubeComplexes.isMedianGraph_of_isTree`: **trees.**
* `TopComb.CubeComplexes.IsMedianGraph.boxProd`: **box products** of median graphs.
* `TopComb.CubeComplexes.isMedianGraph_hasse`: **the Hasse diagram of a distributive lattice** with
  finite intervals. In particular the grid `ℤ × ℤ`, see `isMedianGraph_grid`.

Cubes are median graphs by `isMedianGraph_hammingGraph_bool`, and graphs of consistent ideals by
`isMedianGraph_idealGraph`.
-/

@[expose] public section

open Set

namespace TopComb.CubeComplexes

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph that is isomorphic to a median graph is a median graph. -/
theorem IsMedianGraph.of_iso (h : IsMedianGraph G) (e : G ≃g H) : IsMedianGraph H := by
  refine ⟨e.connected_iff.1 h.connected, fun x y z => ?_⟩
  have key (a b c : V) : e c ∈ geodInterval H (e a) (e b) ↔ c ∈ geodInterval G a b := by
    rw [mem_geodInterval, mem_geodInterval, e.dist_eq, e.dist_eq, e.dist_eq]
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  obtain ⟨m, hm, hun⟩ := h.existsUnique_median x y z
  refine ⟨e m, by simpa only [key] using hm, fun m' hm' => ?_⟩
  obtain ⟨m', rfl⟩ := e.surjective m'
  rw [hun m' (by simpa only [key] using hm')]

/-- **Trees are median graphs.** -/
theorem isMedianGraph_of_isTree (hG : G.IsTree) : IsMedianGraph G := by
  have hc := hG.connected
  -- a vertex has only one neighbour that is closer to `x`
  have key (x z v w : V) (hv : G.Adj z v) (hw : G.Adj z w) (h₁ : G.dist x v + 1 = G.dist x z)
      (h₂ : G.dist x w + 1 = G.dist x z) : v = w := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x v
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x w
    have hp' : (p.concat hv.symm).IsPath := by
      refine SimpleGraph.Walk.isPath_of_length_eq_dist _ ?_
      rw [SimpleGraph.Walk.length_concat, hp, h₁]
    have hq' : (q.concat hw.symm).IsPath := by
      refine SimpleGraph.Walk.isPath_of_length_eq_dist _ ?_
      rw [SimpleGraph.Walk.length_concat, hq, h₂]
    have := congrArg Subtype.val ((hG.isAcyclic.subsingleton_path _ _).elim ⟨_, hp'⟩ ⟨_, hq'⟩)
    exact (SimpleGraph.Walk.concat_inj this).1
  refine isMedianGraph_of_quadrangle hc (fun x y z hyz => hG.dist_ne_of_adj x hyz) ?_ ?_
  · exact fun x z v w hv hw hvw h₁ h₂ => absurd (key x z v w hv hw h₁ h₂) hvw
  · intro x y z v w _ hvy _ hwy _ h₁ _ h₃
    exact key x y v w hvy.symm hwy.symm h₁ h₃

/-- The distance in a box product is the sum of the distances. -/
theorem dist_boxProd (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have h₁ := (hG.preconnected x.1 y.1).coe_dist_eq_edist
  have h₂ := (hH.preconnected x.2 y.2).coe_dist_eq_edist
  have h₃ := ((hG.boxProd hH).preconnected x y).coe_dist_eq_edist
  rw [SimpleGraph.edist_boxProd, ← h₁, ← h₂] at h₃
  exact_mod_cast h₃

/-- **Box products of median graphs are median graphs.** -/
theorem IsMedianGraph.boxProd (h : IsMedianGraph G) (h' : IsMedianGraph H) :
    IsMedianGraph (G □ H) := by
  have key (x y z : V × W) : z ∈ geodInterval (G □ H) x y ↔
      z.1 ∈ geodInterval G x.1 y.1 ∧ z.2 ∈ geodInterval H x.2 y.2 := by
    simp only [mem_geodInterval, dist_boxProd h.connected h'.connected]
    have h₁ := h.connected.dist_triangle (u := x.1) (v := z.1) (w := y.1)
    have h₂ := h'.connected.dist_triangle (u := x.2) (v := z.2) (w := y.2)
    omega
  refine ⟨h.connected.boxProd h'.connected, fun x y z => ?_⟩
  obtain ⟨m, ⟨h₁, h₂, h₃⟩, hun⟩ := h.existsUnique_median x.1 y.1 z.1
  obtain ⟨m', ⟨h₁', h₂', h₃'⟩, hun'⟩ := h'.existsUnique_median x.2 y.2 z.2
  simp only [key]
  refine ⟨(m, m'), ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, h₃, h₃'⟩, fun p hp => ?_⟩
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, a₃, b₃⟩ := hp
  exact Prod.ext (hun _ ⟨a₁, a₂, a₃⟩) (hun' _ ⟨b₁, b₂, b₃⟩)

/-- **The Hasse diagram of a distributive lattice with finite intervals is a median graph.** The
median of `x, y, z` is `(x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z)`. -/
theorem isMedianGraph_hasse (L : Type*) [DistribLattice L] [Nonempty L] [LocallyFiniteOrder L] :
    IsMedianGraph (SimpleGraph.hasse L) := by
  let := medianAlgebraOfDistribLattice L
  have hI (x y : L) : medInterval x y = Icc (x ⊓ y) (x ⊔ y) := by
    ext z
    rw [mem_medInterval]
    change (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z) = z ↔ _
    constructor
    · intro h
      refine ⟨h ▸ le_sup_left.trans le_sup_left, h ▸ sup_le (sup_le ?_ ?_) ?_⟩
      exacts [inf_le_left.trans le_sup_left, inf_le_left.trans le_sup_right,
        inf_le_left.trans le_sup_left]
    · rintro ⟨h₁, h₂⟩
      rw [sup_assoc, ← inf_sup_right, sup_comm y x, inf_eq_right.2 h₂, sup_eq_right.2 h₁]
  have hG := isMedianGraph_medGraph (M := L) fun x y => by rw [hI]; exact finite_Icc _ _
  convert hG using 1
  ext x y
  rw [SimpleGraph.hasse_adj, medGraph_adj, hI]
  constructor
  · intro h
    have key {x y : L} (h : x ⋖ y) : x ≠ y ∧ Icc (x ⊓ y) (x ⊔ y) ⊆ {x, y} := by
      refine ⟨h.ne, ?_⟩
      rw [inf_eq_left.2 h.le, sup_eq_right.2 h.le]
      exact fun z hz => h.eq_or_eq hz.1 hz.2
    rcases h with h | h
    · exact key h
    · obtain ⟨h₁, h₂⟩ := key h
      exact ⟨h₁.symm, by rwa [pair_comm, inf_comm, sup_comm]⟩
  · rintro ⟨hne, h⟩
    have key {x y : L} (hne : x ≠ y) (h : Icc (x ⊓ y) (x ⊔ y) ⊆ {x, y}) (hxy : x ≤ y) : x ⋖ y := by
      rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy] at h
      refine ⟨lt_of_le_of_ne hxy hne, fun z h₁ h₂ => ?_⟩
      rcases h ⟨h₁.le, h₂.le⟩ with rfl | rfl
      exacts [lt_irrefl _ h₁, lt_irrefl _ h₂]
    rcases h ⟨le_rfl, inf_le_left.trans le_sup_left⟩ with h₁ | h₁
    · exact Or.inl (key hne h (inf_eq_left.1 h₁))
    · exact Or.inr (key hne.symm (by rwa [pair_comm, inf_comm, sup_comm])
        (inf_eq_right.1 (show x ⊓ y = y from h₁)))

/-- The grid `ℤ × ℤ` is a median graph. -/
theorem isMedianGraph_grid : IsMedianGraph (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ) :=
  (isMedianGraph_hasse ℤ).boxProd (isMedianGraph_hasse ℤ)

end TopComb.CubeComplexes
