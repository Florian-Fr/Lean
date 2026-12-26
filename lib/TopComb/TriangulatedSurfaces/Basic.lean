module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TopComb.Combinatorics.Pseudomanifold.Normal

/-!
# Triangulated closed surfaces

A triangulated closed surface is a finite simplicial complex in which the link of every vertex is a
cycle with at least three vertices.

* `TopComb.TriangulatedSurfaces.IsCycleComplex`: the complex of the vertices and edges of a cycle.
* `TopComb.TriangulatedSurfaces.isCycleComplex_iff`: **cycles are the finite connected complexes of
  pure dimension one in which every vertex lies in exactly two edges.**
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface`: triangulated closed surfaces. They need not
  be connected.
* `TopComb.TriangulatedSurfaces.isTriangulatedSurface_iff`: **a finite complex is a triangulated
  surface if and only if it has pure dimension two, every edge lies in exactly two triangles, and
  the links of the vertices are connected.**
* `TopComb.TriangulatedSurfaces.isTriangulatedSurface_and_isConnectedComplex_iff`: the connected
  triangulated surfaces are the finite normal pseudomanifolds of dimension two.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}

/-- The complex `L` is a **cycle**: there are different points `c 0, …, c (m + 2)` such that the
faces of `L` are the nonempty subsets of the edges `{c j, c (j + 1)}`, with indices modulo
`m + 3`. -/
def IsCycleComplex (L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ (m : ℕ) (c : Fin (m + 3) → ι), Function.Injective c ∧
    ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ {c j, c (j + 1)}

/-- A **triangulated closed surface** is a finite simplicial complex in which the link of every
vertex is a cycle. The surface need not be connected, and the complex without faces is allowed. -/
def IsTriangulatedSurface (K : PreAbstractSimplicialComplex ι) : Prop :=
  K.faces.Finite ∧ ∀ v, ({v} : Finset ι) ∈ K → IsCycleComplex (link K {v})

/-! ### Cycles -/

theorem fin_ne_add_one {m : ℕ} (j : Fin (m + 3)) : j ≠ j + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with h'
  · rw [h', Fin.val_last] at this
    omega
  · omega

theorem fin_sub_one_ne_add_one {m : ℕ} (j : Fin (m + 3)) : j - 1 ≠ j + 1 := by
  intro h
  have h1 : j - 1 + 1 + 1 = j - 1 := by rw [sub_add_cancel, h]
  generalize j - 1 = i at h1
  have := congrArg Fin.val h1
  rw [Fin.val_add_one, Fin.val_add_one] at this
  simp only [Fin.ext_iff, Fin.val_add_one, Fin.val_last] at this
  have := i.2
  split_ifs at * <;> omega

theorem finite_faces_of_isCycleComplex (h : IsCycleComplex L) : L.faces.Finite := by
  obtain ⟨m, c, -, hL⟩ := h
  refine (Finset.finite_toSet (Finset.univ.image c).powerset).subset fun σ hσ => ?_
  obtain ⟨-, j, hj⟩ := (hL σ).1 hσ
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  intro x hx
  have := hj hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> simp

section Cycle

variable {m : ℕ} {c : Fin (m + 3) → ι}

theorem mem_of_cycle (hL : ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ {c j, c (j + 1)})
    (j : Fin (m + 3)) : {c j, c (j + 1)} ∈ L :=
  (hL _).2 ⟨by simp, j, subset_rfl⟩

theorem singleton_mem_of_cycle (hL : ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ {c j, c (j + 1)})
    {x : ι} : {x} ∈ L ↔ ∃ j, x = c j := by
  rw [hL]
  constructor
  · rintro ⟨-, j, hj⟩
    have := hj (Finset.mem_singleton_self x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h <;> exact ⟨_, h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨by simp, j, by simp⟩

/-- The edges of a cycle that contain a given vertex. -/
theorem incidentFacets_of_cycle (hc : Function.Injective c)
    (hL : ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ {c j, c (j + 1)}) (j : Fin (m + 3)) :
    L.incidentFacets 1 {c j} = {{c j, c (j + 1)}, {c (j - 1), c j}} := by
  have hcard : ∀ i, ({c i, c (i + 1)} : Finset ι).card = 2 := fun i =>
    Finset.card_pair fun h => fin_ne_add_one i (hc h)
  ext σ
  rw [mem_incidentFacets_iff, Finset.singleton_subset_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨-, i, hi⟩ := (hL σ).1 h1
    obtain rfl := Finset.eq_of_subset_of_card_le hi (by rw [hcard, h3])
    simp only [Finset.mem_insert, Finset.mem_singleton, hc.eq_iff] at h2
    rcases h2 with rfl | rfl
    · exact .inl rfl
    · exact .inr (by rw [add_sub_cancel_right])
  · rintro (rfl | rfl)
    · exact ⟨mem_of_cycle hL j, by simp, hcard j⟩
    · have := mem_of_cycle hL (j - 1)
      have h2 := hcard (j - 1)
      rw [sub_add_cancel] at this h2
      exact ⟨this, by simp, h2⟩

theorem encard_incidentFacets_of_cycle (hc : Function.Injective c)
    (hL : ∀ σ, σ ∈ L ↔ σ.Nonempty ∧ ∃ j, σ ⊆ {c j, c (j + 1)}) (j : Fin (m + 3)) :
    (L.incidentFacets 1 {c j}).encard = 2 := by
  rw [incidentFacets_of_cycle hc hL, Set.encard_pair]
  intro h
  have h1 : c (j + 1) ∈ ({c (j - 1), c j} : Finset ι) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, hc.eq_iff] at h1
  rcases h1 with h1 | h1
  · exact fin_sub_one_ne_add_one j h1.symm
  · exact fin_ne_add_one j h1.symm

end Cycle

omit [DecidableEq ι] in
theorem isRidge_one_iff {ρ : Finset ι} : L.IsRidge 1 ρ ↔ ∃ x, ρ = {x} ∧ {x} ∈ L := by
  rw [isRidge_iff, Finset.card_eq_one]
  constructor
  · rintro ⟨h, x, rfl⟩
    exact ⟨x, rfl, h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨h, x, rfl⟩

omit [DecidableEq ι] in
/-- A closed weak pseudomanifold of dimension `d` is a pure complex in which every face with `d`
vertices lies in exactly two faces with `d + 1` vertices. -/
theorem isClosedWeakPseudomanifold_iff_encard {d : ℕ} : K.IsClosedWeakPseudomanifold d ↔
    K.IsPure d ∧ ∀ ρ, K.IsRidge d ρ → (K.incidentFacets d ρ).encard = 2 := by
  rw [isClosedWeakPseudomanifold_iff, isWeakPseudomanifold_iff, pseudomanifoldBoundary_eq_bot_iff]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨h.1, fun ρ hρ => ?_⟩
    rcases (isWeakPseudomanifold_iff.2 h).isBoundaryRidge_or_isInteriorRidge hρ with h3 | h3
    · exact absurd h3 (h2 ρ)
    · exact (isInteriorRidge_iff.1 h3).2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun ρ hρ => (h2 ρ hρ).le⟩, fun ρ hρ => ?_⟩
    have hρ' := isBoundaryRidge_iff.1 hρ
    have h3 := h2 ρ hρ'.1
    rw [hρ'.2] at h3
    exact absurd h3 (by decide)

theorem isClosedWeakPseudomanifold_of_isCycleComplex (h : IsCycleComplex L) :
    L.IsClosedWeakPseudomanifold 1 := by
  obtain ⟨m, c, hc, hL⟩ := h
  refine isClosedWeakPseudomanifold_iff_encard.2 ⟨isPure_iff.2 fun σ hσ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨-, j, hj⟩ := (hL σ).1 hσ
    exact ⟨_, mem_of_cycle hL j, hj, Finset.card_pair fun h => fin_ne_add_one j (hc h)⟩
  · obtain ⟨x, rfl, hx⟩ := isRidge_one_iff.1 hρ
    obtain ⟨j, rfl⟩ := (singleton_mem_of_cycle hL).1 hx
    exact encard_incidentFacets_of_cycle hc hL j

theorem isConnectedComplex_of_isCycleComplex (h : IsCycleComplex L) : IsConnectedComplex L := by
  obtain ⟨m, c, hc, hL⟩ := h
  have h0 : ∀ n (hn : n < m + 3),
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ L) (c 0) (c ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail ?_
      have h1 : (⟨n + 1, hn⟩ : Fin (m + 3)) = ⟨n, by omega⟩ + 1 := by
        refine Fin.ext ?_
        rw [Fin.val_add_one, ite_eq_right]
        simp only [Fin.ext_iff, Fin.val_last]
        omega
      rw [h1]
      exact mem_of_cycle hL _
  have hsymm : Std.Symm (fun a b => ({a, b} : Finset ι) ∈ L) :=
    ⟨fun a b h => by rwa [Finset.pair_comm]⟩
  refine ⟨⟨c 0, (singleton_mem_of_cycle hL).2 ⟨0, rfl⟩⟩, fun x y hx hy => ?_⟩
  obtain ⟨i, rfl⟩ := (singleton_mem_of_cycle hL).1 hx
  obtain ⟨j, rfl⟩ := (singleton_mem_of_cycle hL).1 hy
  exact (Std.Symm.symm _ _ (h0 i i.2)).trans (h0 j j.2)

/-- The graph of the edges of a complex, on the set of its vertices. -/
def edgeGraph (L : PreAbstractSimplicialComplex ι) :
    SimpleGraph {x : ι // ({x} : Finset ι) ∈ L} where
  Adj x y := x ≠ y ∧ {x.1, y.1} ∈ L
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ncard_neighborSet_edgeGraph (x : {x : ι // ({x} : Finset ι) ∈ L}) :
    (((edgeGraph L).neighborSet x).ncard : ℕ∞) = (L.incidentFacets 1 {x.1}).encard ∨
      ¬ (L.incidentFacets 1 {x.1}).Finite := by
  by_cases hfin : (L.incidentFacets 1 {x.1}).Finite
  swap
  · exact .inr hfin
  left
  have h1 : L.incidentFacets 1 {x.1} = (fun y : {x : ι // ({x} : Finset ι) ∈ L} => {x.1, y.1}) ''
      (edgeGraph L).neighborSet x := by
    ext σ
    rw [mem_incidentFacets_iff, Finset.singleton_subset_iff, Set.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h3
      have ha : ({a} : Finset ι) ∈ L := (L.isRelLowerSet_faces h1).2 (by simp) (by simp)
      have hb : ({b} : Finset ι) ∈ L := (L.isRelLowerSet_faces h1).2 (by simp) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact ⟨⟨b, hb⟩, ⟨fun h => hab (h2.symm.trans (congrArg Subtype.val h)), h2 ▸ h1⟩,
          by rw [h2]⟩
      · exact ⟨⟨a, ha⟩, ⟨fun h => hab ((congrArg Subtype.val h).symm.trans h2),
          by rw [h2, Finset.pair_comm]; exact h1⟩, by rw [h2, Finset.pair_comm]⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, by simp, Finset.card_pair fun h => h1 (Subtype.ext h)⟩
  have hinj : Set.InjOn (fun y : {x : ι // ({x} : Finset ι) ∈ L} => ({x.1, y.1} : Finset ι))
      ((edgeGraph L).neighborSet x) := by
    intro y hy z hz h
    have h2 : y.1 ∈ ({x.1, y.1} : Finset ι) := by simp
    rw [show ({x.1, y.1} : Finset ι) = {x.1, z.1} from h] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | h2
    · exact absurd (Subtype.ext h2.symm) hy.1
    · exact Subtype.ext h2
  rw [h1] at hfin ⊢
  rw [hinj.encard_image, Set.Finite.cast_ncard_eq (Set.Finite.of_finite_image hfin hinj)]

/-- **Cycles.** A complex is a cycle if and only if it is finite and connected, all its maximal
faces are edges, and every vertex lies in exactly two edges. -/
theorem isCycleComplex_iff : IsCycleComplex L ↔
    L.faces.Finite ∧ L.IsClosedWeakPseudomanifold 1 ∧ IsConnectedComplex L := by
  refine ⟨fun h => ⟨finite_faces_of_isCycleComplex h,
    isClosedWeakPseudomanifold_of_isCycleComplex h, isConnectedComplex_of_isCycleComplex h⟩, ?_⟩
  rintro ⟨hfin, hL, ⟨x₀, hx₀⟩, hconn⟩
  rw [isClosedWeakPseudomanifold_iff_encard] at hL
  obtain ⟨hpure, hdeg⟩ := hL
  have : Finite {x : ι // ({x} : Finset ι) ∈ L} :=
    (hfin.preimage Finset.singleton_injective.injOn).to_subtype
  let G := edgeGraph L
  have hG : ∀ x, (G.neighborSet x).ncard = 2 := fun x => by
    have h1 := hdeg {x.1} (isRidge_one_iff.2 ⟨x.1, rfl, x.2⟩)
    rcases ncard_neighborSet_edgeGraph x with h2 | h2
    · rw [h1] at h2
      exact_mod_cast h2
    · exact absurd (finite_incidentFacets_of_finite_faces hfin 1 _) h2
  have hcyc : G.IsCycles := fun x _ => hG x
  have hreach : ∀ x y, G.Reachable x y := by
    have key : ∀ x (hx : ({x} : Finset ι) ∈ L) y, Relation.ReflTransGen
        (fun a b => ({a, b} : Finset ι) ∈ L) x y → ∀ hy, G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x hx y h
      induction h with
      | refl => exact fun _ => .refl _
      | @tail b z _ hbz ih =>
        intro hz
        have hb : ({b} : Finset ι) ∈ L := (L.isRelLowerSet_faces hbz).2 (by simp) (by simp)
        refine (ih hb).trans ?_
        by_cases hbz' : b = z
        · subst hbz'; exact .refl _
        · exact SimpleGraph.Adj.reachable ⟨fun h => hbz' (congrArg Subtype.val h), hbz⟩
    exact fun x y => key x.1 x.2 y.1 (hconn _ _ x.2 y.2) y.2
  obtain ⟨p, hp, hsupp⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk ⟨x₀, hx₀⟩) (v := ⟨x₀, hx₀⟩) rfl
    (Set.nonempty_of_ncard_ne_zero (by rw [hG]; decide))
  have hlen := hp.three_le_length
  obtain ⟨m, hm⟩ : ∃ m, p.length = m + 3 := ⟨p.length - 3, by omega⟩
  let c : Fin (m + 3) → {x : ι // ({x} : Finset ι) ∈ L} := fun j => p.getVert j
  have hc : Function.Injective c := fun i j h => Fin.ext
    (hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h)
  have hadj : ∀ j, G.Adj (c j) (c (j + 1)) := fun j => by
    have h1 := p.adj_getVert_succ (i := j) (by omega)
    have h2 : c (j + 1) = p.getVert (j + 1) := by
      change p.getVert ((j + 1 : Fin (m + 3)) : ℕ) = _
      rw [Fin.val_add_one]
      split_ifs with h
      · rw [h, Fin.val_last, ← hm, p.getVert_length, p.getVert_zero]
      · rfl
    rw [h2]
    exact h1
  have hsurj : ∀ x, ∃ j, c j = x := fun x => by
    have h1 : x ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hsupp,
        SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hreach _ _
    obtain ⟨n, h2, h3⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 h1
    by_cases h4 : n = m + 3
    · refine ⟨0, ?_⟩
      have h5 : p.getVert n = ⟨x₀, hx₀⟩ := by rw [h4, ← hm]; exact p.getVert_length
      rw [← h2, h5]
      exact p.getVert_zero
    · exact ⟨⟨n, by omega⟩, h2⟩
  have hedge : ∀ i y, G.Adj (c i) y → y = c (i + 1) ∨ y = c (i - 1) := fun i y h => by
    have h1 : ({c (i + 1), c (i - 1)} : Set _) ⊆ G.neighborSet (c i) := by
      rintro z (rfl | rfl)
      · exact hadj i
      · have := (hadj (i - 1)).symm
        rwa [sub_add_cancel] at this
    have h2 := Set.eq_of_subset_of_ncard_le h1 (by
      rw [hG, Set.ncard_pair fun h => fin_sub_one_ne_add_one i (hc h).symm])
    have h3 : y ∈ G.neighborSet (c i) := h
    rwa [← h2] at h3
  refine ⟨m, fun j => (c j).1, fun i j h => hc (Subtype.ext h), fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · refine ⟨(L.isRelLowerSet_faces hσ).1, ?_⟩
    obtain ⟨τ, hτ, hστ, hcard⟩ := hpure.exists_coface hσ
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    have ha : ({a} : Finset ι) ∈ L := (L.isRelLowerSet_faces hτ).2 (by simp) (by simp)
    have hb : ({b} : Finset ι) ∈ L := (L.isRelLowerSet_faces hτ).2 (by simp) (by simp)
    obtain ⟨i, hi⟩ := hsurj ⟨a, ha⟩
    have h1 : G.Adj (c i) ⟨b, hb⟩ := by
      rw [hi]
      exact ⟨fun h => hab (congrArg Subtype.val h), hτ⟩
    have hi' : a = (c i).1 := by rw [hi]
    rcases hedge i _ h1 with h2 | h2
    · refine ⟨i, hστ.trans ?_⟩
      change ({a, b} : Finset ι) ⊆ {(c i).1, (c (i + 1)).1}
      rw [← hi', ← h2]
    · refine ⟨i - 1, hστ.trans ?_⟩
      change ({a, b} : Finset ι) ⊆ {(c (i - 1)).1, (c (i - 1 + 1)).1}
      rw [← h2, sub_add_cancel, ← hi', Finset.pair_comm]
  · rintro ⟨hne, j, hj⟩
    exact (L.isRelLowerSet_faces (hadj j).2).2 hj hne

/-! ### Surfaces -/

theorem mem_link_singleton {v : ι} {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ link K {v} ↔ v ∉ σ ∧ insert v σ ∈ K := by
  rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_comm, Finset.singleton_union]
  exact and_iff_right hσ

theorem encard_incidentFacets_link {v : ι} {ρ : Finset ι} (hρ : v ∉ ρ) :
    ((link K {v}).incidentFacets 1 ρ).encard = (K.incidentFacets 2 (insert v ρ)).encard := by
  rw [incidentFacets_link_singleton (d := 2) (by omega) hρ, Set.InjOn.encard_image]
  intro σ hσ τ hτ h
  have h1 : ∀ σ ∈ (link K {v}).incidentFacets 1 ρ, v ∉ σ := fun σ hσ =>
    Finset.disjoint_singleton_right.1 (mem_link.1 (mem_incidentFacets_iff.1 hσ).1).2.1
  rw [← Finset.erase_insert (h1 σ hσ), h, Finset.erase_insert (h1 τ hτ)]

/-- **Triangulated surfaces and pseudomanifolds.** A finite simplicial complex is a triangulated
closed surface if and only if each face lies in a triangle, each edge lies in exactly two triangles,
and the links of the vertices are connected. -/
theorem isTriangulatedSurface_iff : IsTriangulatedSurface K ↔
    K.faces.Finite ∧ K.IsClosedWeakPseudomanifold 2 ∧
      ∀ v, ({v} : Finset ι) ∈ K → IsConnectedComplex (link K {v}) := by
  constructor
  · rintro ⟨hfin, h⟩
    refine ⟨hfin, isClosedWeakPseudomanifold_iff_encard.2 ⟨isPure_iff.2 fun σ hσ => ?_,
      fun ρ hρ => ?_⟩, fun v hv => (isCycleComplex_iff.1 (h v hv)).2.2⟩
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
      have hvK := (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (by simp)
      have hL := isCycleComplex_iff.1 (h v hvK)
      have hpure := isPure_iff.1 (isClosedWeakPseudomanifold_iff_encard.1 hL.2.1).1
      obtain ⟨τ, hτ, hστ, hcard⟩ : ∃ τ ∈ link K {v}, σ.erase v ⊆ τ ∧ τ.card = 1 + 1 := by
        rcases (σ.erase v).eq_empty_or_nonempty with h0 | h0
        · obtain ⟨x, hx⟩ := hL.2.2.1
          obtain ⟨τ, h1, -, h2⟩ := hpure _ hx
          exact ⟨τ, h1, by simp [h0], h2⟩
        · exact hpure _ ((mem_link_singleton h0).2 ⟨by simp, by rwa [Finset.insert_erase hv]⟩)
      have hτ' := (mem_link_singleton (Finset.card_pos.1 (by omega))).1 hτ
      refine ⟨insert v τ, hτ'.2, ?_, by rw [Finset.card_insert_of_notMem hτ'.1, hcard]⟩
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hστ
    · obtain ⟨hρK, hcard⟩ := isRidge_iff.1 hρ
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hcard
      have hvK := (K.isRelLowerSet_faces hρK).2 (show ({v} : Finset ι) ⊆ {v, w} by simp) (by simp)
      have hL := (isClosedWeakPseudomanifold_iff_encard.1 (isCycleComplex_iff.1 (h v hvK)).2.1).2
      rw [← encard_incidentFacets_link (by simpa using hvw)]
      exact hL _ (isRidge_one_iff.2 ⟨w, rfl, (mem_link_singleton (by simp)).2
        ⟨by simpa using hvw, hρK⟩⟩)
  · rintro ⟨hfin, hK, hconn⟩
    refine ⟨hfin, fun v hv => isCycleComplex_iff.2 ⟨?_, ?_, hconn v hv⟩⟩
    · exact hfin.subset fun σ hσ => (mem_link.1 hσ).1
    obtain ⟨hpure, hdeg⟩ := isClosedWeakPseudomanifold_iff_encard.1 hK
    refine isClosedWeakPseudomanifold_iff_encard.2 ⟨isPure_iff.2 fun σ hσ => ?_, fun ρ hρ => ?_⟩
    · have hσ' := (mem_link_singleton (isRelLowerSet_faces _ hσ).1).1 hσ
      obtain ⟨τ, hτ, hστ, hcard⟩ := hpure.exists_coface hσ'.2
      have hvτ : v ∈ τ := hστ (Finset.mem_insert_self v σ)
      have hcard' : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hcard]
      refine ⟨τ.erase v, (mem_link_singleton (Finset.card_pos.1 (by omega))).2
        ⟨by simp, by rwa [Finset.insert_erase hvτ]⟩, fun x hx => ?_, hcard'⟩
      exact Finset.mem_erase.2 ⟨fun e => hσ'.1 (e ▸ hx), hστ (Finset.mem_insert_of_mem hx)⟩
    · obtain ⟨x, rfl, hx⟩ := isRidge_one_iff.1 hρ
      have hx' := (mem_link_singleton (by simp)).1 hx
      rw [encard_incidentFacets_link hx'.1]
      exact hdeg _ (isRidge_iff.2 ⟨hx'.2, Finset.card_pair (by simpa using hx'.1)⟩)

/-- The connected triangulated surfaces are the finite normal pseudomanifolds of dimension two. -/
theorem isTriangulatedSurface_and_isConnectedComplex_iff :
    IsTriangulatedSurface K ∧ IsConnectedComplex K ↔
      K.faces.Finite ∧ IsNormalPseudomanifold K 2 := by
  rw [isTriangulatedSurface_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, h4, fun τ hτ hcard => ?_⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega : τ.card ≤ 1)
      (Finset.card_pos.2 (K.isRelLowerSet_faces hτ).1))
    exact h3 v hτ
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, fun v hv => h4 _ hv (by simp)⟩, h3⟩

namespace IsTriangulatedSurface

variable (h : IsTriangulatedSurface K)

include h

theorem finite : K.faces.Finite := h.1

theorem isCycleComplex_link {v : ι} (hv : ({v} : Finset ι) ∈ K) : IsCycleComplex (link K {v}) :=
  h.2 v hv

theorem isClosedWeakPseudomanifold : K.IsClosedWeakPseudomanifold 2 :=
  (isTriangulatedSurface_iff.1 h).2.1

theorem isPure : K.IsPure 2 :=
  (isClosedWeakPseudomanifold_iff_encard.1 h.isClosedWeakPseudomanifold).1

/-- Every edge lies in exactly two triangles. -/
theorem ncard_incidentFacets {ρ : Finset ι} (hρ : ρ ∈ K) (hcard : ρ.card = 2) :
    (K.incidentFacets 2 ρ).ncard = 2 := by
  have h1 := (isClosedWeakPseudomanifold_iff_encard.1 h.isClosedWeakPseudomanifold).2 ρ
    (isRidge_iff.2 ⟨hρ, hcard⟩)
  rw [Set.ncard_def, h1]
  rfl

theorem card_le {σ : Finset ι} (hσ : σ ∈ K) : σ.card ≤ 3 := by
  obtain ⟨τ, -, h1, h2⟩ := h.isPure.exists_coface hσ
  exact (Finset.card_le_card h1).trans h2.le

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
