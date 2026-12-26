module

public import TopComb.GraphBraid.Connected
public import TopComb.GraphBraid.DiscretizedCubes
public import TopComb.GraphConfiguration.Overview

/-!
# Two points on the two minimal nonplanar graphs

The cube complex of the discretized configuration space of two points on a graph is a square
complex. For the complete graph with five vertices and for the complete bipartite graph with two
times three vertices it is a closed surface, as A. Abrams observed: the link of every vertex is a
cycle. This module proves this property of the links, that the squares have coherent orientations,
that the complexes are connected, and that the Euler characteristics are those of the closed
orientable surfaces of genus six and genus four. The homeomorphisms with these surfaces are not
constructed here.

## Main definitions

* `TopComb.CubeComplexes.CubicalComplex.IsCycleLink K x m`: the link of the vertex `x` is a cycle
  with `m` vertices.
* `TopComb.Multigraph.HasOrientedSquares Γ`: signs for the products of two disjoint edges such that
  the sum of the signed squares is a cycle.

## Main results

* `TopComb.Multigraph.discreteComplex_completeFive`: **two points on the complete graph with five
  vertices**: the complex is connected, all links are cycles with six vertices, the squares have
  coherent orientations, and the Euler characteristic is `2 - 2 * 6`.
* `TopComb.Multigraph.discreteComplex_completeBipartiteThree`: **two points on the complete
  bipartite graph with two times three vertices**: the complex is connected, all links are cycles
  with six or four vertices, the squares have coherent orientations, and the Euler characteristic
  is `2 - 2 * 4`.
* `TopComb.Multigraph.connectedSpace_of_reflTransGen`: a criterion for connected graphs.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
-/

@[expose] public section

noncomputable section

open Set TopComb.CubeComplexes TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

namespace TopComb

/-- The link of the vertex `x` is a cycle with `m` vertices: the simplices of the link are the
nonempty subsets of the sets of two consecutive vertices. -/
def CubeComplexes.CubicalComplex.IsCycleLink {V : Type*} (K : CubicalComplex V) (x : V)
    (m : ℕ) : Prop :=
  ∃ f : ZMod m → V, Function.Injective f ∧
    ∀ σ : Finset V, σ ∈ K.link x ↔ σ.Nonempty ∧ ∃ i, (σ : Set V) ⊆ {f i, f (i + 1)}

namespace Multigraph

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-! ### Connected graphs -/

/-- A graph is connected if all vertices can be reached from one vertex by edges. -/
theorem connectedSpace_of_reflTransGen (v : V) (h : ∀ w,
    Relation.ReflTransGen (fun a b => ∃ e c, Γ.ends e c = a ∧ Γ.ends e (!c) = b) v w) :
    ConnectedSpace Γ.Realization := by
  have h1 : ∀ e s t, Joined (Γ.char e s) (Γ.char e t) := fun e s t =>
    (PathConnectedSpace.joined s t).map (continuous_char e)
  have h2 : ∀ e c, ∃ t, Γ.char e t = .vertex (Γ.ends e c) := fun e c => by
    cases c
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have h3 : ∀ w, Joined (.vertex v : Γ.Realization) (.vertex w) := fun w => by
    induction h w with
    | refl => exact .refl _
    | tail _ hab ih =>
      obtain ⟨e, c, rfl, rfl⟩ := hab
      obtain ⟨s, hs⟩ := h2 e c
      obtain ⟨t, ht⟩ := h2 e (!c)
      exact ih.trans (hs ▸ ht ▸ h1 e s t)
  have h4 : ∀ x, Joined (.vertex v : Γ.Realization) x := fun x => by
    cases x with
    | vertex w => exact h3 w
    | edge e t =>
      obtain ⟨s, hs⟩ := h2 e false
      have h5 := (h3 _).trans (hs ▸ h1 e s t.1)
      rwa [char_of_mem t.2] at h5
  have : PathConnectedSpace Γ.Realization := ⟨⟨.vertex v⟩, fun x y => (h4 x).symm.trans (h4 y)⟩
  infer_instance

/-! ### The links -/

open DiscreteCell

/-- The vertex of the complex for two different vertices of the graph. -/
def twoVertex (u w : V) (h : u ≠ w) : Vertex V 2 :=
  ⟨![u, w], fun i j => by fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩

variable (Γ) in
/-- The neighbours of `u` that are different from `w`. -/
def freeNeighbours (u w : V) : Set V := {u' | u' ≠ u ∧ u' ≠ w ∧ {u, u'} ∈ Γ.cellSets}

theorem cube_eq_iff {S : Γ.DiscreteCell 2} {y : Vertex V 2} :
    y ∈ S.cube ↔ y.1 0 ∈ S.1 0 ∧ y.1 1 ∈ S.1 1 := Fin.forall_fin_two

/-- The product of two disjoint cells. -/
def twoCell {s t : Set V} (hs : s ∈ Γ.cellSets) (ht : t ∈ Γ.cellSets) (h : Disjoint s t) :
    Γ.DiscreteCell 2 :=
  ⟨![s, t], Fin.forall_fin_two.2 ⟨hs, ht⟩, fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm⟩

/-- **The link of a vertex of the complex of two points.** The simplices are the nonempty sets of
movements of the first point to `u'` and of the second point to `w'`, for `u' ≠ w'`. -/
theorem mem_link_twoVertex {u w : V} (h : u ≠ w)
    (h₁ : ∀ u' ∈ Γ.freeNeighbours u w, ∃ w' ∈ Γ.freeNeighbours w u, u' ≠ w')
    (h₂ : ∀ w' ∈ Γ.freeNeighbours w u, ∃ u' ∈ Γ.freeNeighbours u w, u' ≠ w')
    {σ : Finset (Vertex V 2)} : σ ∈ (Γ.discreteComplex 2).link (twoVertex u w h) ↔
      σ.Nonempty ∧ ∃ u' ∈ Γ.freeNeighbours u w, ∃ w' ∈ Γ.freeNeighbours w u, u' ≠ w' ∧
        ∀ y ∈ σ, y.1 = ![u', w] ∨ y.1 = ![u, w'] := by
  let x := twoVertex u w h
  constructor
  · rintro ⟨hne, hadj, _, ⟨S, rfl⟩, hx, hσ⟩
    obtain ⟨hx0, hx1⟩ := cube_eq_iff.1 hx
    change u ∈ S.1 0 at hx0
    change w ∈ S.1 1 at hx1
    have hd : Disjoint (S.1 0) (S.1 1) := S.2.2 0 1 (by decide)
    -- Every vertex in the link differs from `x` in one point.
    have h3 : ∀ y ∈ σ, y.1 0 ∈ S.1 0 ∧ y.1 1 ∈ S.1 1 ∧
        (y.1 0 ≠ u ∧ y.1 1 = w ∨ y.1 0 = u ∧ y.1 1 ≠ w) := fun y hy => by
      obtain ⟨h4, h5⟩ := cube_eq_iff.1 (hσ hy)
      refine ⟨h4, h5, ?_⟩
      obtain ⟨h6, T, hT⟩ := hadj y hy
      have h7 : x ∈ T.cube := hT ▸ mem_insert _ _
      have h8 : y ∈ T.cube := hT ▸ mem_insert_of_mem _ rfl
      by_cases h9 : y.1 0 = u <;> by_cases h10 : y.1 1 = w
      · exact (h6 (Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h9.symm, h10.symm⟩)))).elim
      · exact Or.inr ⟨h9, h10⟩
      · exact Or.inl ⟨h9, h10⟩
      · have h11 : y.1 0 ≠ w := fun h11 => disjoint_left.1 hd h4 (h11 ▸ hx1)
        have h12 : twoVertex (y.1 0) w h11 ∈ T.cube :=
          cube_eq_iff.2 ⟨(cube_eq_iff.1 h8).1, (cube_eq_iff.1 h7).2⟩
        rw [hT] at h12
        rcases h12 with h12 | h12
        · exact (h9 (congrFun (congrArg Subtype.val h12) 0)).elim
        · exact (h10 (congrFun (congrArg Subtype.val h12) 1).symm).elim
    have h4 : ∀ u' ∈ S.1 0, u' ≠ u → u' ∈ Γ.freeNeighbours u w := fun u' h4 h5 =>
      ⟨h5, fun h6 => disjoint_left.1 hd h4 (h6 ▸ hx1),
        eq_pair_of_mem (S.2.1 0) hx0 h4 h5.symm ▸ S.2.1 0⟩
    have h5 : ∀ w' ∈ S.1 1, w' ≠ w → w' ∈ Γ.freeNeighbours w u := fun w' h4 h5 =>
      ⟨h5, fun h6 => disjoint_left.1 hd (h6 ▸ hx0) h4,
        eq_pair_of_mem (S.2.1 1) hx1 h4 h5.symm ▸ S.2.1 1⟩
    have h6 : ∀ y ∈ σ, ∀ u' w', (∀ v ∈ S.1 0, v ≠ u → v = u') → (∀ v ∈ S.1 1, v ≠ w → v = w') →
        y.1 = ![u', w] ∨ y.1 = ![u, w'] := fun y hy u' w' h7 h8 => by
      obtain ⟨h9, h10, h11 | h11⟩ := h3 y hy
      · exact Or.inl (funext (Fin.forall_fin_two.2 ⟨h7 _ h9 h11.1, h11.2⟩))
      · exact Or.inr (funext (Fin.forall_fin_two.2 ⟨h11.1, h8 _ h10 h11.2⟩))
    have h7 : ∀ u' ∈ S.1 0, u' ≠ u → ∀ v ∈ S.1 0, v ≠ u → v = u' := fun u' h7 h8 v h9 h10 => by
      rw [eq_pair_of_mem (S.2.1 0) hx0 h7 h8.symm] at h9
      exact h9.resolve_left h10
    have h8 : ∀ w' ∈ S.1 1, w' ≠ w → ∀ v ∈ S.1 1, v ≠ w → v = w' := fun w' h7 h8 v h9 h10 => by
      rw [eq_pair_of_mem (S.2.1 1) hx1 h7 h8.symm] at h9
      exact h9.resolve_left h10
    refine ⟨hne, ?_⟩
    by_cases ha : ∃ u' ∈ S.1 0, u' ≠ u <;> by_cases hb : ∃ w' ∈ S.1 1, w' ≠ w
    · obtain ⟨u', hu, hu'⟩ := ha
      obtain ⟨w', hw, hw'⟩ := hb
      exact ⟨u', h4 _ hu hu', w', h5 _ hw hw', fun h9 => disjoint_left.1 hd hu (h9 ▸ hw),
        fun y hy => h6 y hy _ _ (h7 _ hu hu') (h8 _ hw hw')⟩
    · obtain ⟨u', hu, hu'⟩ := ha
      obtain ⟨w', hw, hne'⟩ := h₁ _ (h4 _ hu hu')
      exact ⟨u', h4 _ hu hu', w', hw, hne', fun y hy => h6 y hy _ _ (h7 _ hu hu')
        fun v hv hv' => (hb ⟨v, hv, hv'⟩).elim⟩
    · obtain ⟨w', hw, hw'⟩ := hb
      obtain ⟨u', hu, hne'⟩ := h₂ _ (h5 _ hw hw')
      exact ⟨u', hu, w', h5 _ hw hw', hne', fun y hy => h6 y hy _ _
        (fun v hv hv' => (ha ⟨v, hv, hv'⟩).elim) (h8 _ hw hw')⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨h9, h10, h11 | h11⟩ := h3 y hy
      · exact (ha ⟨_, h9, h11.1⟩).elim
      · exact (hb ⟨_, h10, h11.2⟩).elim
  · rintro ⟨hne, u', ⟨hu1, hu2, hu3⟩, w', ⟨hw1, hw2, hw3⟩, hne', hσ⟩
    have hd1 : Disjoint ({u, u'} : Set V) {w} := by simp [h.symm, hu2.symm]
    have hd2 : Disjoint ({u} : Set V) {w, w'} := by simp [h, hw2.symm]
    have hd : Disjoint ({u, u'} : Set V) {w, w'} := by
      simp [h.symm, hu2.symm, hw2, hne'.symm]
    refine ⟨hne, fun y hy => ?_, _, ⟨twoCell hu3 hw3 hd, rfl⟩,
      cube_eq_iff.2 ⟨mem_insert _ _, mem_insert _ _⟩, fun y hy => cube_eq_iff.2 ?_⟩
    · rcases hσ y hy with h3 | h3
      · refine ⟨fun h4 => hu1 (by rw [← h4] at h3; exact (congrFun h3 0).symm),
          twoCell hu3 (singleton_mem_cellSets w) hd1, ?_⟩
        ext z
        rw [cube_eq_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff, h3,
          funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
        change (z.1 0 = u ∨ z.1 0 = u') ∧ z.1 1 = w ↔
          (z.1 0 = u ∧ z.1 1 = w) ∨ (z.1 0 = u' ∧ z.1 1 = w)
        tauto
      · refine ⟨fun h4 => hw1 (by rw [← h4] at h3; exact (congrFun h3 1).symm),
          twoCell (singleton_mem_cellSets u) hw3 hd2, ?_⟩
        ext z
        rw [cube_eq_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff, h3,
          funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
        change z.1 0 = u ∧ (z.1 1 = w ∨ z.1 1 = w') ↔
          (z.1 0 = u ∧ z.1 1 = w) ∨ (z.1 0 = u ∧ z.1 1 = w')
        tauto
    · rcases hσ y hy with h3 | h3 <;> rw [h3]
      · exact ⟨mem_insert_of_mem _ rfl, mem_insert _ _⟩
      · exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩

/-- If the two points have the same three free neighbours, then the link is a hexagon. -/
theorem isCycleLink_six {u w : V} (h : u ≠ w) {c : Fin 3 → V} (hc : Function.Injective c)
    (hu : ∀ v, v ∈ Γ.freeNeighbours u w ↔ ∃ i, c i = v)
    (hw : ∀ v, v ∈ Γ.freeNeighbours w u ↔ ∃ i, c i = v) :
    (Γ.discreteComplex 2).IsCycleLink (twoVertex u w h) 6 := by
  have hcw : ∀ i, c i ≠ w := fun i => ((hu _).2 ⟨i, rfl⟩).2.1
  have hcu : ∀ i, u ≠ c i := fun i => ((hw _).2 ⟨i, rfl⟩).2.1.symm
  have key : ∀ i : Fin 3, ∃ j, c i ≠ c j := fun i => ⟨i + 1, hc.ne (by revert i; decide)⟩
  let f : ZMod 6 → Vertex V 2 := ![twoVertex _ _ (hcw 0), twoVertex _ _ (hcu 1),
    twoVertex _ _ (hcw 2), twoVertex _ _ (hcu 0), twoVertex _ _ (hcw 1), twoVertex _ _ (hcu 2)]
  have hf : Function.Injective f := fun i j hij => by
    have h0 := congrFun (congrArg Subtype.val hij) 0
    have h1 := congrFun (congrArg Subtype.val hij) 1
    clear hij
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [f, twoVertex, hc.eq_iff, hcu, (hcu _).symm] at h0 h1
  refine ⟨f, hf, fun σ => ?_⟩
  rw [mem_link_twoVertex h
    (fun u' hu' => by
      obtain ⟨i, rfl⟩ := (hu _).1 hu'
      obtain ⟨j, hj⟩ := key i
      exact ⟨_, (hw _).2 ⟨j, rfl⟩, hj⟩)
    (fun w' hw' => by
      obtain ⟨i, rfl⟩ := (hw _).1 hw'
      obtain ⟨j, hj⟩ := key i
      exact ⟨_, (hu _).2 ⟨j, rfl⟩, hj.symm⟩)]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u', hu', w', hw', hne, hσ⟩
    obtain ⟨i, rfl⟩ := (hu _).1 hu'
    obtain ⟨j, rfl⟩ := (hw _).1 hw'
    have hij : i ≠ j := fun hij => hne (hij ▸ rfl)
    have h1 : ∀ k : ZMod 6, (f k = twoVertex _ _ (hcw i) ∧ f (k + 1) = twoVertex _ _ (hcu j)) ∨
        (f (k + 1) = twoVertex _ _ (hcw i) ∧ f k = twoVertex _ _ (hcu j)) →
          ∃ k : ZMod 6, (σ : Set (Vertex V 2)) ⊆ {f k, f (k + 1)} := fun k hk => by
      refine ⟨k, fun y hy => ?_⟩
      rcases hσ y hy with h1 | h1 <;> rcases hk with hk | hk
      · exact Or.inl (Subtype.ext (h1.trans (congrArg Subtype.val hk.1).symm))
      · exact Or.inr (Subtype.ext (h1.trans (congrArg Subtype.val hk.1).symm))
      · exact Or.inr (Subtype.ext (h1.trans (congrArg Subtype.val hk.2).symm))
      · exact Or.inl (Subtype.ext (h1.trans (congrArg Subtype.val hk.2).symm))
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h1 0 (Or.inl ⟨rfl, rfl⟩)
    · exact h1 5 (Or.inr ⟨rfl, rfl⟩)
    · exact h1 3 (Or.inr ⟨rfl, rfl⟩)
    · exact (hij rfl).elim
    · exact h1 4 (Or.inl ⟨rfl, rfl⟩)
    · exact h1 2 (Or.inl ⟨rfl, rfl⟩)
    · exact h1 1 (Or.inr ⟨rfl, rfl⟩)
    · exact (hij rfl).elim
  · rintro ⟨k, hσ⟩
    have h1 : ∀ i j : Fin 3, i ≠ j → (∀ y ∈ σ, y = twoVertex _ _ (hcw i) ∨
        y = twoVertex _ _ (hcu j)) → ∃ u' ∈ Γ.freeNeighbours u w, ∃ w' ∈ Γ.freeNeighbours w u,
          u' ≠ w' ∧ ∀ y ∈ σ, y.1 = ![u', w] ∨ y.1 = ![u, w'] := fun i j hij h1 =>
      ⟨_, (hu _).2 ⟨i, rfl⟩, _, (hw _).2 ⟨j, rfl⟩, hc.ne hij, fun y hy =>
        (h1 y hy).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    change Fin 6 at k
    fin_cases k
    · exact h1 0 1 (by decide) hσ
    · exact h1 2 1 (by decide) fun y hy => (hσ hy).symm
    · exact h1 2 0 (by decide) hσ
    · exact h1 1 0 (by decide) fun y hy => (hσ hy).symm
    · exact h1 1 2 (by decide) hσ
    · exact h1 0 2 (by decide) fun y hy => (hσ hy).symm

/-- If the two points have disjoint pairs of free neighbours, then the link is a square. -/
theorem isCycleLink_four {u w : V} (h : u ≠ w) {p q : Fin 2 → V} (hp : p 0 ≠ p 1) (hq : q 0 ≠ q 1)
    (hpq : ∀ i j, p i ≠ q j) (hu : ∀ v, v ∈ Γ.freeNeighbours u w ↔ ∃ i, p i = v)
    (hw : ∀ v, v ∈ Γ.freeNeighbours w u ↔ ∃ i, q i = v) :
    (Γ.discreteComplex 2).IsCycleLink (twoVertex u w h) 4 := by
  have hcw : ∀ i, p i ≠ w := fun i => ((hu _).2 ⟨i, rfl⟩).2.1
  have hcu : ∀ i, u ≠ q i := fun i => ((hw _).2 ⟨i, rfl⟩).2.1.symm
  have hcu' : ∀ i, p i ≠ u := fun i => ((hu _).2 ⟨i, rfl⟩).1
  let f : ZMod 4 → Vertex V 2 := ![twoVertex _ _ (hcw 0), twoVertex _ _ (hcu 0),
    twoVertex _ _ (hcw 1), twoVertex _ _ (hcu 1)]
  have hf : Function.Injective f := fun i j hij => by
    have h0 := congrFun (congrArg Subtype.val hij) 0
    have h1 := congrFun (congrArg Subtype.val hij) 1
    clear hij
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [f, twoVertex, hp, hq, hp.symm, hq.symm, hcu', (hcu' _).symm] at h0 h1
  refine ⟨f, hf, fun σ => ?_⟩
  rw [mem_link_twoVertex h
    (fun u' hu' => by
      obtain ⟨i, rfl⟩ := (hu _).1 hu'
      exact ⟨_, (hw _).2 ⟨0, rfl⟩, hpq _ _⟩)
    (fun w' hw' => by
      obtain ⟨i, rfl⟩ := (hw _).1 hw'
      exact ⟨_, (hu _).2 ⟨0, rfl⟩, hpq _ _⟩)]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u', hu', w', hw', hne, hσ⟩
    obtain ⟨i, rfl⟩ := (hu _).1 hu'
    obtain ⟨j, rfl⟩ := (hw _).1 hw'
    have h1 : ∀ k : ZMod 4, (f k = twoVertex _ _ (hcw i) ∧ f (k + 1) = twoVertex _ _ (hcu j)) ∨
        (f (k + 1) = twoVertex _ _ (hcw i) ∧ f k = twoVertex _ _ (hcu j)) →
          ∃ k : ZMod 4, (σ : Set (Vertex V 2)) ⊆ {f k, f (k + 1)} := fun k hk => by
      refine ⟨k, fun y hy => ?_⟩
      rcases hσ y hy with h1 | h1 <;> rcases hk with hk | hk
      · exact Or.inl (Subtype.ext (h1.trans (congrArg Subtype.val hk.1).symm))
      · exact Or.inr (Subtype.ext (h1.trans (congrArg Subtype.val hk.1).symm))
      · exact Or.inr (Subtype.ext (h1.trans (congrArg Subtype.val hk.2).symm))
      · exact Or.inl (Subtype.ext (h1.trans (congrArg Subtype.val hk.2).symm))
    fin_cases i <;> fin_cases j
    · exact h1 0 (Or.inl ⟨rfl, rfl⟩)
    · exact h1 3 (Or.inr ⟨rfl, rfl⟩)
    · exact h1 1 (Or.inr ⟨rfl, rfl⟩)
    · exact h1 2 (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨k, hσ⟩
    have h1 : ∀ i j : Fin 2, (∀ y ∈ σ, y = twoVertex _ _ (hcw i) ∨
        y = twoVertex _ _ (hcu j)) → ∃ u' ∈ Γ.freeNeighbours u w, ∃ w' ∈ Γ.freeNeighbours w u,
          u' ≠ w' ∧ ∀ y ∈ σ, y.1 = ![u', w] ∨ y.1 = ![u, w'] := fun i j h1 =>
      ⟨_, (hu _).2 ⟨i, rfl⟩, _, (hw _).2 ⟨j, rfl⟩, hpq _ _, fun y hy =>
        (h1 y hy).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    change Fin 4 at k
    fin_cases k
    · exact h1 0 0 hσ
    · exact h1 1 0 fun y hy => (hσ hy).symm
    · exact h1 1 1 hσ
    · exact h1 0 1 fun y hy => (hσ hy).symm

/-! ### The homotopy type -/

open scoped Classical in
instance finiteCWType_discreteComplex [Finite V] (n : ℕ) :
    TauCeti.FiniteCWType (Γ.discreteComplex n).Realization := by
  have : Finite (Γ.discreteComplex n).Cell := .of_equiv _ (Γ.discreteCellEquiv n).toEquiv
  let : LinearOrder (Γ.discreteComplex n).Cell := IsWellOrder.linearOrder WellOrderingRel
  let := AbstractSimplicialComplex.realizationCWComplex
    (orderComplex (Γ.discreteComplex n).Cell)
  have := AbstractSimplicialComplex.finite_realizationCWComplex
    (orderComplex (Γ.discreteComplex n).Cell)
  exact (Homeomorph.Set.univ (Γ.discreteComplex n).Realization).symm.finiteCWType

/-- The complex of two points on a finite graph without loops and multiple edges is path-connected
if the graph is connected and has a vertex of degree at least three, and its Euler characteristic
is the one of the space of two ordered points. -/
theorem discreteComplex_two {V E : Type u} {Γ : Multigraph V E} [Finite V] [Finite E]
    (hΓ : Γ.IsSimple) [ConnectedSpace Γ.Realization] (hv : ∃ v, 3 ≤ Γ.degree v) :
    PathConnectedSpace (Γ.discreteComplex 2).Realization ∧
      TauCeti.eulerChar (Γ.discreteComplex 2).Realization =
        TauCeti.eulerChar (OrderedConfiguration Γ.Realization 2) := by
  have := pathConnectedSpace_orderedPoints hv 2
  let e := (exists_homotopyEquiv_discretized_two hΓ).choose.symm.trans
    (nonempty_homotopyEquiv_discreteComplex hΓ 2).some
  exact ⟨e.pathConnectedSpace, e.symm.eulerChar_eq⟩

/-! ### Orientations -/

section Orientation

variable [Fintype V] [DecidableEq V] [Fintype E]

variable (Γ) in
/-- The incidence number of an edge and a vertex. -/
def incidence (e : E) (v : V) : ℤ :=
  (if Γ.ends e true = v then 1 else 0) - if Γ.ends e false = v then 1 else 0

variable (Γ) in
/-- The edges `e` and `f` have no common vertex. -/
abbrev AreDisjoint (e f : E) : Prop := ∀ b c, Γ.ends e b ≠ Γ.ends f c

variable (Γ) in
/-- **The squares have coherent orientations.** There are signs `ε e f` for the products `e × f` of
disjoint edges, such that the sum of the signed squares is a cycle: the coefficients of all products
of a vertex and an edge in its boundary vanish. -/
def HasOrientedSquares : Prop :=
  ∃ ε : E → E → ℤ, (∀ e f, Γ.AreDisjoint e f → ε e f = 1 ∨ ε e f = -1) ∧
    (∀ v f, (∀ c, v ≠ Γ.ends f c) →
      ∑ e, (if Γ.AreDisjoint e f then Γ.incidence e v * ε e f else 0) = 0) ∧
    ∀ e v, (∀ c, Γ.ends e c ≠ v) →
      ∑ f, (if Γ.AreDisjoint e f then Γ.incidence f v * ε e f else 0) = 0

end Orientation

/-- The sign of the order of two numbers. -/
def orderSign (a b : ℕ) : ℤ := if a < b then 1 else -1

theorem hasOrientedSquares_completeFive : completeFive.HasOrientedSquares := by
  refine ⟨fun e f => (-1) ^ (e.1.1 + e.1.2 + f.1.1 + f.1.2 : ℕ) * orderSign e.1.1 f.1.1 *
    orderSign e.1.1 f.1.2 * orderSign e.1.2 f.1.1 * orderSign e.1.2 f.1.2, ?_, ?_, ?_⟩ <;>
  decide +kernel

theorem hasOrientedSquares_completeBipartiteThree :
    completeBipartiteThree.HasOrientedSquares := by
  refine ⟨fun e f => (-1) ^ (e.1 + e.2 + f.1 + f.2 : ℕ) * orderSign e.1 f.1 *
    orderSign e.2 f.2, ?_, ?_, ?_⟩ <;>
  decide +kernel

/-! ### The complete graph with five vertices -/

theorem mem_freeNeighbours_completeFive {u w v : Fin 5} :
    v ∈ completeFive.freeNeighbours u w ↔ v ≠ u ∧ v ≠ w := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Or.inr ?_⟩⟩
  rcases lt_or_gt_of_ne h.1 with h1 | h1
  · exact ⟨⟨(v, u), h1⟩, pair_comm _ _⟩
  · exact ⟨⟨(u, v), h1⟩, rfl⟩

instance connectedSpace_completeFive : ConnectedSpace completeFive.Realization :=
  connectedSpace_of_reflTransGen 0 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact .refl
    · exact .single ⟨⟨(0, w), Fin.pos_of_ne_zero hw⟩, false, rfl, rfl⟩

/-- **The links for two points on the complete graph with five vertices** are hexagons. -/
theorem isCycleLink_completeFive (x : Vertex (Fin 5) 2) :
    (completeFive.discreteComplex 2).IsCycleLink x 6 := by
  have h : x.1 0 ≠ x.1 1 := x.2.ne (by decide)
  have hx : x = twoVertex _ _ h := Subtype.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have key : ∀ u w : Fin 5, u ≠ w → ∃ c : Fin 3 → Fin 5, Function.Injective c ∧
      ∀ v, v ≠ u ∧ v ≠ w ↔ ∃ i, c i = v := by
    intro u w h
    have h1 : ({u, w}ᶜ : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_compl, Finset.card_pair h]
      rfl
    refine ⟨({u, w}ᶜ : Finset (Fin 5)).orderEmbOfFin h1, (Finset.orderEmbOfFin _ h1).injective,
      fun v => ?_⟩
    have h2 := Set.ext_iff.1 (Finset.range_orderEmbOfFin _ h1) v
    rw [mem_range] at h2
    rw [h2]
    simp [and_comm]
  obtain ⟨c, hc, h1⟩ := key _ _ h
  rw [hx]
  exact isCycleLink_six h hc (fun v => mem_freeNeighbours_completeFive.trans (h1 v))
    fun v => mem_freeNeighbours_completeFive.trans (and_comm.trans (h1 v))

/-- **Two points on the complete graph with five vertices** (A. Abrams, *Configuration spaces and
braid groups of graphs*). The square complex of the discretized configuration space has the
combinatorial properties of a closed orientable surface of genus six: it is path-connected, the
links of all vertices are cycles with six vertices, the squares have coherent orientations, and the
Euler characteristic is `2 - 2 * 6`. -/
theorem discreteComplex_completeFive :
    PathConnectedSpace (completeFive.discreteComplex 2).Realization ∧
      (∀ x, (completeFive.discreteComplex 2).IsCycleLink x 6) ∧
      completeFive.HasOrientedSquares ∧
      TauCeti.eulerChar (completeFive.discreteComplex 2).Realization = 2 - 2 * 6 := by
  obtain ⟨h1, h2⟩ := discreteComplex_two isSimple_completeFive ⟨0, by simp [degree_completeFive]⟩
  exact ⟨h1, isCycleLink_completeFive, hasOrientedSquares_completeFive,
    h2.trans eulerChar_configuration_completeFive⟩

/-! ### The complete bipartite graph with two times three vertices -/

theorem mem_freeNeighbours_completeBipartiteThree {u w v : Fin 3 ⊕ Fin 3} :
    v ∈ completeBipartiteThree.freeNeighbours u w ↔ v.isLeft ≠ u.isLeft ∧ v ≠ w := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2⟩
    rcases h3 with ⟨a, h3⟩ | ⟨e, h3⟩
    · have h4 : u = a := (h3 ▸ mem_insert _ _ : u ∈ ({a} : Set _))
      have h5 : v = a := (h3 ▸ mem_insert_of_mem _ rfl : v ∈ ({a} : Set _))
      exact (h1 (h5.trans h4.symm)).elim
    · have h4 : u ∈ ({.inl e.1, .inr e.2} : Set (Fin 3 ⊕ Fin 3)) := h3 ▸ mem_insert _ _
      have h5 : v ∈ ({.inl e.1, .inr e.2} : Set (Fin 3 ⊕ Fin 3)) := h3 ▸ mem_insert_of_mem _ rfl
      rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl
      · exact (h1 rfl).elim
      · simp
      · simp
      · exact (h1 rfl).elim
  · rintro ⟨h1, h2⟩
    refine ⟨fun h3 => h1 (h3 ▸ rfl), h2, Or.inr ?_⟩
    rcases u with u | u <;> rcases v with v | v
    · exact (h1 rfl).elim
    · exact ⟨(u, v), rfl⟩
    · exact ⟨(v, u), pair_comm _ _⟩
    · exact (h1 rfl).elim

instance connectedSpace_completeBipartiteThree :
    ConnectedSpace completeBipartiteThree.Realization :=
  connectedSpace_of_reflTransGen (.inl 0) fun w => by
    rcases w with w | w
    · exact (Relation.ReflTransGen.single ⟨(0, 0), false, rfl, rfl⟩).tail ⟨(w, 0), true, rfl, rfl⟩
    · exact .single ⟨(0, w), false, rfl, rfl⟩

/-- **The links for two points on the complete bipartite graph** with two times three vertices are
hexagons if the two points are in the same part, and squares otherwise. -/
theorem isCycleLink_completeBipartiteThree (x : Vertex (Fin 3 ⊕ Fin 3) 2) :
    (completeBipartiteThree.discreteComplex 2).IsCycleLink x
      (if (x.1 0).isLeft = (x.1 1).isLeft then 6 else 4) := by
  obtain ⟨u, w, h, rfl⟩ : ∃ u w h, x = twoVertex u w h :=
    ⟨_, _, x.2.ne (by decide : (0 : Fin 2) ≠ 1),
      Subtype.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))⟩
  change CubicalComplex.IsCycleLink _ _ (if u.isLeft = w.isLeft then 6 else 4)
  have key : ∀ a : Fin 3, ∃ p : Fin 2 → Fin 3, p 0 ≠ p 1 ∧ ∀ b, b ≠ a ↔ ∃ i, p i = b := by decide
  rcases u with u | u <;> rcases w with w | w
  · exact isCycleLink_six h (c := .inr) Sum.inr_injective
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp)
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp)
  · obtain ⟨p, hp, hp'⟩ := key w
    obtain ⟨q, hq, hq'⟩ := key u
    exact isCycleLink_four h (p := fun i => .inr (p i)) (q := fun i => .inl (q i))
      (Sum.inr_injective.ne hp) (Sum.inl_injective.ne hq) (fun _ _ => Sum.inr_ne_inl)
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp [hp'])
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp [hq'])
  · obtain ⟨p, hp, hp'⟩ := key w
    obtain ⟨q, hq, hq'⟩ := key u
    exact isCycleLink_four h (p := fun i => .inl (p i)) (q := fun i => .inr (q i))
      (Sum.inl_injective.ne hp) (Sum.inr_injective.ne hq) (fun _ _ => Sum.inl_ne_inr)
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp [hp'])
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp [hq'])
  · exact isCycleLink_six h (c := .inl) Sum.inl_injective
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp)
      (fun v => by rw [mem_freeNeighbours_completeBipartiteThree]; cases v <;> simp)

theorem isSimple_completeBipartiteThree : completeBipartiteThree.IsSimple :=
  ⟨fun _ => Sum.inl_ne_inr, by
    change Function.Injective fun e : Fin 3 × Fin 3 =>
      s((.inl e.1 : Fin 3 ⊕ Fin 3), (.inr e.2 : Fin 3 ⊕ Fin 3))
    decide⟩

/-- **Two points on the complete bipartite graph with two times three vertices** (A. Abrams,
*Configuration spaces and braid groups of graphs*). The square complex of the discretized
configuration space has the combinatorial properties of a closed orientable surface of genus four:
it is path-connected, the links of all vertices are cycles with six or four vertices, the squares
have coherent orientations, and the Euler characteristic is `2 - 2 * 4`. -/
theorem discreteComplex_completeBipartiteThree :
    PathConnectedSpace (completeBipartiteThree.discreteComplex 2).Realization ∧
      (∀ x : Vertex (Fin 3 ⊕ Fin 3) 2, (completeBipartiteThree.discreteComplex 2).IsCycleLink x
        (if (x.1 0).isLeft = (x.1 1).isLeft then 6 else 4)) ∧
      completeBipartiteThree.HasOrientedSquares ∧
      TauCeti.eulerChar (completeBipartiteThree.discreteComplex 2).Realization = 2 - 2 * 4 := by
  obtain ⟨h1, h2⟩ := discreteComplex_two isSimple_completeBipartiteThree
    ⟨.inl 0, by simp [degree_completeBipartiteThree]⟩
  exact ⟨h1, isCycleLink_completeBipartiteThree, hasOrientedSquares_completeBipartiteThree,
    h2.trans eulerChar_configuration_completeBipartiteThree⟩

end Multigraph

end TopComb
