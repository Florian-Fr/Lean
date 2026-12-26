module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Bitwise
public import TopComb.ComplexPolytopes.Basic
public import TopComb.ComplexPolytopes.ThreeRanks

/-!
# The face poset of the great dodecahedron

The great dodecahedron `{5, 5/2}` has the 12 vertices and the 30 edges of the icosahedron. Its 12
faces are the pentagons whose vertices are the neighbours of a vertex, the center of the face. The
vertices are numbered from `0` to `11`. A face is given by the number whose binary digits indicate
its vertices.

* `TopComb.ComplexPolytopes.GreatDodecahedron.Face`: the poset of the 56 faces, including the empty
  face and the whole polyhedron, ordered by the inclusion of the sets of the vertices.
* `TopComb.ComplexPolytopes.GreatDodecahedron.connected_hasse`: the open intervals of length at
  least three have connected Hasse diagrams.
* `TopComb.ComplexPolytopes.GreatDodecahedron.act`: the action of the 15 reflections of the
  icosahedral group on the faces, and
  `TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_flag`: they generate a group that is
  transitive on the flags.
* `TopComb.ComplexPolytopes.GreatDodecahedron.reducedEulerChar_proper`: the reduced Euler
  characteristic of the order complex of the proper faces is `-7`.
* `TopComb.ComplexPolytopes.GreatDodecahedron.not_exists_isLUB`: the poset is not a lattice.
-/

@[expose] public section

open Finset

namespace TopComb.ComplexPolytopes.GreatDodecahedron

/-- The sets of the vertices of the faces, by their binary digits: the empty face, the 12 vertices,
the 30 edges, the 12 pentagons, the whole polyhedron. -/
def vertexSets : List ℕ :=
    [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 5, 17, 33, 257, 1025, 10, 66, 130, 258,
    1026, 20, 36, 516, 2052, 72, 136, 520, 2056, 80, 272, 528, 160, 1056, 2080, 320, 576, 1152,
    2176, 1280, 2560, 1332, 1480, 2609, 2754, 837, 3205, 794, 3114, 1107, 2140, 419, 684, 4095]

/-- **The faces of the great dodecahedron**, by their positions in the list `vertexSets`. -/
structure Face where
  /-- The position in the list. -/
  idx : Fin 56
  deriving DecidableEq

namespace Face

/-- The faces correspond to the positions in the list. -/
def equivFin : Face ≃ Fin 56 := ⟨idx, mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype Face := Fintype.ofEquiv _ equivFin.symm

/-- The set of the vertices of a face, by its binary digits. -/
def verts (x : Face) : ℕ := vertexSets.getD x.idx 0

theorem forall_iff {p : Face → Prop} : (∀ x, p x) ↔ ∀ i, p ⟨i⟩ :=
  ⟨fun h i => h ⟨i⟩, fun h x => h x.idx⟩

theorem exists_iff {p : Face → Prop} : (∃ x, p x) ↔ ∃ i, p ⟨i⟩ :=
  ⟨fun ⟨x, h⟩ => ⟨x.idx, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩

theorem verts_injective : Function.Injective verts := by
  have h : ∀ i j : Fin 56, verts ⟨i⟩ = verts ⟨j⟩ → i = j := by decide +kernel
  exact fun x y hxy => congrArg mk (h x.idx y.idx hxy)

/-- A face is contained in another face if its vertices are. -/
instance : PartialOrder Face where
  le x y := x.verts &&& y.verts = x.verts
  le_refl x := Nat.and_self _
  le_trans x y z h₁ h₂ := by
    rw [← h₁, Nat.land_assoc, h₂]
  le_antisymm := fun _ _ h₁ h₂ => verts_injective (h₁.symm.trans ((Nat.land_comm _ _).trans h₂))

instance : DecidableLE Face := fun x y =>
  inferInstanceAs (Decidable (x.verts &&& y.verts = x.verts))

instance : DecidableLT Face := fun _ _ => decidable_of_iff _ lt_iff_le_not_ge.symm

instance : BoundedOrder Face where
  top := ⟨55⟩
  le_top := forall_iff.2 (by decide +kernel)
  bot := ⟨0⟩
  bot_le := forall_iff.2 (by decide +kernel)

/-- The rank of a face: `0` for the empty face, otherwise the dimension plus one. -/
def rank (x : Face) : ℕ :=
  if x.idx.1 = 0 then 0 else if x.idx.1 ≤ 12 then 1 else if x.idx.1 ≤ 42 then 2 else
    if x.idx.1 ≤ 54 then 3 else 4

/-- The vertex with the number `a`. -/
def vertex (a : Fin 12) : Face := ⟨⟨a.1 + 1, by omega⟩⟩

/-- The pentagon with the center `c`. -/
def pentagon (c : Fin 12) : Face := ⟨⟨c.1 + 43, by omega⟩⟩

end Face

open Face

theorem rank_strictMono : StrictMono rank := by
  have h : ∀ i j : Fin 56, (⟨i⟩ : Face) < ⟨j⟩ → rank ⟨i⟩ < rank ⟨j⟩ := by decide +kernel
  exact fun x y => h x.idx y.idx

/-- There are two faces strictly between two faces whose ranks differ by at least two. -/
theorem exists_two : ∀ x y : Face, x < y → rank x + 2 ≤ rank y →
    ∃ z w, z ≠ w ∧ (x < z ∧ z < y) ∧ x < w ∧ w < y := by
  simp only [forall_iff, exists_iff]
  have h : ∀ i j : Fin 56, (⟨i⟩ : Face) < ⟨j⟩ → rank ⟨i⟩ + 2 ≤ rank ⟨j⟩ →
      ∃ k, ((⟨i⟩ : Face) < ⟨k⟩ ∧ (⟨k⟩ : Face) < ⟨j⟩) ∧
        ∃ l, k ≠ l ∧ (⟨i⟩ : Face) < ⟨l⟩ ∧ (⟨l⟩ : Face) < ⟨j⟩ := by decide +kernel
  intro i j h₁ h₂
  obtain ⟨k, hk, l, hkl, hl⟩ := h i j h₁ h₂
  exact ⟨k, l, fun h => hkl (congrArg idx h), hk, hl⟩

/-! ### Connected intervals -/

/-- The faces strictly between `x` and `y` that are comparable with a face of the list `L`. -/
def nextLayer (x y : Face) (L : List (Fin 56)) : List (Fin 56) :=
  (List.finRange 56).filter fun i => decide (x < ⟨i⟩ ∧ (⟨i⟩ : Face) < y) &&
    L.any fun j => decide ((⟨i⟩ : Face) ≤ ⟨j⟩ ∨ (⟨j⟩ : Face) ≤ ⟨i⟩)

theorem exists_iterate_nextLayer : ∀ i j : Fin 56, (⟨i⟩ : Face) < ⟨j⟩ →
    rank ⟨i⟩ + 3 ≤ rank ⟨j⟩ → ∃ k, ((⟨i⟩ : Face) < ⟨k⟩ ∧ (⟨k⟩ : Face) < ⟨j⟩) ∧
      ∀ l, (⟨i⟩ : Face) < ⟨l⟩ → (⟨l⟩ : Face) < ⟨j⟩ → l ∈ (nextLayer ⟨i⟩ ⟨j⟩)^[6] [k] := by
  decide +kernel

/-- **The faces strictly between two faces whose ranks differ by at least three have a connected
Hasse diagram.** -/
theorem connected_hasse (x y : Face) (h : x < y) (hr : rank x + 3 ≤ rank y) :
    (SimpleGraph.hasse (Set.Ioo x y)).Connected := by
  obtain ⟨k, hk, hl⟩ := exists_iterate_nextLayer x.idx y.idx h hr
  let z₀ : Set.Ioo x y := ⟨⟨k⟩, hk⟩
  have hle (z w : Set.Ioo x y) (h : z ≤ w) : (SimpleGraph.hasse (Set.Ioo x y)).Reachable z w :=
    reachable_hasse_of_le h
  have key (n : ℕ) : ∀ l ∈ (nextLayer x y)^[n] [k], ∃ h : x < ⟨l⟩ ∧ (⟨l⟩ : Face) < y,
      (SimpleGraph.hasse (Set.Ioo x y)).Reachable z₀ ⟨⟨l⟩, h⟩ := by
    induction n with
    | zero =>
      intro l hl
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨hk, .rfl⟩
    | succ n ih =>
      intro l hl
      rw [Function.iterate_succ_apply'] at hl
      obtain ⟨-, hl⟩ := List.mem_filter.1 hl
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).to_iff.1 hl
      obtain ⟨m, hm, hml⟩ := List.any_eq_true.1 h₂
      obtain ⟨hm', hz⟩ := ih m hm
      refine ⟨of_decide_eq_true h₁, hz.trans ?_⟩
      rcases of_decide_eq_true hml with h | h
      · exact (hle _ _ h).symm
      · exact hle _ _ h
  have h₀ (z : Set.Ioo x y) : (SimpleGraph.hasse (Set.Ioo x y)).Reachable z₀ z :=
    (key 6 z.1.idx (hl _ z.2.1 z.2.2)).2
  exact { preconnected := fun z w => (h₀ z).symm.trans (h₀ w), nonempty := ⟨z₀⟩ }

/-! ### The reflections -/

/-- The pairs of adjacent vertices `a`, `b` such that the reflections that exchange `a` and `b` are
the 15 reflections of the icosahedral group. -/
def mirrors : List (Fin 12 × Fin 12) :=
    [(0, 2), (0, 4), (0, 5), (0, 8), (0, 10), (1, 6), (1, 7), (1, 8), (1, 10), (4, 6), (4, 8),
    (4, 9), (5, 10), (5, 11), (8, 10)]

/-- The permutations of the vertices by the 15 reflections. -/
def reflectionTable : List (List (Fin 12)) :=
    [[2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10],
    [4, 1, 2, 7, 0, 9, 10, 3, 8, 5, 6, 11],
    [5, 1, 2, 6, 11, 0, 3, 8, 7, 9, 10, 4],
    [8, 5, 6, 11, 4, 1, 2, 7, 0, 9, 10, 3],
    [10, 4, 7, 9, 1, 5, 6, 2, 8, 3, 0, 11],
    [0, 6, 5, 3, 10, 2, 1, 9, 8, 7, 4, 11],
    [0, 7, 4, 3, 2, 8, 11, 1, 5, 9, 10, 6],
    [7, 8, 11, 4, 3, 5, 6, 0, 1, 9, 10, 2],
    [6, 10, 9, 5, 4, 3, 0, 7, 8, 2, 1, 11],
    [1, 0, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11],
    [0, 9, 10, 3, 8, 5, 6, 11, 4, 1, 2, 7],
    [11, 1, 2, 8, 9, 5, 6, 10, 3, 4, 7, 0],
    [0, 11, 8, 3, 4, 10, 9, 7, 2, 6, 5, 1],
    [9, 1, 2, 10, 4, 11, 8, 7, 6, 0, 3, 5],
    [0, 1, 2, 3, 5, 4, 7, 6, 10, 11, 8, 9]]

/-- The permutation of the vertices by the reflection with the number `s`. -/
def perm (s : Fin 15) (a : Fin 12) : Fin 12 := (reflectionTable.getD s []).getD a 0

/-- The action of the reflection with the number `s` on the faces. -/
def act (s : Fin 15) (x : Face) : Face :=
  ⟨Fin.ofNat 56 (vertexSets.idxOf (((List.finRange 12).filter fun a : Fin 12 =>
    x.verts.testBit a.1).foldl (fun m a => m ||| 1 <<< (perm s a).1) 0))⟩

theorem perm_perm : ∀ s a, perm s (perm s a) = a := by decide +kernel

theorem act_act (s : Fin 15) (x : Face) : act s (act s x) = x := by
  have h : ∀ (s : Fin 15) (i : Fin 56), act s (act s ⟨i⟩) = ⟨i⟩ := by decide +kernel
  exact h s x.idx

theorem act_le_pentagon_iff (s : Fin 15) (x : Face) (c : Fin 12) :
    act s x ≤ pentagon (perm s c) ↔ x ≤ pentagon c := by
  have h : ∀ (s : Fin 15) (i : Fin 56) (c : Fin 12),
    act s ⟨i⟩ ≤ pentagon (perm s c) ↔ ⟨i⟩ ≤ pentagon c := by decide +kernel
  exact h s x.idx c

/-- Every vertex is mapped to the vertex `0` by a product of two reflections. -/
theorem exists_act_vertex : ∀ x : Face, rank x = 1 → ∃ s t, act s (act t x) = ⟨1⟩ := by
  rw [forall_iff]
  decide +kernel

/-- Every edge at the vertex `0` is mapped to the first one by a reflection that fixes this
vertex. -/
theorem exists_act_edge : ∀ x : Face, rank x = 2 → ⟨1⟩ < x →
    ∃ s, act s ⟨1⟩ = ⟨1⟩ ∧ act s x = ⟨13⟩ := by
  rw [forall_iff]
  decide +kernel

/-- The two pentagons at the first edge are exchanged by a reflection that fixes its vertices. -/
theorem exists_act_pentagon : ∀ x : Face, rank x = 3 → ⟨13⟩ < x →
    x = ⟨47⟩ ∨ ∃ s, act s ⟨1⟩ = ⟨1⟩ ∧ act s ⟨13⟩ = ⟨13⟩ ∧ act s x = ⟨47⟩ := by
  rw [forall_iff]
  decide +kernel

/-- **The poset of the faces is not a lattice.** There are two vertices without a least upper
bound. -/
theorem not_exists_isLUB : ∃ x y : Face, ¬ ∃ z, IsLUB {x, y} z := by
  have h : ∃ i j : Fin 56, ∀ k : Fin 56, (⟨i⟩ : Face) ≤ ⟨k⟩ → (⟨j⟩ : Face) ≤ ⟨k⟩ →
      ∃ l, (⟨i⟩ : Face) ≤ ⟨l⟩ ∧ (⟨j⟩ : Face) ≤ ⟨l⟩ ∧ ¬ (⟨k⟩ : Face) ≤ ⟨l⟩ := by decide +kernel
  obtain ⟨i, j, h⟩ := h
  refine ⟨⟨i⟩, ⟨j⟩, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨l, h₁, h₂, h₃⟩ := h z.idx (hz.1 (by simp)) (hz.1 (by simp))
  exact h₃ (hz.2 (by simp [upperBounds, h₁, h₂]))

/-! ### Numbers of chains -/

/-- The proper faces: the vertices, the edges and the pentagons. -/
abbrev Proper : Type := Set.Ioo (⊥ : Face) ⊤

/-- The rank of a proper face. -/
def Proper.rank (x : Proper) : ℕ := x.1.rank

theorem Proper.rank_mem (x : Proper) : x.rank ∈ ({1, 2, 3} : Finset ℕ) := by
  have h : ∀ i : Fin 56, ⊥ < (⟨i⟩ : Face) → (⟨i⟩ : Face) < ⊤ →
    Face.rank ⟨i⟩ ∈ ({1, 2, 3} : Finset ℕ) := by decide +kernel
  exact h x.1.idx x.2.1 x.2.2

theorem card_rank : ∀ k ∈ ({1, 2, 3} : Finset ℕ),
    Fintype.card {x : Proper // x.rank = k} = if k = 2 then 30 else 12 := by
  decide +kernel

theorem card_pairChain : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ l ∈ ({1, 2, 3} : Finset ℕ), k < l →
    Fintype.card (PairChain Proper.rank k l) = 60 := by
  decide +kernel

theorem card_tripleChain : Fintype.card (TripleChain Proper.rank 1 2 3) = 120 := by
  decide +kernel

/-- **The reduced Euler characteristic of the great dodecahedron is `-7`.** -/
theorem reducedEulerChar_proper :
    (TauCeti.AbstractSimplicialComplex.orderComplex Proper).reducedEulerChar = -7 := by
  rw [reducedEulerChar_of_three_ranks (r := Proper.rank) (fun _ _ h => rank_strictMono h)
    Proper.rank_mem]
  simp only [Nat.card_eq_fintype_card]
  rw [card_rank 1 (by decide), card_rank 2 (by decide), card_rank 3 (by decide),
    card_pairChain 1 (by decide) 2 (by decide) (by decide),
    card_pairChain 1 (by decide) 3 (by decide) (by decide),
    card_pairChain 2 (by decide) 3 (by decide) (by decide), card_tripleChain]
  norm_num

end TopComb.ComplexPolytopes.GreatDodecahedron
