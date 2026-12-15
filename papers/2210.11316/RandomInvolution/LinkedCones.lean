module

public import RandomInvolution.ZHomology
public import RandomInvolution.Theorem17Singular
public import TopComb.Simplicial.Homology.BlockJoin
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

/-!
# Two cones over cross-polytope boundaries with adjacent apexes

For `d ≥ 0` the graph `P_d = linkedCones d` on `Fin (4d + 6)` consists of two cones: the vertex
`c = 0` joined to the graph `O` on `1, …, 2d + 2` with all pairs except `{2i + 1, 2i + 2}`
(`i ≤ d`), whose clique complex is the boundary of the `(d + 1)`-dimensional cross-polytope, and
likewise `c' = 2d + 3` joined to `O'` on `2d + 4, …, 4d + 5`; the two apexes `c`, `c'` are
adjacent, and there are no other edges.

With `o = (b₁ − a₁) ⋆ ⋯ ⋆ (b_{d+1} − a_{d+1})`, `w = c ⋆ o` and likewise `o'`, `w'`, the chain
`o ⋆ w' + (-1)^d w ⋆ o'` is a cycle of `Z̃(P_d)` (cone 1 on the plus side, cone 2 on the minus
side) and of `Z(P_d)` with `2d + 3` vertices. Its coefficient at the face
`F = {c, a₁, …, a_{d+1}}⁺ ∪ {a'₁, …, a'_{d+1}}⁻` is `±1`, and `F` lies in no larger face, so the
cycle is not a boundary.

* `linkedCones d`, `lcPlus d`, `lcMinus d`: the graph `P_d` and the two sides of `F`;
* `GoodCopy G d e`: the order embedding `e` maps `P_d` onto an induced subgraph of `G`, and no
  vertex outside its image is adjacent to all of `c, a₁, …, a_{d+1}` or to all of
  `a'₁, …, a'_{d+1}`;
* `not_hZero_of_goodCopy`: then `H̃_{2d+2}(Z̃(G); R) ≠ 0` and `H̃_{2d+2}(Z(G); R) ≠ 0` for every
  nonzero commutative ring `R`;
* `linkedCones_collapsesTo`: the clique complex `P̄_d` of `P_d` collapses to a point;
* `theorem_26_example`: `P̄_d` collapses to a point, and `H̃_{2d+2}(Z̃(P_d); ℤ) ≠ 0` and
  `H̃_{2d+2}(Z(P_d); ℤ) ≠ 0`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open Finset Finsupp TopComb TopComb.SetChain

namespace RandomInvolution

/-! ### The graph `P_d` -/

/-- `x` and `y` are an antipodal pair `{2i + 1, 2i + 2}` of the first cross-polytope or
`{2d + 4 + 2i, 2d + 5 + 2i}` of the second. -/
def lcPair (d x y : ℕ) : Prop :=
  (x < 2 * d + 3 ∧ y < 2 * d + 3 ∧ x ≠ 0 ∧ y ≠ 0 ∧ (x + 1) / 2 = (y + 1) / 2) ∨
    (2 * d + 3 < x ∧ 2 * d + 3 < y ∧ (x - (2 * d + 3) + 1) / 2 = (y - (2 * d + 3) + 1) / 2)

/-- The adjacency of `P_d` on the natural numbers below `4d + 6`: two distinct vertices of the
same cone that are not an antipodal pair, and the two apexes `0` and `2d + 3`. -/
def lcRel (d x y : ℕ) : Prop :=
  x ≠ y ∧ (((x < 2 * d + 3 ↔ y < 2 * d + 3) ∧ ¬ lcPair d x y) ∨
    (x = 0 ∧ y = 2 * d + 3) ∨ (x = 2 * d + 3 ∧ y = 0))

/-- **The graph `P_d`**: two cones over the boundaries of `(d + 1)`-dimensional cross-polytopes,
with apexes `0` and `2d + 3` joined by an edge. -/
def linkedCones (d : ℕ) : SimpleGraph (Fin (4 * d + 6)) where
  Adj u v := lcRel d u v
  symm := ⟨fun u v h => by unfold lcRel lcPair at *; omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem linkedCones_adj {d : ℕ} {u v : Fin (4 * d + 6)} :
    (linkedCones d).Adj u v ↔ lcRel d u v := Iff.rfl

/-- The pairs `(aᵢ, bᵢ) = (2i + 1, 2i + 2)` of the first cross-polytope. -/
def pairsA (d : ℕ) : List (Fin (4 * d + 6) × Fin (4 * d + 6)) :=
  (List.finRange (d + 1)).map fun i : Fin (d + 1) =>
    (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩, ⟨2 * (i : ℕ) + 2, by have := i.isLt; omega⟩)

/-- The pairs `(a'ᵢ, b'ᵢ) = (2d + 4 + 2i, 2d + 5 + 2i)` of the second cross-polytope. -/
def pairsB (d : ℕ) : List (Fin (4 * d + 6) × Fin (4 * d + 6)) :=
  (List.finRange (d + 1)).map fun i : Fin (d + 1) =>
    (⟨2 * d + 4 + 2 * (i : ℕ), by have := i.isLt; omega⟩,
      ⟨2 * d + 5 + 2 * (i : ℕ), by have := i.isLt; omega⟩)

theorem mem_pairsA {d : ℕ} {p : Fin (4 * d + 6) × Fin (4 * d + 6)} :
    p ∈ pairsA d ↔ ∃ i < d + 1, (p.1 : ℕ) = 2 * i + 1 ∧ (p.2 : ℕ) = 2 * i + 2 := by
  simp only [pairsA, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl, rfl⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, hi⟩, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩

theorem mem_pairsB {d : ℕ} {p : Fin (4 * d + 6) × Fin (4 * d + 6)} :
    p ∈ pairsB d ↔ ∃ i < d + 1, (p.1 : ℕ) = 2 * d + 4 + 2 * i ∧ (p.2 : ℕ) = 2 * d + 5 + 2 * i := by
  simp only [pairsB, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl, rfl⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, hi⟩, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩

theorem pairsSorted_pairsA (d : ℕ) : PairsSorted (pairsA d) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, -, h1, h2⟩ := mem_pairsA.1 hp
    rw [Fin.lt_def, h1, h2]; omega
  · rw [pairsA, List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun {i j} h => by
      rw [Fin.lt_def] at h ⊢; simp only; omega

theorem pairsSorted_pairsB (d : ℕ) : PairsSorted (pairsB d) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, -, h1, h2⟩ := mem_pairsB.1 hp
    rw [Fin.lt_def, h1, h2]; omega
  · rw [pairsB, List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun {i j} h => by
      rw [Fin.lt_def] at h ⊢; simp only; omega

theorem mem_pairVerts_pairsA {d : ℕ} {v : Fin (4 * d + 6)} (h : v ∈ pairVerts (pairsA d)) :
    1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 * d + 2 := by
  obtain ⟨p, hp, hv⟩ := mem_pairVerts.1 h
  obtain ⟨i, hi, h1, h2⟩ := mem_pairsA.1 hp
  rcases hv with rfl | rfl <;> omega

theorem mem_pairVerts_pairsB {d : ℕ} {v : Fin (4 * d + 6)} (h : v ∈ pairVerts (pairsB d)) :
    2 * d + 4 ≤ (v : ℕ) := by
  obtain ⟨p, hp, hv⟩ := mem_pairVerts.1 h
  obtain ⟨i, hi, h1, h2⟩ := mem_pairsB.1 hp
  rcases hv with rfl | rfl <;> omega

/-- The apex `c = 0` of the first cone. -/
def apexA (d : ℕ) : Fin (4 * d + 6) := ⟨0, by omega⟩

/-- The apex `c' = 2d + 3` of the second cone. -/
def apexB (d : ℕ) : Fin (4 * d + 6) := ⟨2 * d + 3, by omega⟩

/-- The plus side `{c, a₁, …, a_{d+1}}` of the maximal face `F`. -/
def lcPlus (d : ℕ) : Finset (Fin (4 * d + 6)) := insert (apexA d) ((pairsA d).map Prod.fst).toFinset

/-- The minus side `{a'₁, …, a'_{d+1}}` of the maximal face `F`. -/
def lcMinus (d : ℕ) : Finset (Fin (4 * d + 6)) := ((pairsB d).map Prod.fst).toFinset

theorem mem_lcPlus {d : ℕ} {v : Fin (4 * d + 6)} :
    v ∈ lcPlus d ↔ (v : ℕ) = 0 ∨ ((v : ℕ) < 2 * d + 3 ∧ (v : ℕ) % 2 = 1) := by
  simp only [lcPlus, mem_insert, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨i, hi, h1, -⟩ := mem_pairsA.1 hp
      omega
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · refine Or.inr ⟨(⟨2 * ((v - 1) / 2) + 1, by omega⟩, ⟨2 * ((v - 1) / 2) + 2, by omega⟩),
        mem_pairsA.2 ⟨(v - 1) / 2, by omega, rfl, rfl⟩, Fin.ext ?_⟩
      simp only; omega

theorem mem_lcMinus {d : ℕ} {v : Fin (4 * d + 6)} :
    v ∈ lcMinus d ↔ 2 * d + 4 ≤ (v : ℕ) ∧ ((v : ℕ) - (2 * d + 4)) % 2 = 0 := by
  simp only [lcMinus, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, h1, -⟩ := mem_pairsB.1 hp
    omega
  · rintro h
    refine ⟨(⟨2 * d + 4 + 2 * ((v - (2 * d + 4)) / 2), by omega⟩,
      ⟨2 * d + 5 + 2 * ((v - (2 * d + 4)) / 2), by omega⟩),
      mem_pairsB.2 ⟨(v - (2 * d + 4)) / 2, by omega, rfl, rfl⟩, Fin.ext ?_⟩
    simp only; omega

/-! ### The cycle -/

variable (R : Type*) [CommRing R]

/-- The cycle `o ⋆ w' + (-1)^d w ⋆ o'` of `Z̃(P_d)` and `Z(P_d)`, where `o`, `o'` are the
cross-polytope cycles and `w = c ⋆ o`, `w' = c' ⋆ o'` the cones over them. -/
def lcCycle (d : ℕ) : Finset (Fin (4 * d + 6)) →₀ R :=
  bjoin R (crossChain R (pairsA d)) (bjoin R (single {apexB d} 1) (crossChain R (pairsB d))) +
    (-1 : R) ^ d •
      bjoin R (bjoin R (single {apexA d} 1) (crossChain R (pairsA d))) (crossChain R (pairsB d))

variable {R}

/-- The faces of the cone `c ⋆ o`. -/
theorem cone_ne_zero {d : ℕ} {l : List (Fin (4 * d + 6) × Fin (4 * d + 6))}
    {a : Fin (4 * d + 6)} {s : Finset (Fin (4 * d + 6))}
    (h : bjoin R (single {a} 1) (crossChain R l) s ≠ 0) :
    ∃ t, crossChain R l t ≠ 0 ∧ s = insert a t := by
  obtain ⟨s₀, t, h₀, ht, rfl⟩ := exists_of_bjoin_ne_zero R h
  rw [single_apply] at h₀
  split_ifs at h₀ with hs
  · exact ⟨t, ht, by rw [← hs, singleton_union]⟩
  · exact absurd rfl h₀

theorem bd_cone {d : ℕ} {l : List (Fin (4 * d + 6) × Fin (4 * d + 6))} (hl : PairsSorted l)
    {a : Fin (4 * d + 6)} (ha : ∀ v ∈ pairVerts l, a < v) :
    bd R (bjoin R (single {a} 1) (crossChain R l)) = crossChain R l := by
  rw [bd_bjoin R (m := 1), bd_single_singleton, bjoin_empty_left, bd_crossChain hl, map_zero,
    smul_zero, add_zero]
  · intro s hs
    rw [single_apply] at hs
    split_ifs at hs with h
    · rw [← h, card_singleton]
    · exact absurd rfl hs
  · intro s t hs ht x hx y hy
    rw [single_apply] at hs
    split_ifs at hs with h
    · rw [← h, mem_singleton] at hx
      subst hx
      exact ha y ((crossChain_ne_zero hl ht).1 hy)
    · exact absurd rfl hs

theorem adj_cross {d : ℕ} {x y : Fin (4 * d + 6)} (hx : (x : ℕ) < 2 * d + 3)
    (hy : 2 * d + 3 ≤ (y : ℕ)) : (linkedCones d).Adj x y ↔ (x : ℕ) = 0 ∧ (y : ℕ) = 2 * d + 3 := by
  rw [linkedCones_adj]; unfold lcRel lcPair; omega

/-- The faces of `c ⋆ o` are cliques of `P_d` in the first cone. -/
theorem isClique_of_crossChain_A {d : ℕ} {s : Finset (Fin (4 * d + 6))}
    (h : crossChain R (pairsA d) s ≠ 0) :
    (∀ v ∈ s, 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 * d + 2) ∧
      (linkedCones d).IsClique ((insert (apexA d) s : Finset _) : Set (Fin (4 * d + 6))) := by
  obtain ⟨hV, -, hp⟩ := crossChain_ne_zero (pairsSorted_pairsA d) h
  have hs : ∀ v ∈ s, 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 * d + 2 := fun v hv => mem_pairVerts_pairsA (hV hv)
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy
  rw [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  rw [linkedCones_adj]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · have := hs y hy; simp only [apexA]; unfold lcRel lcPair; omega
  · have := hs x hx; simp only [apexA]; unfold lcRel lcPair; omega
  · have h1 := hs x hx
    have h2 := hs y hy
    refine ⟨hxy', Or.inl ⟨by omega, fun hpair => ?_⟩⟩
    have hq : (x + 1 : ℕ) / 2 = (y + 1) / 2 := by unfold lcPair at hpair; omega
    set i := ((x : ℕ) + 1) / 2 - 1
    have hpA : ((⟨2 * i + 1, by omega⟩, ⟨2 * i + 2, by omega⟩) : Fin (4 * d + 6) × Fin (4 * d + 6))
        ∈ pairsA d := mem_pairsA.2 ⟨i, by omega, rfl, rfl⟩
    have := hp _ hpA
    rcases (by omega : ((x : ℕ) = 2 * i + 1 ∧ (y : ℕ) = 2 * i + 2) ∨
        ((y : ℕ) = 2 * i + 1 ∧ (x : ℕ) = 2 * i + 2)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact this (by convert hx using 1; exact Fin.ext e1.symm)
        (by convert hy using 1; exact Fin.ext e2.symm)
    · exact this (by convert hy using 1; exact Fin.ext e1.symm)
        (by convert hx using 1; exact Fin.ext e2.symm)

/-- The faces of `c' ⋆ o'` are cliques of `P_d` in the second cone. -/
theorem isClique_of_crossChain_B {d : ℕ} {s : Finset (Fin (4 * d + 6))}
    (h : crossChain R (pairsB d) s ≠ 0) :
    (∀ v ∈ s, 2 * d + 4 ≤ (v : ℕ)) ∧
      (linkedCones d).IsClique ((insert (apexB d) s : Finset _) : Set (Fin (4 * d + 6))) := by
  obtain ⟨hV, -, hp⟩ := crossChain_ne_zero (pairsSorted_pairsB d) h
  have hs : ∀ v ∈ s, 2 * d + 4 ≤ (v : ℕ) := fun v hv => mem_pairVerts_pairsB (hV hv)
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy
  rw [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  have hxl := x.isLt
  have hyl := y.isLt
  rw [linkedCones_adj]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · have := hs y hy; simp only [apexB] at hxy' ⊢; unfold lcRel lcPair; omega
  · have := hs x hx; simp only [apexB] at hxy' ⊢; unfold lcRel lcPair; omega
  · have h1 := hs x hx
    have h2 := hs y hy
    refine ⟨hxy', Or.inl ⟨by omega, fun hpair => ?_⟩⟩
    have hq : ((x : ℕ) - (2 * d + 3) + 1) / 2 = ((y : ℕ) - (2 * d + 3) + 1) / 2 := by
      unfold lcPair at hpair; omega
    set i := ((x : ℕ) - (2 * d + 4)) / 2
    have hpB : ((⟨2 * d + 4 + 2 * i, by omega⟩, ⟨2 * d + 5 + 2 * i, by omega⟩) :
        Fin (4 * d + 6) × Fin (4 * d + 6)) ∈ pairsB d := mem_pairsB.2 ⟨i, by omega, rfl, rfl⟩
    have := hp _ hpB
    rcases (by omega : ((x : ℕ) = 2 * d + 4 + 2 * i ∧ (y : ℕ) = 2 * d + 5 + 2 * i) ∨
        ((y : ℕ) = 2 * d + 4 + 2 * i ∧ (x : ℕ) = 2 * d + 5 + 2 * i)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact this (by convert hx using 1; exact Fin.ext e1.symm)
        (by convert hy using 1; exact Fin.ext e2.symm)
    · exact this (by convert hy using 1; exact Fin.ext e1.symm)
        (by convert hx using 1; exact Fin.ext e2.symm)

theorem filter_union_cone {d : ℕ} {s t : Finset (Fin (4 * d + 6))}
    (hs : ∀ v ∈ s, (v : ℕ) < 2 * d + 3) (ht : ∀ v ∈ t, 2 * d + 3 ≤ (v : ℕ)) :
    ((s ∪ t).filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3) = s ∧
      ((s ∪ t).filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)) = t := by
  constructor <;> ext v <;> simp only [mem_filter, mem_union] <;> constructor
  · rintro ⟨hv | hv, h⟩
    · exact hv
    · exact absurd (ht v hv) (by omega)
  · exact fun hv => ⟨Or.inl hv, hs v hv⟩
  · rintro ⟨hv | hv, h⟩
    · exact absurd (hs v hv) (by omega)
    · exact hv
  · exact fun hv => ⟨Or.inr hv, ht v hv⟩

/-- The faces of the cycle: a set of `2d + 3` vertices whose part in the first cone and whose part
in the second cone are cliques without edges between them. -/
theorem lcCycle_ne_zero {d : ℕ} {u : Finset (Fin (4 * d + 6))} (h : lcCycle R d u ≠ 0) :
    u.card = 2 * d + 3 ∧
      IsSplitFace (linkedCones d) (u.filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3)
        (u.filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)) := by
  have hA : ∀ v ∈ pairVerts (pairsA d), apexA d < v := fun v hv => by
    rw [Fin.lt_def]; exact (mem_pairVerts_pairsA hv).1
  have hB : ∀ v ∈ pairVerts (pairsB d), apexB d < v := fun v hv => by
    rw [Fin.lt_def]; have := mem_pairVerts_pairsB hv; simp only [apexB]; omega
  rw [lcCycle, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  -- one of the two joins is nonzero at `u`
  have key : ∀ s t : Finset (Fin (4 * d + 6)), (∀ v ∈ s, (v : ℕ) < 2 * d + 3) →
      (∀ v ∈ t, 2 * d + 3 ≤ (v : ℕ)) →
      Disjoint s t → s.card + t.card = 2 * d + 3 →
      (linkedCones d).IsClique (s : Set (Fin (4 * d + 6))) →
      (linkedCones d).IsClique (t : Set (Fin (4 * d + 6))) →
      (∀ x ∈ s, ∀ y ∈ t, ¬ ((x : ℕ) = 0 ∧ (y : ℕ) = 2 * d + 3)) → u = s ∪ t →
      u.card = 2 * d + 3 ∧
        IsSplitFace (linkedCones d) (u.filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3)
          (u.filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)) := by
    rintro s t hs ht hd hc hsc htc hst rfl
    rw [card_union_of_disjoint hd, (filter_union_cone hs ht).1, (filter_union_cone hs ht).2]
    exact ⟨hc, hsc, htc, hd, fun x hx y hy hxy =>
      hst x hx y hy ((adj_cross (hs x hx) (ht y hy)).1 hxy)⟩
  by_cases h1 : bjoin R (crossChain R (pairsA d))
      (bjoin R (single {apexB d} 1) (crossChain R (pairsB d))) u = 0
  · rw [h1, zero_add] at h
    obtain ⟨s, t, hs, ht, rfl⟩ := exists_of_bjoin_ne_zero R (right_ne_zero_of_mul h)
    obtain ⟨s₀, hs₀, rfl⟩ := cone_ne_zero hs
    obtain ⟨hsV, hsC⟩ := isClique_of_crossChain_A hs₀
    obtain ⟨htV, htC⟩ := isClique_of_crossChain_B ht
    have hs₀c := (crossChain_ne_zero (pairsSorted_pairsA d) hs₀).2.1
    have htc := (crossChain_ne_zero (pairsSorted_pairsB d) ht).2.1
    have hc0 : apexA d ∉ s₀ := fun hm => by have := (hsV _ hm).1; simp [apexA] at this
    refine key _ _ (fun v hv => ?_) (fun v hv => by have := htV v hv; omega) ?_ ?_ hsC
      (htC.subset (by simp)) ?_ rfl
    · rw [mem_insert] at hv
      rcases hv with rfl | hv
      · simp [apexA]
      · have := hsV v hv; omega
    · rw [disjoint_left]
      intro v hv hvt
      have := htV v hvt
      rw [mem_insert] at hv
      rcases hv with rfl | hv
      · simp [apexA] at this
      · have := hsV v hv; omega
    · rw [card_insert_of_notMem hc0, hs₀c, htc, pairsA, pairsB, List.length_map,
        List.length_finRange, List.length_map, List.length_finRange]; ring
    · intro x _ y hy hxy
      have := htV y hy; omega
  · obtain ⟨s, t, hs, ht, rfl⟩ := exists_of_bjoin_ne_zero R h1
    obtain ⟨t₀, ht₀, rfl⟩ := cone_ne_zero ht
    obtain ⟨hsV, hsC⟩ := isClique_of_crossChain_A hs
    obtain ⟨htV, htC⟩ := isClique_of_crossChain_B ht₀
    have hsc := (crossChain_ne_zero (pairsSorted_pairsA d) hs).2.1
    have ht₀c := (crossChain_ne_zero (pairsSorted_pairsB d) ht₀).2.1
    have hc0 : apexB d ∉ t₀ := fun hm => by have := htV _ hm; simp [apexB] at this
    refine key _ _ (fun v hv => by have := hsV v hv; omega) (fun v hv => ?_) ?_ ?_
      (hsC.subset (by simp)) htC ?_ rfl
    · rw [mem_insert] at hv
      rcases hv with rfl | hv
      · simp [apexB]
      · have := htV v hv; omega
    · rw [disjoint_left]
      intro v hv hvt
      have := hsV v hv
      rw [mem_insert] at hvt
      rcases hvt with rfl | hvt
      · simp [apexB] at this
      · have := htV v hvt; omega
    · rw [card_insert_of_notMem hc0, hsc, ht₀c, pairsA, pairsB, List.length_map,
        List.length_finRange, List.length_map, List.length_finRange]; ring
    · intro x hx y _ hxy
      have := hsV x hx; omega

theorem length_pairsA (d : ℕ) : (pairsA d).length = d + 1 := by simp [pairsA]

theorem length_pairsB (d : ℕ) : (pairsB d).length = d + 1 := by simp [pairsB]

theorem crossChain_A_ne_zero {d : ℕ} {s : Finset (Fin (4 * d + 6))}
    (h : crossChain R (pairsA d) s ≠ 0) :
    s.card = d + 1 ∧ ∀ v ∈ s, 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 * d + 2 :=
  ⟨(crossChain_ne_zero (pairsSorted_pairsA d) h).2.1.trans (length_pairsA d),
    (isClique_of_crossChain_A h).1⟩

theorem crossChain_B_ne_zero {d : ℕ} {s : Finset (Fin (4 * d + 6))}
    (h : crossChain R (pairsB d) s ≠ 0) : s.card = d + 1 ∧ ∀ v ∈ s, 2 * d + 4 ≤ (v : ℕ) :=
  ⟨(crossChain_ne_zero (pairsSorted_pairsB d) h).2.1.trans (length_pairsB d),
    (isClique_of_crossChain_B h).1⟩

theorem apexA_lt {d : ℕ} : ∀ v ∈ pairVerts (pairsA d), apexA d < v := fun v hv => by
  rw [Fin.lt_def]; exact (mem_pairVerts_pairsA hv).1

theorem apexB_lt {d : ℕ} : ∀ v ∈ pairVerts (pairsB d), apexB d < v := fun v hv => by
  rw [Fin.lt_def]; have := mem_pairVerts_pairsB hv; simp only [apexB]; omega

variable (R) in
/-- `o ⋆ w' + (-1)^d w ⋆ o'` is a cycle. -/
theorem bd_lcCycle (d : ℕ) : bd R (lcCycle R d) = 0 := by
  have h1 : bd R (bjoin R (crossChain R (pairsA d))
      (bjoin R (single {apexB d} 1) (crossChain R (pairsB d)))) =
      (-1 : R) ^ (d + 1) • bjoin R (crossChain R (pairsA d)) (crossChain R (pairsB d)) := by
    rw [bd_bjoin R (m := d + 1), bd_crossChain (pairsSorted_pairsA d), map_zero,
      LinearMap.zero_apply, zero_add, bd_cone (pairsSorted_pairsB d) apexB_lt]
    · exact fun s hs => (crossChain_A_ne_zero hs).1
    · intro s t hs ht a ha b hb
      obtain ⟨t₀, ht₀, rfl⟩ := cone_ne_zero ht
      have := (crossChain_A_ne_zero hs).2 a ha
      rw [Fin.lt_def]
      rw [mem_insert] at hb
      rcases hb with rfl | hb
      · simp only [apexB]; omega
      · have := (crossChain_B_ne_zero ht₀).2 b hb; omega
  have h2 : bd R (bjoin R (bjoin R (single {apexA d} 1) (crossChain R (pairsA d)))
      (crossChain R (pairsB d))) =
      bjoin R (crossChain R (pairsA d)) (crossChain R (pairsB d)) := by
    rw [bd_bjoin R (m := d + 2), bd_crossChain (pairsSorted_pairsB d), map_zero, smul_zero,
      add_zero, bd_cone (pairsSorted_pairsA d) apexA_lt]
    · intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := cone_ne_zero hs
      rw [card_insert_of_notMem fun hm => by
        have := ((crossChain_A_ne_zero hs₀).2 _ hm).1; simp [apexA] at this,
        (crossChain_A_ne_zero hs₀).1]
    · intro s t hs ht a ha b hb
      obtain ⟨s₀, hs₀, rfl⟩ := cone_ne_zero hs
      have := (crossChain_B_ne_zero ht).2 b hb
      rw [Fin.lt_def]
      rw [mem_insert] at ha
      rcases ha with rfl | ha
      · simp only [apexA]; omega
      · have := (crossChain_A_ne_zero hs₀).2 a ha; omega
  rw [lcCycle, map_add, map_smul, h1, h2, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

theorem lcPlus_eq (d : ℕ) : lcPlus d = {apexA d} ∪ ((pairsA d).map Prod.fst).toFinset := by
  rw [lcPlus, insert_eq]

variable (R) in
/-- The coefficient of the cycle at `F = {c, a₁, …, a_{d+1}} ∪ {a'₁, …, a'_{d+1}}` is
`(-1)^d`. -/
theorem lcCycle_apply_face (d : ℕ) : lcCycle R d (lcPlus d ∪ lcMinus d) = (-1) ^ d := by
  have hcone : Disjoint {v : Fin (4 * d + 6) | (v : ℕ) < 2 * d + 3}
      {v : Fin (4 * d + 6) | 2 * d + 3 ≤ (v : ℕ)} := by
    rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have hP : ((lcPlus d : Finset _) : Set (Fin (4 * d + 6))) ⊆ {v | (v : ℕ) < 2 * d + 3} := by
    intro v hv; have := mem_lcPlus.1 hv; simp only [Set.mem_ofPred_eq]; omega
  have hM : ((lcMinus d : Finset _) : Set (Fin (4 * d + 6))) ⊆ {v | 2 * d + 3 ≤ (v : ℕ)} := by
    intro v hv; have := mem_lcMinus.1 hv; simp only [Set.mem_ofPred_eq]; omega
  have hoA : ∀ s, crossChain R (pairsA d) s ≠ 0 →
      (s : Set (Fin (4 * d + 6))) ⊆ {v | (v : ℕ) < 2 * d + 3} := fun s hs v hv => by
    have := (crossChain_A_ne_zero hs).2 v hv; simp only [Set.mem_ofPred_eq]; omega
  have hoB : ∀ s, crossChain R (pairsB d) s ≠ 0 →
      (s : Set (Fin (4 * d + 6))) ⊆ {v | 2 * d + 3 ≤ (v : ℕ)} := fun s hs v hv => by
    have := (crossChain_B_ne_zero hs).2 v hv; simp only [Set.mem_ofPred_eq]; omega
  rw [lcCycle, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [bjoin_apply_union R hcone hoA (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := cone_ne_zero ht
      intro v hv
      rw [coe_insert, Set.mem_insert_iff] at hv
      rcases hv with rfl | hv
      · simp [apexB]
      · exact hoB t₀ ht₀ hv) hP hM]
  rw [bjoin_apply_union R hcone (fun s hs => by
      obtain ⟨s₀, hs₀, rfl⟩ := cone_ne_zero hs
      intro v hv
      rw [coe_insert, Set.mem_insert_iff] at hv
      rcases hv with rfl | hv
      · simp [apexA]
      · exact hoA s₀ hs₀ hv) hoB hP hM]
  have h0 : crossChain R (pairsA d) (lcPlus d) = 0 := by
    by_contra h
    have := ((crossChain_A_ne_zero h).2 (apexA d) (mem_insert_self _ _)).1
    simp [apexA] at this
  have hdA : Disjoint ({apexA d} : Set (Fin (4 * d + 6))) (pairVerts (pairsA d) : Set _) := by
    rw [Set.disjoint_singleton_left]
    exact fun h => lt_irrefl _ (apexA_lt _ h)
  have hw : bjoin R (single {apexA d} 1) (crossChain R (pairsA d)) (lcPlus d) =
      (-1) ^ (d + 1) := by
    rw [lcPlus_eq, bjoin_apply_union R hdA (fun s hs => by
        rw [single_apply] at hs
        split_ifs at hs with h
        · rw [← h]; simp
        · exact absurd rfl hs)
      (fun t ht => by exact_mod_cast (crossChain_ne_zero (pairsSorted_pairsA d) ht).1)
      (by simp) (fun v hv => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_coe.1 hv))
        exact mem_coe.2 (mem_pairVerts.2 ⟨p, hp, Or.inl rfl⟩)),
      crossChain_apply_fst (pairsSorted_pairsA d), length_pairsA, single_eq_same, one_mul]
  rw [h0, zero_mul, zero_add, hw, lcMinus, crossChain_apply_fst (pairsSorted_pairsB d),
    length_pairsB, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-! ### The maximal face -/

theorem lcPlus_disjoint_lcMinus (d : ℕ) : Disjoint (lcPlus d) (lcMinus d) := by
  rw [disjoint_left]
  intro v h1 h2
  have := mem_lcPlus.1 h1
  have := mem_lcMinus.1 h2
  omega

/-- A vertex outside `F⁺ = {c, a₁, …, a_{d+1}}` is not adjacent to some vertex of `F⁺`, or lies
in or is adjacent to `F⁻ = {a'₁, …, a'_{d+1}}`. -/
theorem lcPlus_max {d : ℕ} {i : Fin (4 * d + 6)} (hi : i ∉ lcPlus d) :
    (∃ j ∈ lcPlus d, i ≠ j ∧ ¬ (linkedCones d).Adj i j) ∨
      ∃ j ∈ lcMinus d, i = j ∨ (linkedCones d).Adj i j := by
  rw [mem_lcPlus] at hi
  have hil := i.isLt
  by_cases h1 : (i : ℕ) < 2 * d + 3
  · -- `i = bₖ`: not adjacent to `aₖ = i - 1`
    refine Or.inl ⟨⟨(i : ℕ) - 1, by omega⟩, mem_lcPlus.2 (by simp only; omega), fun h => ?_, ?_⟩
    · rw [Fin.ext_iff] at h; simp only at h; omega
    · rw [linkedCones_adj]; unfold lcRel lcPair; simp only; omega
  · by_cases h2 : (i : ℕ) = 2 * d + 3
    · -- `i = c'`: adjacent to `a'₁`
      refine Or.inr ⟨⟨2 * d + 4, by omega⟩, mem_lcMinus.2 (by simp only; omega), Or.inr ?_⟩
      rw [linkedCones_adj]; unfold lcRel lcPair; simp only; omega
    · by_cases h3 : ((i : ℕ) - (2 * d + 4)) % 2 = 0
      · exact Or.inr ⟨i, mem_lcMinus.2 (by omega), Or.inl rfl⟩
      · -- `i = b'ₖ`: not adjacent to `c`
        refine Or.inl ⟨apexA d, mem_insert_self _ _, fun h => ?_, ?_⟩
        · rw [Fin.ext_iff] at h; simp only [apexA] at h; omega
        · rw [linkedCones_adj]; unfold lcRel lcPair; simp only [apexA]; omega

/-- A vertex outside `F⁻` is not adjacent to some vertex of `F⁻`, or lies in or is adjacent to
`F⁺`. -/
theorem lcMinus_max {d : ℕ} {i : Fin (4 * d + 6)} (hi : i ∉ lcMinus d) :
    (∃ j ∈ lcMinus d, i ≠ j ∧ ¬ (linkedCones d).Adj i j) ∨
      ∃ j ∈ lcPlus d, i = j ∨ (linkedCones d).Adj i j := by
  rw [mem_lcMinus] at hi
  have hil := i.isLt
  by_cases h1 : (i : ℕ) < 2 * d + 3
  · by_cases h2 : (i : ℕ) = 0 ∨ (i : ℕ) % 2 = 1
    · exact Or.inr ⟨i, mem_lcPlus.2 (by omega), Or.inl rfl⟩
    · -- `i = bₖ`: adjacent to `c`
      refine Or.inr ⟨apexA d, mem_insert_self _ _, Or.inr ?_⟩
      rw [linkedCones_adj]; unfold lcRel lcPair; simp only [apexA]; omega
  · by_cases h2 : (i : ℕ) = 2 * d + 3
    · -- `i = c'`: adjacent to `c`
      refine Or.inr ⟨apexA d, mem_insert_self _ _, Or.inr ?_⟩
      rw [linkedCones_adj]; unfold lcRel lcPair; simp only [apexA, and_true]; omega
    · -- `i = b'ₖ`: not adjacent to `a'ₖ = i - 1`
      refine Or.inl ⟨⟨(i : ℕ) - 1, by omega⟩, mem_lcMinus.2 (by simp only; omega), fun h => ?_, ?_⟩
      · rw [Fin.ext_iff] at h; simp only at h; omega
      · rw [linkedCones_adj]; unfold lcRel lcPair; simp only; omega

/-! ### Copies of `P_d` in a graph -/

variable {V : Type} [LinearOrder V]

/-- **A good copy of `P_d`** in `G`: the order embedding `e` maps `P_d` onto an induced subgraph
of `G`, and no vertex outside the image of `e` is adjacent to all of `c, a₁, …, a_{d+1}`
(`lcPlus d`) or to all of `a'₁, …, a'_{d+1}` (`lcMinus d`). -/
def GoodCopy (G : SimpleGraph V) (d : ℕ) (e : Fin (4 * d + 6) ↪o V) : Prop :=
  (∀ i j, G.Adj (e i) (e j) ↔ (linkedCones d).Adj i j) ∧
    ∀ u, u ∉ Set.range e → (∃ i ∈ lcPlus d, ¬ G.Adj u (e i)) ∧ ∃ i ∈ lcMinus d, ¬ G.Adj u (e i)

/-- The plus side of `F` cannot be enlarged in `G`. -/
theorem GoodCopy.plus_max {G : SimpleGraph V} {d : ℕ} {e : Fin (4 * d + 6) ↪o V}
    (h : GoodCopy G d e) {u : V} (hu : u ∉ (lcPlus d).map e.toEmbedding) :
    ¬ IsSplitFace G (insert u ((lcPlus d).map e.toEmbedding)) ((lcMinus d).map e.toEmbedding) := by
  rintro ⟨hP, -, hd, hn⟩
  by_cases hr : u ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hr
    have hi : i ∉ lcPlus d := fun h' => hu (mem_map_of_mem _ h')
    rcases lcPlus_max hi with ⟨j, hj, hij, hn'⟩ | ⟨j, hj, rfl | hadj⟩
    · exact hn' ((h.1 i j).1 (hP (by simp) (by simp [hj]) fun h' => hij (e.injective h')))
    · exact disjoint_left.1 hd (mem_insert_self _ _) (mem_map_of_mem _ hj)
    · exact hn _ (mem_insert_self _ _) _ (mem_map_of_mem _ hj) ((h.1 i j).2 hadj)
  · obtain ⟨i, hi, hn'⟩ := (h.2 u hr).1
    exact hn' (hP (by simp) (by simp [hi]) fun h' => hr ⟨i, h'.symm⟩)

/-- The minus side of `F` cannot be enlarged in `G`. -/
theorem GoodCopy.minus_max {G : SimpleGraph V} {d : ℕ} {e : Fin (4 * d + 6) ↪o V}
    (h : GoodCopy G d e) {u : V} (hu : u ∉ (lcMinus d).map e.toEmbedding) :
    ¬ IsSplitFace G ((lcPlus d).map e.toEmbedding) (insert u ((lcMinus d).map e.toEmbedding)) := by
  intro hf
  obtain ⟨hM, -, hd, hn⟩ := hf.symm
  by_cases hr : u ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hr
    have hi : i ∉ lcMinus d := fun h' => hu (mem_map_of_mem _ h')
    rcases lcMinus_max hi with ⟨j, hj, hij, hn'⟩ | ⟨j, hj, rfl | hadj⟩
    · exact hn' ((h.1 i j).1 (hM (by simp) (by simp [hj]) fun h' => hij (e.injective h')))
    · exact disjoint_left.1 hd (mem_insert_self _ _) (mem_map_of_mem _ hj)
    · exact hn _ (mem_insert_self _ _) _ (mem_map_of_mem _ hj) ((h.1 i j).2 hadj)
  · obtain ⟨i, hi, hn'⟩ := (h.2 u hr).2
    exact hn' (hM (by simp) (by simp [hi]) fun h' => hr ⟨i, h'.symm⟩)

/-- The signed copy of `e`: the first cone on the plus vertices, the second on the minus
vertices. -/
def lcSign (d : ℕ) (e : Fin (4 * d + 6) ↪o V) : Fin (4 * d + 6) ↪o V ⊕ₗ V :=
  OrderEmbedding.ofStrictMono (fun i => if (i : ℕ) < 2 * d + 3 then ip (e i) else im (e i))
    (by
      intro i j hij
      have := Fin.lt_def.1 hij
      simp only
      split_ifs with h1 h2 h2
      · exact ip_lt_ip.2 (e.lt_iff_lt.2 hij)
      · exact ip_lt_im _ _
      · omega
      · exact im_lt_im.2 (e.lt_iff_lt.2 hij))

theorem map_lcSign (d : ℕ) (e : Fin (4 * d + 6) ↪o V) (u : Finset (Fin (4 * d + 6))) :
    u.map (lcSign d e).toEmbedding =
      jf ((u.filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3).map e.toEmbedding)
        ((u.filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)).map e.toEmbedding) := by
  ext x
  rcases lex_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp only [ip_mem_jf, mem_map, mem_filter, RelEmbedding.coe_toEmbedding, lcSign,
      OrderEmbedding.coe_ofStrictMono]
    constructor
    · rintro ⟨i, hi, h⟩
      split_ifs at h with h1
      · exact ⟨i, ⟨hi, h1⟩, ip_injective h⟩
      · exact absurd h (im_ne_ip _ _)
    · rintro ⟨i, ⟨hi, h1⟩, rfl⟩
      exact ⟨i, hi, by simp only [h1, ↓reduceIte]⟩
  · simp only [im_mem_jf, mem_map, mem_filter, RelEmbedding.coe_toEmbedding, lcSign,
      OrderEmbedding.coe_ofStrictMono]
    constructor
    · rintro ⟨i, hi, h⟩
      split_ifs at h with h1
      · exact absurd h (ip_ne_im _ _)
      · exact ⟨i, ⟨hi, by omega⟩, im_injective h⟩
    · rintro ⟨i, ⟨hi, h1⟩, rfl⟩
      have h1' : ¬ (i : ℕ) < 2 * d + 3 := by omega
      exact ⟨i, hi, by simp only [h1', ↓reduceIte]⟩

theorem filter_lcFace (d : ℕ) :
    ((lcPlus d ∪ lcMinus d).filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3) = lcPlus d ∧
      ((lcPlus d ∪ lcMinus d).filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)) =
        lcMinus d :=
  filter_union_cone (fun v hv => by have := mem_lcPlus.1 hv; omega)
    (fun v hv => by have := mem_lcMinus.1 hv; omega)

variable [Fintype V]

/-- **A good copy of `P_d` gives a nonzero class.** If `G` contains a good copy of `P_d`, then
`H̃_{2d+2}(Z̃(G); R) ≠ 0` and `H̃_{2d+2}(Z(G); R) ≠ 0` for every nonzero commutative ring `R`:
the cycle `o ⋆ w' + (-1)^d w ⋆ o'` has coefficient `±1` at the face `F`, which lies in no larger
face. -/
theorem not_hZero_of_goodCopy {G : SimpleGraph V} {d : ℕ} {e : Fin (4 * d + 6) ↪o V}
    (h : GoodCopy G d e) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ SetChain.HZero R (ztFaces G) (2 * d + 2) ∧ ¬ SetChain.HZero R (zFaces G) (2 * d + 2) := by
  set P := (lcPlus d).map e.toEmbedding
  set M := (lcMinus d).map e.toEmbedding
  have hF : lcCycle R d (lcPlus d ∪ lcMinus d) ≠ 0 := by
    rw [lcCycle_apply_face]; exact (isUnit_neg_one.pow d).ne_zero
  -- the faces of the cycle are faces of `Z̃(G)` and of `Z(G)`
  have hface : ∀ u, lcCycle R d u ≠ 0 → u.card = 2 * d + 3 ∧
      IsSplitFace G ((u.filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3).map e.toEmbedding)
        ((u.filter fun v : Fin (4 * d + 6) => 2 * d + 3 ≤ (v : ℕ)).map e.toEmbedding) := by
    intro u hu
    obtain ⟨hc, hs⟩ := lcCycle_ne_zero hu
    exact ⟨hc, hs.map h.1⟩
  have hPM : IsSplitFace G P M := by
    have := (hface _ hF).2
    rwa [(filter_lcFace d).1, (filter_lcFace d).2] at this
  constructor
  · -- `Z̃(G)`
    rw [← zt_eq_ztFaces]
    refine not_hZero_of_maximal (z := cmap R (lcSign d e) (lcCycle R d))
      (F := (lcPlus d ∪ lcMinus d).map (lcSign d e).toEmbedding) ?_ ?_ ?_ ?_
    · rw [supp_iff]
      intro u' hu'
      obtain ⟨u, hu, rfl⟩ := exists_of_cmap_ne_zero hu'
      obtain ⟨hc, hs⟩ := hface u hu
      refine ⟨?_, by rw [card_map, hc]⟩
      rw [map_lcSign, jf_mem_zt]
      exact hs
    · rw [bd_cmap, bd_lcCycle, map_zero]
    · rwa [cmap_apply_map]
    · intro v hv
      rw [map_lcSign, (filter_lcFace d).1, (filter_lcFace d).2] at hv ⊢
      rcases lex_cases v with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [insert_ip_jf, jf_mem_zt]
        exact h.plus_max fun ha => hv (ip_mem_jf.2 ha)
      · rw [insert_im_jf, jf_mem_zt]
        exact h.minus_max fun ha => hv (im_mem_jf.2 ha)
  · -- `Z(G)`
    refine not_hZero_of_maximal (z := cmap R e (lcCycle R d))
      (F := (lcPlus d ∪ lcMinus d).map e.toEmbedding) ?_ ?_ ?_ ?_
    · rw [supp_iff]
      intro u' hu'
      obtain ⟨u, hu, rfl⟩ := exists_of_cmap_ne_zero hu'
      obtain ⟨hc, hs⟩ := hface u hu
      refine ⟨?_, by rw [card_map, hc]⟩
      convert mem_zFaces_of_isSplitFace hs using 1
      ext v
      simp only [mem_map, mem_union, mem_filter, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases h' : (i : ℕ) < 2 * d + 3
        · exact Or.inl ⟨i, ⟨hi, h'⟩, rfl⟩
        · exact Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩
      · rintro (⟨i, ⟨hi, -⟩, rfl⟩ | ⟨i, ⟨hi, -⟩, rfl⟩) <;> exact ⟨i, hi, rfl⟩
    · rw [bd_cmap, bd_lcCycle, map_zero]
    · rwa [cmap_apply_map]
    · intro v hv
      have hvP : v ∉ P := fun h' => hv (by rw [map_union]; exact mem_union_left _ h')
      have hvM : v ∉ M := fun h' => hv (by rw [map_union]; exact mem_union_right _ h')
      convert insert_notMem_zFaces hPM (v := v)
        (by convert h.plus_max hvP using 2; ext x; simp [P])
        (by convert h.minus_max hvM using 2; ext x; simp [M]) using 2
      ext x
      simp only [mem_insert, mem_union, P, M, map_union]

/-! ### `P̄_d` collapses to a point -/

section Collapse

open PreAbstractSimplicialComplex CliqueConn

/-- `P̄_d` collapses to the vertex `c = 0`: the vertices `k = 4d + 5, …, 1` are removed in turn,
each dominated in the remaining complex by an apex. -/
theorem linkedCones_collapsesTo (d : ℕ) :
    (cliqueCx (linkedCones d) Set.univ).CollapsesTo (point (apexA d)) := by
  have hstep : ∀ k, k < 4 * d + 6 →
      (cliqueCx (linkedCones d) {i : Fin (4 * d + 6) | (i : ℕ) ≤ k}).CollapsesTo
        (point (apexA d)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : cliqueCx (linkedCones d) {i : Fin (4 * d + 6) | (i : ℕ) ≤ 0} = point (apexA d) := by
        refine SetLike.ext fun σ => ?_
        rw [mem_cliqueCx, mem_point]
        constructor
        · rintro ⟨hne, hA, -⟩
          have h0 : ∀ x ∈ σ, x = apexA d := fun x hx => Fin.ext (by
            have := hA hx; simp only [Set.mem_ofPred_eq] at this; simp only [apexA]
            omega)
          refine eq_singleton_iff_unique_mem.2 ⟨?_, h0⟩
          obtain ⟨x, hx⟩ := hne
          exact h0 x hx ▸ hx
        · rintro rfl
          exact ⟨singleton_nonempty _, by simp [apexA], by simp⟩
      rw [h0]
    | succ k ih =>
      intro hk
      set v : Fin (4 * d + 6) := ⟨k + 1, hk⟩
      set w : Fin (4 * d + 6) := if 2 * d + 4 ≤ k + 1 then apexB d else apexA d
      have hdiff : {i : Fin (4 * d + 6) | (i : ℕ) ≤ k + 1} \ {v} =
          {i : Fin (4 * d + 6) | (i : ℕ) ≤ k} := by
        ext i
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, v, Fin.ext_iff]
        omega
      rw [← hdiff] at ih
      refine (cliqueCx_collapsesTo_diff (w := w) ?_ ?_ ?_).trans (ih (by omega))
      · simp only [w, Set.mem_ofPred_eq]
        split_ifs <;> simp only [apexA, apexB] <;> omega
      · rw [linkedCones_adj]
        simp only [v, w]
        split_ifs <;> simp only [apexA, apexB] <;> unfold lcRel lcPair <;> omega
      · intro x hx hxw hxv
        rw [linkedCones_adj] at hxv ⊢
        simp only [Set.mem_ofPred_eq] at hx
        have hxl := x.isLt
        have hxw' : (x : ℕ) ≠ w := fun h => hxw (Fin.ext h)
        simp only [v, w] at hxv hxw' ⊢
        split_ifs at hxw' ⊢ <;> simp only [apexA, apexB] at hxw' ⊢ <;> unfold lcRel lcPair at * <;>
          omega
  convert hstep (4 * d + 5) (by omega) using 2
  ext i
  simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
  omega

end Collapse

/-- **The example `P_d`.** For every `d ≥ 0`, the clique complex `P̄_d` of the graph
`P_d` of two cones over boundaries of `(d + 1)`-dimensional cross-polytopes with adjacent apexes
collapses to a point, and `H̃_{2d+2}(Z̃(P_d); ℤ) ≠ 0` and `H̃_{2d+2}(Z(P_d); ℤ) ≠ 0`. -/
theorem theorem_26_example (d : ℕ) :
    (CliqueConn.cliqueCx (linkedCones d) Set.univ).CollapsesTo
        (PreAbstractSimplicialComplex.point (apexA d)) ∧
      ¬ SetChain.HZero ℤ (ztFaces (linkedCones d)) (2 * d + 2) ∧
      ¬ SetChain.HZero ℤ (zFaces (linkedCones d)) (2 * d + 2) :=
  ⟨linkedCones_collapsesTo d, not_hZero_of_goodCopy (e := (OrderIso.refl _).toOrderEmbedding)
    ⟨fun _ _ => Iff.rfl, fun u hu => absurd ⟨u, rfl⟩ hu⟩ ℤ⟩

end RandomInvolution
