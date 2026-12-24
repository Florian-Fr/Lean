module

public import TopComb.Hom.TetrahedronPath

/-!
# The maximal cells of the complex of bipartite subgraphs of a tetrahedron with an attached path

A cell of the complex `Bip(G)`, that is of `Hom(K₂, G)`, is a pair `(A, B)` of nonempty sets of
vertices such that all vertices of `A` are adjacent to all vertices of `B`. It is maximal if and
only if `A` is the set of the common neighbours of `B`, and `B` that of `A`
(`isMax_bipCells_iff_forall`).

For the graph `G_l` that arises from `K₄` by attaching a path `0, 1, …, l + 1` with `l ≥ 4` to the
vertices `0` and `l + 1` (`HomComplex.tetrahedronPath`) the maximal cells are the following
(`HomComplex.isMax_bipCells_tetrahedronPath_iff`):

* the four tetrahedra `({x}, N(x))` and `(N(x), {x})` for `x = 0` and `x = l + 1`;
* the `2l` edges `({x}, N(x))` and `(N(x), {x})` for `x = 1, …, l`;
* the maximal cells `(A, B)` of `Bip(K₄)`, for which `A` and `B` are nonempty complementary sets of
  vertices of `K₄`, without the four triangles with `A` or `B` equal to `{0}` or `{l + 1}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 2,
  pp. 341–342.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb

/-- A cell `(A, B)` of the complex of complete bipartite subgraphs is maximal if and only if every
common neighbour of `B` belongs to `A` and every common neighbour of `A` belongs to `B`. -/
theorem isMax_bipCells_iff_forall {V W : Type*} [DecidableEq V] [DecidableEq W] {s : V → W → Prop}
    (p : bipCells s) : IsMax p ↔ (∀ x, (∀ b ∈ p.1.2.1, s x b) → x ∈ p.1.1.1) ∧
      ∀ y, (∀ a ∈ p.1.1.1, s a y) → y ∈ p.1.2.1 := by
  constructor
  · intro hp
    constructor
    · intro x hx
      let q : bipCells s := ⟨(⟨insert x p.1.1.1, insert_nonempty _ _⟩, p.1.2), fun a ha b hb => by
        rcases mem_insert.mp ha with rfl | ha
        exacts [hx b hb, p.2 a ha b hb]⟩
      have hq : p ≤ q := ⟨subset_insert _ _, le_rfl⟩
      exact (hp hq).1 (mem_insert_self _ _)
    · intro y hy
      let q : bipCells s := ⟨(p.1.1, ⟨insert y p.1.2.1, insert_nonempty _ _⟩), fun a ha b hb => by
        rcases mem_insert.mp hb with rfl | hb
        exacts [hy a ha, p.2 a ha b hb]⟩
      have hq : p ≤ q := ⟨le_rfl, subset_insert _ _⟩
      exact (hp hq).2 (mem_insert_self _ _)
  · rintro ⟨h₁, h₂⟩ q hq
    exact ⟨fun x hx => h₁ x fun b hb => q.2 x hx b (hq.2 hb),
      fun y hy => h₂ y fun a ha => q.2 a (hq.1 ha) y hy⟩

namespace HomComplex

variable {l : ℕ}

/-- The set of the neighbours of a vertex of `G_l`. -/
def tetrahedronPathNeighbors (l : ℕ) (x : Fin (l + 4)) : Finset (Fin (l + 4)) :=
  univ.filter fun y => ((x.val = 0 ∨ l + 1 ≤ x.val) ∧ (y.val = 0 ∨ l + 1 ≤ y.val) ∧
    x.val ≠ y.val) ∨ (y.val = x.val + 1 ∧ y.val ≤ l + 1) ∨ (x.val = y.val + 1 ∧ x.val ≤ l + 1)

theorem mem_tetrahedronPathNeighbors {x y : Fin (l + 4)} :
    y ∈ tetrahedronPathNeighbors l x ↔ (tetrahedronPath l).Adj x y := by
  rw [tetrahedronPathNeighbors, mem_filter, tetrahedronPath_adj]
  exact and_iff_right (mem_univ y)

/-- The neighbours of the vertex `0` are `1`, `l + 1`, `l + 2` and `l + 3`. -/
theorem mem_tetrahedronPathNeighbors_zero {y : Fin (l + 4)} :
    y ∈ tetrahedronPathNeighbors l 0 ↔ y.val = 1 ∨ y.val = l + 1 ∨ y.val = l + 2 ∨
      y.val = l + 3 := by
  have := y.isLt
  rw [mem_tetrahedronPathNeighbors, tetrahedronPath_adj, Fin.val_zero]
  omega

/-- The neighbours of the vertex `l + 1` are `0`, `l`, `l + 2` and `l + 3`, for `l ≥ 1`. -/
theorem mem_tetrahedronPathNeighbors_last {x y : Fin (l + 4)} (hx : x.val = l + 1) :
    y ∈ tetrahedronPathNeighbors l x ↔ y.val = 0 ∨ y.val = l ∨ y.val = l + 2 ∨
      y.val = l + 3 := by
  have := y.isLt
  rw [mem_tetrahedronPathNeighbors, tetrahedronPath_adj]
  omega

/-- The neighbours of an inner vertex `x` of the path are `x - 1` and `x + 1`. -/
theorem mem_tetrahedronPathNeighbors_inner {x y : Fin (l + 4)} (hx : 1 ≤ x.val) (hx' : x.val ≤ l) :
    y ∈ tetrahedronPathNeighbors l x ↔ y.val + 1 = x.val ∨ y.val = x.val + 1 := by
  rw [mem_tetrahedronPathNeighbors, tetrahedronPath_adj]
  omega

/-- A vertex of the path is determined by its neighbours. -/
private theorem eq_of_neighbors (hl : 4 ≤ l) {x y : Fin (l + 4)} (hx : x.val ≤ l + 1)
    (h : ∀ b, (tetrahedronPath l).Adj x b → (tetrahedronPath l).Adj y b) : y = x := by
  have key (n m : ℕ) (hn : n < l + 4) (hm : m < l + 4)
      (h₁ : (tetrahedronPath l).Adj x ⟨n, hn⟩) (h₂ : (tetrahedronPath l).Adj x ⟨m, hm⟩)
      (h₃ : (n + 1 = x.val ∧ m = x.val + 1) ∨ (x.val = 0 ∧ n = 1 ∧ m = l + 2) ∨
        (x.val = l + 1 ∧ n = l ∧ m = l + 2)) : y = x := by
    have h₁ := tetrahedronPath_adj.mp (h _ h₁)
    have h₂ := tetrahedronPath_adj.mp (h _ h₂)
    simp only at h₁ h₂
    exact Fin.ext (by omega)
  have hadj (n : ℕ) (hn : n < l + 4) (h' : ((x.val = 0 ∨ l + 1 ≤ x.val) ∧
      (n = 0 ∨ l + 1 ≤ n) ∧ x.val ≠ n) ∨ (n = x.val + 1 ∧ n ≤ l + 1) ∨
        (x.val = n + 1 ∧ x.val ≤ l + 1)) : (tetrahedronPath l).Adj x ⟨n, hn⟩ := h'
  by_cases h₀ : x.val = 0
  · exact key 1 (l + 2) (by omega) (by omega) (hadj _ _ (by omega)) (hadj _ _ (by omega))
      (by omega)
  by_cases h₁ : x.val = l + 1
  · exact key l (l + 2) (by omega) (by omega) (hadj _ _ (by omega)) (hadj _ _ (by omega))
      (by omega)
  · exact key (x.val - 1) (x.val + 1) (by omega) (by omega) (hadj _ _ (by omega))
      (hadj _ _ (by omega)) (by omega)

/-- The conditions on the two sets of a maximal cell are symmetric. This is one half of the
classification: if one of the sets has at least two elements, then the elements of the other set
belong to `K₄`, or it has only one element. -/
private theorem outer_or_eq_singleton (hl : 4 ≤ l) {A B : Finset (Fin (l + 4))}
    (h : ∀ a ∈ A, ∀ b ∈ B, (tetrahedronPath l).Adj a b) {b₁ b₂ : Fin (l + 4)} (h₁ : b₁ ∈ B)
    (h₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) : (∃ x, A = {x}) ∨ ∀ a ∈ A, a.val = 0 ∨ l + 1 ≤ a.val := by
  by_contra! hc
  obtain ⟨hA, a, ha, ha₀, ha₁⟩ := hc
  refine hA a (eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => Fin.ext ?_⟩)
  have hne : b₁.val ≠ b₂.val := fun he => hne (Fin.ext he)
  have h₃ := tetrahedronPath_adj.mp (h a ha b₁ h₁)
  have h₄ := tetrahedronPath_adj.mp (h a ha b₂ h₂)
  have h₅ := tetrahedronPath_adj.mp (h x hx b₁ h₁)
  have h₆ := tetrahedronPath_adj.mp (h x hx b₂ h₂)
  have h₇ : (b₁.val = a.val + 1 ∧ b₂.val + 1 = a.val) ∨
      (b₂.val = a.val + 1 ∧ b₁.val + 1 = a.val) := by omega
  clear h₃ h₄
  omega

/-- **The maximal cells of `Bip(G_l)`** for `l ≥ 4`. They are the cells `({x}, N(x))` and
`(N(x), {x})` for the vertices `x = 0, …, l + 1` of the path, which are tetrahedra for `x = 0` and
`x = l + 1` and edges for the other vertices, and the cells `(A, B)` for which `A` and `B` are
complementary nonempty sets of vertices of `K₄` that are different from `{0}` and `{l + 1}`. -/
theorem isMax_bipCells_tetrahedronPath_iff (hl : 4 ≤ l) (p : bipCells (tetrahedronPath l).Adj) :
    IsMax p ↔ (∃ x : Fin (l + 4), x.val ≤ l + 1 ∧
      ((p.1.1.1 = {x} ∧ p.1.2.1 = tetrahedronPathNeighbors l x) ∨
        (p.1.1.1 = tetrahedronPathNeighbors l x ∧ p.1.2.1 = {x}))) ∨
      ((∀ x : Fin (l + 4), (x.val = 0 ∨ l + 1 ≤ x.val) ↔ x ∈ p.1.1.1 ∪ p.1.2.1) ∧
        Disjoint p.1.1.1 p.1.2.1 ∧
        ∀ x : Fin (l + 4), x.val = 0 ∨ x.val = l + 1 → p.1.1.1 ≠ {x} ∧ p.1.2.1 ≠ {x}) := by
  obtain ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hp⟩ := p
  rw [isMax_bipCells_iff_forall]
  change ∀ a ∈ A, ∀ b ∈ B, (tetrahedronPath l).Adj a b at hp
  change (∀ x, (∀ b ∈ B, (tetrahedronPath l).Adj x b) → x ∈ A) ∧
    (∀ y, (∀ a ∈ A, (tetrahedronPath l).Adj a y) → y ∈ B) ↔ (∃ x : Fin (l + 4), x.val ≤ l + 1 ∧
      ((A = {x} ∧ B = tetrahedronPathNeighbors l x) ∨
        (A = tetrahedronPathNeighbors l x ∧ B = {x}))) ∨
      ((∀ x : Fin (l + 4), (x.val = 0 ∨ l + 1 ≤ x.val) ↔ x ∈ A ∪ B) ∧ Disjoint A B ∧
        ∀ x : Fin (l + 4), x.val = 0 ∨ x.val = l + 1 → A ≠ {x} ∧ B ≠ {x})
  have hd : Disjoint A B := disjoint_left.mpr fun x ha hb => (hp x ha x hb).ne rfl
  constructor
  · rintro ⟨h₁, h₂⟩
    -- a set with one element determines the other one
    have hone {A B : Finset (Fin (l + 4))} (hp : ∀ a ∈ A, ∀ b ∈ B, (tetrahedronPath l).Adj a b)
        (h₂ : ∀ y, (∀ a ∈ A, (tetrahedronPath l).Adj a y) → y ∈ B) {x : Fin (l + 4)}
        (hx : A = {x}) : B = tetrahedronPathNeighbors l x := by
      subst hx
      refine Finset.ext fun y => Iff.trans ⟨fun hy => hp x (mem_singleton_self x) y hy,
        fun hy => h₂ y fun a ha => ?_⟩ mem_tetrahedronPathNeighbors.symm
      rwa [mem_singleton.mp ha]
    -- a set with one element outside the path
    have hout {A B : Finset (Fin (l + 4))} {x : Fin (l + 4)} (hx : A = {x}) (hx' : l + 2 ≤ x.val)
        (hB : B = tetrahedronPathNeighbors l x) :
        (∀ y : Fin (l + 4), (y.val = 0 ∨ l + 1 ≤ y.val) ↔ y ∈ A ∪ B) ∧
        ∀ y : Fin (l + 4), y.val = 0 ∨ y.val = l + 1 → A ≠ {y} ∧ B ≠ {y} := by
      subst hx hB
      have hxl := x.isLt
      constructor
      · intro y
        have := y.isLt
        rw [mem_union, mem_singleton, mem_tetrahedronPathNeighbors, tetrahedronPath_adj,
          Fin.ext_iff]
        omega
      · intro y hy
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg Fin.val (singleton_injective h)
          omega
        · have h₀ : (0 : Fin (l + 4)) ∈ tetrahedronPathNeighbors l x := by
            rw [mem_tetrahedronPathNeighbors, tetrahedronPath_adj, Fin.val_zero]
            omega
          have h₁ : (⟨l + 1, by omega⟩ : Fin (l + 4)) ∈ tetrahedronPathNeighbors l x := by
            rw [mem_tetrahedronPathNeighbors, tetrahedronPath_adj]
            simp only
            omega
          rw [h, mem_singleton] at h₀ h₁
          have := congrArg Fin.val (h₀.trans h₁.symm)
          rw [Fin.val_zero] at this
          simp only at this
          omega
    by_cases hA₁ : ∃ x, A = {x}
    · obtain ⟨x, hx⟩ := hA₁
      have hB' := hone hp h₂ hx
      by_cases hx' : x.val ≤ l + 1
      · exact Or.inl ⟨x, hx', Or.inl ⟨hx, hB'⟩⟩
      · obtain ⟨h₃, h₄⟩ := hout hx (by omega) hB'
        exact Or.inr ⟨h₃, hd, h₄⟩
    by_cases hB₁ : ∃ x, B = {x}
    · obtain ⟨x, hx⟩ := hB₁
      have hA' := hone (fun b hb a ha => (hp a ha b hb).symm)
        (fun y hy => h₁ y fun b hb => (hy b hb).symm) hx
      by_cases hx' : x.val ≤ l + 1
      · exact Or.inl ⟨x, hx', Or.inr ⟨hA', hx⟩⟩
      · obtain ⟨h₃, h₄⟩ := hout hx (by omega) hA'
        exact Or.inr ⟨fun y => union_comm A B ▸ h₃ y, hd, fun y hy => (h₄ y hy).symm⟩
    · -- both sets have at least two elements
      have htwo {A : Finset (Fin (l + 4))} (hA : A.Nonempty) (hA₁ : ¬ ∃ x, A = {x}) :
          ∃ a ∈ A, ∃ b ∈ A, a ≠ b :=
        one_lt_card.mp (lt_of_le_of_ne (card_pos.mpr hA) fun h => hA₁ (card_eq_one.mp h.symm))
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := htwo hA hA₁
      obtain ⟨b₁, hb₁, b₂, hb₂, hne'⟩ := htwo hB hB₁
      have hAK := (outer_or_eq_singleton hl hp hb₁ hb₂ hne').resolve_left hA₁
      have hBK := (outer_or_eq_singleton hl (fun b hb a ha => (hp a ha b hb).symm) ha₁ ha₂
        hne).resolve_left hB₁
      refine Or.inr ⟨fun x => ⟨fun hx => ?_, fun hx => (mem_union.mp hx).elim (hAK x) (hBK x)⟩, hd,
        fun x _ => ⟨fun h => hA₁ ⟨x, h⟩, fun h => hB₁ ⟨x, h⟩⟩⟩
      by_cases hxB : x ∈ B
      · exact mem_union_right _ hxB
      · refine mem_union_left _ (h₁ x fun b hb => tetrahedronPath_adj.mpr (Or.inl
          ⟨hx, hBK b hb, fun he => hxB (Fin.ext he ▸ hb)⟩))
  · rintro (⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h₁, -, h₂⟩)
    · refine ⟨fun y hy => mem_singleton.mpr (eq_of_neighbors hl hx fun b hb =>
        hy b (mem_tetrahedronPathNeighbors.mpr hb)), fun y hy =>
        mem_tetrahedronPathNeighbors.mpr (hy x (mem_singleton_self x))⟩
    · refine ⟨fun y hy => mem_tetrahedronPathNeighbors.mpr (hy x (mem_singleton_self x)).symm,
        fun y hy => mem_singleton.mpr (eq_of_neighbors hl hx fun b hb =>
          (hy b (mem_tetrahedronPathNeighbors.mpr hb)).symm)⟩
    · -- a common neighbour of all elements of one of the sets
      have key {A B : Finset (Fin (l + 4))} (hB : B.Nonempty)
          (h₁ : ∀ x : Fin (l + 4), (x.val = 0 ∨ l + 1 ≤ x.val) ↔ x ∈ A ∪ B)
          (h₂ : ∀ x : Fin (l + 4), x.val = 0 ∨ x.val = l + 1 → B ≠ {x}) (y : Fin (l + 4))
          (hy : ∀ b ∈ B, (tetrahedronPath l).Adj y b) : y ∈ A := by
        by_cases hyK : y.val = 0 ∨ l + 1 ≤ y.val
        · exact (mem_union.mp ((h₁ y).mp hyK)).resolve_right fun hb => (hy y hb).ne rfl
        · obtain ⟨b, hb⟩ := hB
          have hval (c : Fin (l + 4)) (hc : c ∈ B) :
              (y.val = 1 ∧ c.val = 0) ∨ (y.val = l ∧ c.val = l + 1) := by
            have h₃ := (h₁ c).mpr (mem_union_right _ hc)
            have h₄ := tetrahedronPath_adj.mp (hy c hc)
            omega
          have h₅ := hval b hb
          refine (h₂ b (by omega) (eq_singleton_iff_unique_mem.mpr ⟨hb, fun c hc =>
            Fin.ext ?_⟩)).elim
          have := hval c hc
          omega
      exact ⟨key hB h₁ fun x hx => (h₂ x hx).2, fun y hy => key hA
        (fun x => (union_comm A B ▸ h₁ x)) (fun x hx => (h₂ x hx).1) y fun a ha => (hy a ha).symm⟩

end HomComplex

end TopComb
