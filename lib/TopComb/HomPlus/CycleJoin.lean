module

public import TopComb.HomPlus.Independence
public import TopComb.Morse.Independence

/-!
# The homotopy type of `Hom₊(C_m, K_n)`

For a graph `T` the complex `Hom₊(T, K_n)` is the independence complex of the disjoint union of `n`
copies of `T`, that is, the join of `n` copies of `Ind(T)`. For a cycle or a path `T` this file adds
the copies one at a time and extends acyclic matchings with one critical vertex and critical faces
of one dimension.

* `HasSphereMatching.union_path`, `HasSphereMatching.union_cycle_add_three`,
  `HasSphereMatching.union_cycle_add_four`, `HasSphereMatching.union_cycle_add_five`:
  the matchings for a set `A` of vertices together with a path or a cycle that has no edges to `A`.
* `IndCx.disjointCopies ι T`: the disjoint union of copies of `T`;
  `IndCx.homPlus_eq_indCx_disjointCopies`: its independence complex is `Hom₊(T, K_ι)`.
* `hasSphereMatching_disjointCopies_cycleGraph`, `hasSphereMatching_disjointCopies_cycleGraph_two`:
  the matchings for `Hom₊(C_m, K_n)`.
* `nonempty_homotopyEquiv_sphere_homPlus_cycleGraph`: **for `m = 3k - 1` and `m = 3k + 1` the
  complex `Hom₊(C_m, K_n)` is homotopy equivalent to a sphere of dimension `n k - 1`**;
  `nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph`: **for `m = 3k` it is homotopy
  equivalent to a wedge of `2^n` spheres of dimension `n k - 1`**.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollary 20.8, p. 353.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

namespace IndCx

variable {W : Type} {H : SimpleGraph W}

/-! ### Sets of vertices without edges between them -/

/-- The sets `A` and `C` of vertices are disjoint and there is no edge between them. -/
def Separate (H : SimpleGraph W) (A C : Finset W) : Prop :=
  ∀ a ∈ A, ∀ c ∈ C, a ≠ c ∧ ¬ H.Adj c a

namespace Separate

variable [DecidableEq W] {A B C : Finset W} {x : W}

omit [DecidableEq W] in
theorem mono (h : Separate H A C) (hB : B ⊆ C) : Separate H A B :=
  fun a ha c hc => h a ha c (hB hc)

/-- The link of a vertex `x ∈ C` in the independence complex on `A ∪ C`. -/
theorem link_indPre (h : Separate H A C) (hx : x ∈ C)
    (hB : ∀ y, y ∈ B ↔ y ∈ C ∧ y ≠ x ∧ ¬ H.Adj x y) :
    link (indPre H (A ∪ C)) {x} = indPre H (A ∪ B) := by
  refine IndCx.link_indPre (mem_union_right _ hx) fun y => ?_
  rw [mem_union, mem_union, hB]
  constructor
  · rintro (hy | hy)
    · exact ⟨Or.inl hy, h y hy x hx⟩
    · exact ⟨Or.inr hy.1, hy.2⟩
  · rintro ⟨hy | hy, h'⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h'⟩

/-- The deletion of a vertex `x ∈ C` in the independence complex on `A ∪ C`. -/
theorem deletion_indPre (h : Separate H A C) (hx : x ∈ C) (hB : ∀ y, y ∈ B ↔ y ∈ C ∧ y ≠ x) :
    deletion (indPre H (A ∪ C)) {x} = indPre H (A ∪ B) := by
  refine IndCx.deletion_indPre fun y => ?_
  rw [mem_union, mem_union, hB]
  constructor
  · rintro (hy | hy)
    · exact ⟨Or.inl hy, (h y hy x hx).1⟩
    · exact ⟨Or.inr hy.1, hy.2⟩
  · rintro ⟨hy | hy, h'⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h'⟩

/-- A vertex without neighbours in `C` is the apex of a cone. -/
theorem collapsible_indPre (h : Separate H A C) (hx : x ∈ C) (hC : ∀ y ∈ C, ¬ H.Adj x y) :
    Collapsible (indPre H (A ∪ C)) :=
  IndCx.collapsible_indPre (mem_union_right _ hx) fun y hy => (mem_union.1 hy).elim
    (fun hy => (h y hy x hx).2) (hC y)

end Separate

/-! ### Adding a path -/

section Path

variable [DecidableEq W] {A : Finset W} {f : ℕ → W} {n k d β : ℕ}

theorem image_shift_subset {m l : ℕ} (h : n + l ≤ m) :
    ((range n).image fun i => f (i + l)) ⊆ (range m).image f := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
  exact mem_image_of_mem f (mem_range.2 (by have := mem_range.1 hi; omega))

/-- The first step for a path with `n + 3` vertices that has no edges to `A`: the vertex `f 2` is
removed by collapses. In the complex that remains, the link of `f 1` is the independence complex on
`A` and the path from `f 3`, and the deletion of `f 1` is collapsible. -/
theorem Separate.path_step (hA : Separate H A ((range (n + 3)).image f))
    (h : IsInducedPath H f (n + 3)) :
    ∃ B : Finset W, CollapsesTo (indPre H (A ∪ (range (n + 3)).image f)) (indPre H B) ∧
      link (indPre H B) {f 1} = indPre H (A ∪ (range n).image fun i => f (i + 3)) ∧
      Collapsible (deletion (indPre H B) {f 1}) := by
  have hne : ∀ i < n + 3, ∀ j < n + 3, i ≠ j → f i ≠ f j := fun i hi j hj hij e =>
    hij ((h i hi j hj).1 e)
  have hmem : ∀ i < n + 3, f i ∈ (range (n + 3)).image f := fun i hi =>
    mem_image_of_mem f (mem_range.mpr hi)
  have hC : ∀ y, y ∈ ((range (n + 3)).image f).erase (f 2) ↔ ∃ i < n + 3, i ≠ 2 ∧ f i = y := by
    intro y
    rw [mem_erase, mem_image]
    constructor
    · rintro ⟨hy, i, hi, rfl⟩
      exact ⟨i, mem_range.mp hi, fun e => hy (e ▸ rfl), rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      exact ⟨hne i hi 2 (by omega) hi', i, mem_range.mpr hi, rfl⟩
  have hA' : Separate H A (((range (n + 3)).image f).erase (f 2)) := hA.mono (erase_subset _ _)
  have h₁ : f 1 ∈ ((range (n + 3)).image f).erase (f 2) := (hC _).mpr ⟨1, by omega, by omega, rfl⟩
  refine ⟨A ∪ ((range (n + 3)).image f).erase (f 2), ?_, ?_, ?_⟩
  · have e : A ∪ ((range (n + 3)).image f).erase (f 2) =
        (A ∪ (range (n + 3)).image f).erase (f 2) := by
      rw [erase_union_distrib, erase_eq_of_notMem fun h' => (hA _ h' _ (hmem 2 (by omega))).1 rfl]
    rw [e]
    refine collapsesTo_indPre_erase (mem_union_right _ (hmem 0 (by omega)))
      (mem_union_right _ (hmem 2 (by omega)))
      (hne 0 (by omega) 2 (by omega) (by omega)) fun y hy hy' => ?_
    rcases mem_union.1 hy with hy | hy
    · exact ((hA y hy _ (hmem 0 (by omega))).2 hy').elim
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hi := mem_range.mp hi
    have := (h 0 (by omega) i hi).2.mp hy'
    exact (h 2 (by omega) i hi).2.mpr (by omega)
  · refine hA'.link_indPre h₁ fun y => ?_
    rw [hC, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi := mem_range.mp hi
      exact ⟨⟨i + 3, by omega, by omega, rfl⟩, hne _ (by omega) 1 (by omega) (by omega),
        fun e => by have := (h 1 (by omega) (i + 3) (by omega)).2.mp e; omega⟩
    · rintro ⟨⟨i, hi, hi', rfl⟩, hi₁, hadj⟩
      have h₀ : i ≠ 1 := fun e => hi₁ (e ▸ rfl)
      have : ¬ (1 + 1 = i ∨ i + 1 = 1) := fun e => hadj ((h 1 (by omega) i hi).2.mpr e)
      exact ⟨i - 3, mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩
  · rw [hA'.deletion_indPre (B := (((range (n + 3)).image f).erase (f 2)).erase (f 1)) h₁ fun y =>
      by
      rw [mem_erase (a := y) (b := f 1), and_comm]]
    refine (hA'.mono (erase_subset _ _)).collapsible_indPre (x := f 0)
      (mem_erase.mpr ⟨hne 0 (by omega) 1 (by omega) (by omega),
        (hC _).mpr ⟨0, by omega, by omega, rfl⟩⟩) fun y hy hy' => ?_
    obtain ⟨hy₁, hy⟩ := mem_erase.mp hy
    obtain ⟨i, hi, -, rfl⟩ := (hC _).mp hy
    have := (h 0 (by omega) i hi).2.mp hy'
    exact hy₁ (by rw [show i = 1 by omega])

/-- If a component of the graph is a path with `3k + 1` vertices, the independence complex is
collapsible. -/
theorem Separate.collapsible_path (hA : Separate H A ((range (3 * k + 1)).image f))
    (h : IsInducedPath H f (3 * k + 1)) :
    Collapsible (indPre H (A ∪ (range (3 * k + 1)).image f)) := by
  induction k generalizing f with
  | zero =>
    refine hA.collapsible_indPre (x := f 0) (mem_image_of_mem f (by simp)) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [show i = 0 by simpa using hi]
    exact H.loopless.irrefl _
  | succ k ih =>
    obtain ⟨B, h₁, h₂, h₃⟩ := Separate.path_step (n := 3 * k + 1) hA h
    refine Collapsible.of_collapsesTo (h₁.trans
      (Nerve.collapsesTo_deletion_singleton_of_collapsible_link ?_)) h₃
    rw [h₂]
    exact ih (hA.mono (image_shift_subset (by omega))) (IsInducedPath.shift (n := 3 * k + 1) h)

/-- **Adding a path** with `3k + 2` or `3k + 3` vertices: the dimension of the critical faces goes
up by `k + 1`. -/
theorem _root_.TopComb.HasSphereMatching.union_path (hn : n = 3 * k + 2 ∨ n = 3 * k + 3)
    (hA : Separate H A ((range n).image f)) (h : IsInducedPath H f n)
    (hd : HasSphereMatching (indPre H A) d β) :
    HasSphereMatching (indPre H (A ∪ (range n).image f)) (d + k + 1) β := by
  induction k generalizing f n with
  | zero =>
    rcases hn with rfl | rfl
    · have h₁ : f 1 ∈ (range 2).image f := mem_image_of_mem f (by simp)
      have hi : ∀ y, y ∈ (range 2).image f ↔ y = f 0 ∨ y = f 1 := fun y => by
        rw [mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi := mem_range.mp hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          exacts [Or.inl rfl, Or.inr rfl]
        · rintro (rfl | rfl)
          exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
      have h01 : H.Adj (f 0) (f 1) := (h 0 (by omega) 1 (by omega)).2.mpr (by omega)
      refine HasSphereMatching.of_link_deletion (x := f 1) (β := β) (γ := 0) ?_ ?_
      · rw [hA.link_indPre (B := ∅) h₁, union_empty]
        · exact hd
        refine fun y => iff_of_false (notMem_empty y) ?_
        rintro ⟨hy, hy₁, hy₂⟩
        rcases (hi y).mp hy with rfl | rfl
        exacts [hy₂ h01.symm, hy₁ rfl]
      · rw [hA.deletion_indPre (B := {f 0}) h₁ fun y => ?_]
        · refine .of_collapsible ((hA.mono ?_).collapsible_indPre (mem_singleton_self _)
            fun y hy => ?_) _
          · exact singleton_subset_iff.2 ((hi _).2 (Or.inl rfl))
          · rw [mem_singleton.mp hy]
            exact H.loopless.irrefl _
        · rw [mem_singleton, hi]
          exact ⟨fun e => ⟨Or.inl e, e ▸ h01.ne⟩, fun e => e.1.resolve_right e.2⟩
    · obtain ⟨B, h₁, h₂, h₃⟩ := Separate.path_step (n := 0) hA h
      refine .of_collapsesTo h₁ (HasSphereMatching.of_link_deletion (β := β) (γ := 0) ?_
        (.of_collapsible h₃ _))
      rwa [h₂, range_zero, image_empty, union_empty]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨B, h₁, h₂, h₃⟩ := Separate.path_step hA h
    refine .of_collapsesTo h₁ (HasSphereMatching.of_link_deletion (β := β) (γ := 0) ?_
      (.of_collapsible h₃ _))
    rw [h₂]
    exact ih (by omega) (hA.mono (image_shift_subset (by omega))) h.shift

/-! ### Adding a cycle -/

/-- For a cycle with `n + 3` vertices that has no edges to `A`, the link and the deletion of the
last vertex are given by paths with `n` and `n + 2` vertices. -/
theorem Separate.cycle_step (hA : Separate H A ((range (n + 3)).image f))
    (h : IsInducedCycle H f (n + 3)) :
    link (indPre H (A ∪ (range (n + 3)).image f)) {f (n + 2)} =
        indPre H (A ∪ (range n).image fun i => f (i + 1)) ∧
      deletion (indPre H (A ∪ (range (n + 3)).image f)) {f (n + 2)} =
        indPre H (A ∪ (range (n + 2)).image f) := by
  have hx : f (n + 2) ∈ (range (n + 3)).image f := mem_image_of_mem f (by simp)
  have hne : ∀ i < n + 3, i ≠ n + 2 → f i ≠ f (n + 2) := fun i hi hij e =>
    hij ((h i hi _ (by omega)).1 e)
  refine ⟨hA.link_indPre hx fun y => ?_, hA.deletion_indPre hx fun y => ?_⟩
  · simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i + 1, by omega, rfl⟩, hne _ (by omega) (by omega), fun e => ?_⟩
      have := (h (n + 2) (by omega) (i + 1) (by omega)).2.mp e
      omega
    · rintro ⟨⟨i, hi, rfl⟩, hi₁, hadj⟩
      have h₀ : i ≠ n + 2 := fun e => hi₁ (e ▸ rfl)
      have : ¬ (n + 2 + 1 = i ∨ i + 1 = n + 2 ∨ (n + 2 = 0 ∧ i + 1 = n + 3) ∨
          (i = 0 ∧ n + 2 + 1 = n + 3)) := fun e => hadj ((h (n + 2) (by omega) i hi).2.mpr e)
      exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩
  · simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega, rfl⟩, hne i (by omega) (by omega)⟩
    · rintro ⟨⟨i, hi, rfl⟩, hi₁⟩
      have h₀ : i ≠ n + 2 := fun e => hi₁ (e ▸ rfl)
      exact ⟨i, by omega, rfl⟩

/-- **Adding a cycle** with `3k + 4` vertices: the dimension of the critical faces goes up by
`k + 1`. -/
theorem _root_.TopComb.HasSphereMatching.union_cycle_add_four
    (hA : Separate H A ((range (3 * k + 4)).image f)) (h : IsInducedCycle H f (3 * k + 4))
    (hd : HasSphereMatching (indPre H A) d β) :
    HasSphereMatching (indPre H (A ∪ (range (3 * k + 4)).image f)) (d + k + 1) β := by
  obtain ⟨h₁, h₂⟩ := Separate.cycle_step (n := 3 * k + 1) hA h
  refine .of_collapsesTo (Nerve.collapsesTo_deletion_singleton_of_collapsible_link
    (x := f (3 * k + 1 + 2)) ?_) ?_
  · exact h₁.symm ▸ Separate.collapsible_path (hA.mono (image_shift_subset (by omega)))
      (h.isInducedPath.mono (by omega)).shift
  · exact h₂.symm ▸ hd.union_path (Or.inr rfl)
      (hA.mono (image_shift_subset (l := 0) (by omega))) h.isInducedPath

/-- **Adding a cycle** with `3k + 5` vertices: the dimension of the critical faces goes up by
`k + 2`. -/
theorem _root_.TopComb.HasSphereMatching.union_cycle_add_five
    (hA : Separate H A ((range (3 * k + 5)).image f)) (h : IsInducedCycle H f (3 * k + 5))
    (hd : HasSphereMatching (indPre H A) d β) :
    HasSphereMatching (indPre H (A ∪ (range (3 * k + 5)).image f)) (d + k + 2) β := by
  obtain ⟨h₁, h₂⟩ := Separate.cycle_step (n := 3 * k + 2) hA h
  refine HasSphereMatching.of_link_deletion (x := f (3 * k + 2 + 2)) (β := β) (γ := 0)
    (h₁.symm ▸ ?_) (h₂.symm ▸ HasSphereMatching.of_collapsible ?_ _)
  · exact hd.union_path (Or.inl rfl) (hA.mono (image_shift_subset (by omega)))
      (h.isInducedPath.mono (by omega)).shift
  · exact Separate.collapsible_path (k := k + 1)
      (hA.mono (image_shift_subset (l := 0) (by omega))) h.isInducedPath

/-- **Adding a cycle** with `3k + 3` vertices: the dimension of the critical faces goes up by
`k + 1`, and their number is doubled. -/
theorem _root_.TopComb.HasSphereMatching.union_cycle_add_three
    (hA : Separate H A ((range (3 * k + 3)).image f)) (h : IsInducedCycle H f (3 * k + 3))
    (hd : HasSphereMatching (indPre H A) d β) :
    HasSphereMatching (indPre H (A ∪ (range (3 * k + 3)).image f)) (d + k + 1) (2 * β) := by
  obtain ⟨h₁, h₂⟩ := Separate.cycle_step (n := 3 * k) hA h
  have h₃ : HasSphereMatching (indPre H (A ∪ (range (3 * k + 2)).image f)) (d + k + 1) β :=
    hd.union_path (Or.inl rfl) (hA.mono (image_shift_subset (l := 0) (by omega))) h.isInducedPath
  rw [two_mul]
  refine HasSphereMatching.of_link_deletion (h₁.symm ▸ ?_) (h₂.symm ▸ h₃)
  cases k with
  | zero => rwa [range_zero, image_empty, union_empty]
  | succ k =>
    exact hd.union_path (Or.inr rfl) (hA.mono (image_shift_subset (by omega)))
      (h.isInducedPath.mono (by omega)).shift

end Path

/-! ### Copies of a graph -/

section Copies

variable {V ι : Type} (T : SimpleGraph V)

variable (ι) in
/-- The disjoint union of copies of the graph `T`, one for each element of `ι`. -/
def disjointCopies : SimpleGraph (V × ι) where
  Adj p q := T.Adj p.1 q.1 ∧ p.2 = q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h => T.loopless.irrefl p.1 h.1⟩

theorem disjointCopies_adj {p q : V × ι} : (disjointCopies ι T).Adj p q ↔ T.Adj p.1 q.1 ∧ p.2 = q.2
    := Iff.rfl

/-- **`Hom₊(T, K_ι)` is the independence complex of the disjoint union of copies of `T`**, one for
each vertex of the complete graph. -/
theorem homPlus_eq_indCx_disjointCopies :
    homPlus T.Adj (⊤ : SimpleGraph ι).Adj = (indCx (disjointCopies ι
        T)).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => mem_homPlus.trans (and_congr_right fun _ => ?_)
  refine forall₄_congr fun p _ q _ => ?_
  rw [disjointCopies_adj, SimpleGraph.top_adj, not_and, ne_eq]

variable [Fintype V] [DecidableEq V] [DecidableEq ι] {T}

omit [DecidableEq V] [DecidableEq ι] in
/-- The vertices of a copy of `T` have no edges to the other copies. -/
theorem separate_disjointCopies {J : Finset ι} {j : ι} (hj : j ∉ J) :
    Separate (disjointCopies ι T) (univ ×ˢ J) (univ ×ˢ {j}) := fun a ha c hc => by
  have ha := (mem_product.1 ha).2
  have hc := mem_singleton.1 (mem_product.1 hc).2
  exact ⟨fun h => hj (hc ▸ h ▸ ha), fun h => hj (hc ▸ h.2 ▸ ha)⟩

theorem image_prodMk_eq {f : ℕ → V} {n : ℕ} (h : (range n).image f = univ) (j : ι) :
    (range n).image (fun i => (f i, j)) = univ ×ˢ {j} := by
  ext ⟨v, i⟩
  rw [mem_image, mem_product, mem_singleton]
  constructor
  · rintro ⟨k, -, h⟩
    exact ⟨mem_univ _, (Prod.ext_iff.1 h).2.symm⟩
  · rintro ⟨-, rfl⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (h.symm ▸ mem_univ v)
    exact ⟨k, hk, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem IsInducedCycle.disjointCopies {f : ℕ → V} {n : ℕ} (h : IsInducedCycle T f n) (j : ι) :
    IsInducedCycle (IndCx.disjointCopies ι T) (fun i => (f i, j)) n := fun i hi k hk => by
  rw [disjointCopies_adj, and_iff_left rfl]
  exact ⟨fun e => (h i hi k hk).1 (Prod.ext_iff.1 e).1, (h i hi k hk).2⟩

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem IsInducedPath.disjointCopies {f : ℕ → V} {n : ℕ} (h : IsInducedPath T f n) (j : ι) :
    IsInducedPath (IndCx.disjointCopies ι T) (fun i => (f i, j)) n := fun i hi k hk => by
  rw [disjointCopies_adj, and_iff_left rfl]
  exact ⟨fun e => (h i hi k hk).1 (Prod.ext_iff.1 e).1, (h i hi k hk).2⟩

/-- The induction over the copies. If `P d β` stands for a matching with critical faces of dimension
`d` whose number is `β`, and one copy gives critical faces of dimension `e` whose number is `γ` and
a further copy raises the dimension by `e + 1` and multiplies the number by `γ`, then `J ≠ ∅` copies
have critical faces of dimension `|J| (e + 1) - 1` whose number is `γ ^ |J|`. -/
theorem hasSphereMatching_disjointCopies {e γ : ℕ}
    (h₁ : ∀ j : ι, HasSphereMatching (indPre (disjointCopies ι T) (univ ×ˢ {j})) e γ)
    (h₂ : ∀ (J : Finset ι) (j : ι), j ∉ J → ∀ d β,
      HasSphereMatching (indPre (disjointCopies ι T) (univ ×ˢ J)) d β →
        HasSphereMatching (indPre (disjointCopies ι T) (univ ×ˢ J ∪ univ ×ˢ {j})) (d + e + 1) (γ *
            β))
    {J : Finset ι} (hJ : J.Nonempty) :
    HasSphereMatching (indPre (disjointCopies ι T) (univ ×ˢ J)) (#J * (e + 1) - 1) (γ ^ #J) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j =>
    rw [card_singleton, one_mul, pow_one, Nat.add_sub_cancel]
    exact h₁ j
  | cons j J hj hJ ih =>
    have e₁ : (univ : Finset V) ×ˢ cons j J hj = univ ×ˢ J ∪ univ ×ˢ {j} := by
      rw [cons_eq_insert, insert_eq, union_comm, product_union]
    have h := h₂ J j hj _ _ ih
    have hpos : 0 < #J * (e + 1) := Nat.mul_pos hJ.card_pos e.succ_pos
    rw [e₁, card_cons, show (#J + 1) * (e + 1) - 1 = #J * (e + 1) - 1 + e + 1 by
      rw [add_one_mul]; omega, pow_succ']
    exact h

end Copies

end IndCx

open IndCx

/-! ### Cycles -/

section Cycles

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **The matching for `Hom₊(C_m, K_n)`**, `m = 3k + 3`: the critical faces are a vertex and `2^n`
faces of dimension `n (k + 1) - 1`. -/
theorem hasSphereMatching_disjointCopies_cycleGraph_two [Nonempty ι] (k : ℕ) :
    HasSphereMatching (indPre (disjointCopies ι (SimpleGraph.cycleGraph (3 * k + 3))) univ)
      (Fintype.card ι * (k + 1) - 1) (2 ^ Fintype.card ι) := by
  have hc := isInducedCycle_cycleGraph (3 * k)
  have h := hasSphereMatching_disjointCopies (ι := ι) (T := SimpleGraph.cycleGraph (3 * k + 3)) (e
      := k)
    (γ := 2) (fun j => ?_) (fun J j hj d β hd => ?_) univ_nonempty
  · rwa [univ_product_univ] at h
  · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 2)) j]
    exact (hc.disjointCopies j).hasSphereMatching_add_three
  · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 2)) j]
    refine HasSphereMatching.union_cycle_add_three ?_ (hc.disjointCopies j) hd
    rw [image_prodMk_eq (image_ofNat_range (3 * k + 2)) j]
    exact separate_disjointCopies hj

/-- **The matching for `Hom₊(C_m, K_n)`**, `m = 3k + 2` or `m = 3k + 4`: the critical faces are a
vertex and one face of dimension `n (k + 1) - 1`. -/
theorem hasSphereMatching_disjointCopies_cycleGraph [Nonempty ι] {m : ℕ}
    (hm : m = 3 * k + 2 ∨ m = 3 * k + 4) :
    HasSphereMatching (indPre (disjointCopies ι (SimpleGraph.cycleGraph m)) univ)
      (Fintype.card ι * (k + 1) - 1) 1 := by
  rcases hm with rfl | rfl
  · cases k with
    | zero =>
      have hp : IsInducedPath (SimpleGraph.cycleGraph 2) (Fin.ofNat 2) 2 := by
        have := isInducedPath_pathGraph 1
        rwa [SimpleGraph.pathGraph_two_eq_top, ← SimpleGraph.cycleGraph_two_eq_top] at this
      have h := hasSphereMatching_disjointCopies (ι := ι) (T := SimpleGraph.cycleGraph 2) (e := 0)
        (γ := 1) (fun j => ?_) (fun J j hj d β hd => ?_) univ_nonempty
      · rwa [univ_product_univ, one_pow] at h
      · rw [← image_prodMk_eq (image_ofNat_range 1) j]
        exact (hp.disjointCopies j).hasSphereMatching (Or.inl rfl)
      · rw [← image_prodMk_eq (image_ofNat_range 1) j, one_mul]
        refine HasSphereMatching.union_path (k := 0) (Or.inl rfl) ?_ (hp.disjointCopies j) hd
        rw [image_prodMk_eq (image_ofNat_range 1) j]
        exact separate_disjointCopies hj
    | succ k =>
      have hc := isInducedCycle_cycleGraph (3 * k + 2)
      have h := hasSphereMatching_disjointCopies (ι := ι) (T := SimpleGraph.cycleGraph (3 * k + 5))
        (e := k + 1) (γ := 1) (fun j => ?_) (fun J j hj d β hd => ?_) univ_nonempty
      · rwa [univ_product_univ, one_pow] at h
      · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 4)) j]
        exact (hc.disjointCopies j).hasSphereMatching_add_five
      · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 4)) j, one_mul]
        refine HasSphereMatching.union_cycle_add_five ?_ (hc.disjointCopies j) hd
        rw [image_prodMk_eq (image_ofNat_range (3 * k + 4)) j]
        exact separate_disjointCopies hj
  · have hc := isInducedCycle_cycleGraph (3 * k + 1)
    have h := hasSphereMatching_disjointCopies (ι := ι) (T := SimpleGraph.cycleGraph (3 * k + 4))
        (e := k)
      (γ := 1) (fun j => ?_) (fun J j hj d β hd => ?_) univ_nonempty
    · rwa [univ_product_univ, one_pow] at h
    · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 3)) j]
      exact (hc.disjointCopies j).hasSphereMatching_add_four
    · rw [← image_prodMk_eq (image_ofNat_range (3 * k + 3)) j, one_mul]
      refine HasSphereMatching.union_cycle_add_four ?_ (hc.disjointCopies j) hd
      rw [image_prodMk_eq (image_ofNat_range (3 * k + 3)) j]
      exact separate_disjointCopies hj

omit [Fintype ι] [DecidableEq ι] in
/-- The complex `Hom₊(T, K_ι)` with its vertices, as an independence complex. -/
theorem homPlusComplex_eq_indCx_disjointCopies {V : Type} (T : SimpleGraph V) :
    homPlusComplex T.Adj (⊤ : SimpleGraph ι).Adj = indCx (disjointCopies ι T) :=
  SetLike.ext fun σ => SetLike.ext_iff.1 (homPlus_eq_indCx_disjointCopies T) σ

/-- **The complex `Hom₊(C_m, K_n)` for `m` divisible by `3`**, `m = 3k + 3` and `n ≥ 1`: it is
homotopy equivalent to a wedge of `2^n` spheres of dimension `n (k + 1) - 1`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph [Nonempty ι] (k : ℕ) :
    Nonempty ((homPlusComplex (SimpleGraph.cycleGraph (3 * k + 3)).Adj
      (⊤ : SimpleGraph ι).Adj).Realization ≃ₕ
        TopCat.sphereBouquet (2 ^ Fintype.card ι) (Fintype.card ι * (k + 1) - 1)) := by
  rw [homPlusComplex_eq_indCx_disjointCopies]
  exact nonempty_homotopyEquiv_sphereBouquet_indCx (hasSphereMatching_disjointCopies_cycleGraph_two
      k)

/-- **The complex `Hom₊(C_m, K_n)` for `m` not divisible by `3`**, `m = 3k + 2` or `m = 3k + 4` and
`n ≥ 1`: it is homotopy equivalent to a wedge with one sphere of dimension `n (k + 1) - 1`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_one_homPlus_cycleGraph [Nonempty ι] {m : ℕ}
    (hm : m = 3 * k + 2 ∨ m = 3 * k + 4) :
    Nonempty ((homPlusComplex (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph ι).Adj).Realization ≃ₕ
      TopCat.sphereBouquet 1 (Fintype.card ι * (k + 1) - 1)) := by
  rw [homPlusComplex_eq_indCx_disjointCopies]
  exact nonempty_homotopyEquiv_sphereBouquet_indCx (hasSphereMatching_disjointCopies_cycleGraph hm)

/-- **The complex `Hom₊(C_m, K_n)` for `m` not divisible by `3`**, `m = 3k + 2` or `m = 3k + 4` and
`n ≥ 1`: it is homotopy equivalent to a sphere of dimension `n (k + 1) - 1`. -/
theorem nonempty_homotopyEquiv_sphere_homPlus_cycleGraph [Nonempty ι] {m : ℕ}
    (hm : m = 3 * k + 2 ∨ m = 3 * k + 4) :
    Nonempty ((homPlusComplex (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph ι).Adj).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card ι * (k + 1)))) 1) := by
  rw [homPlusComplex_eq_indCx_disjointCopies]
  have h := nonempty_homotopyEquiv_sphere_indCx (hasSphereMatching_disjointCopies_cycleGraph (ι :=
      ι) hm)
  rwa [Nat.sub_add_cancel (Nat.mul_pos Fintype.card_pos k.succ_pos)] at h

end Cycles

end TopComb
