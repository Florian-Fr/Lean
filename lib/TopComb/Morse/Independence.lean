module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TopComb.Morse.CollapseRealization
public import TopComb.Morse.LinkDeletion
public import TopComb.Nerve.ClosureCollapse
public import TopComb.Nerve.Models
public import TopComb.Tverberg.GraphConstraint

/-!
# Independence complexes of paths and cycles

`IndCx.indPre H A` is the complex of the nonempty independent sets of a graph `H` that are contained
in the finite set `A`, and `IndCx.indCx H` is the complex of all nonempty finite independent sets.

* `IndCx.link_indPre`, `IndCx.deletion_indPre`: the link and the deletion of a vertex are again
  independence complexes.
* `IndCx.collapsesTo_indPre_erase`: if all neighbours of `u` are neighbours of `v ≠ u`, the vertex
  `v` can be removed by collapses.
* `IndCx.IsInducedPath H f n`, `IndCx.IsInducedCycle H f n`: the vertices `f 0, …, f (n - 1)` form
  an induced path, or an induced cycle, in `H`.
* `IndCx.IsInducedPath.collapsible`, `IndCx.IsInducedPath.hasSphereMatching`: the independence
  complex of a path with `3k + 1` vertices is collapsible, and that of a path with `3k + 2` or
  `3k + 3` vertices has an acyclic matching with one critical vertex and one critical face of
  dimension `k`.
* `IndCx.IsInducedPath.collapsesTo_crossBoundary`: in the second case the complex collapses to the
  boundary of a cross-polytope of dimension `k + 1`, which is spanned by the vertices `f i` with
  `i % 3 ≠ 2`.
* `IndCx.IsInducedCycle.collapsesTo`, `IndCx.IsInducedCycle.hasSphereMatching_add_five`,
  `IndCx.IsInducedCycle.hasSphereMatching_add_three`: the independence complex of a cycle with
  `3k + 4` vertices collapses to that of the path that is obtained by removing one vertex, that of a
  cycle with `3k + 5` vertices has a matching with one critical face of dimension `k + 1` and one
  critical vertex, and that of a cycle with `3k + 3` vertices one with two critical faces of
  dimension `k` and one critical vertex.
* `IndCx.nonempty_homotopyEquiv_sphere_pathGraph`, `IndCx.contractibleSpace_pathGraph`,
  `IndCx.nonempty_homotopyEquiv_sphere_cycleGraph`,
  `IndCx.nonempty_homotopyEquiv_sphereBouquet_cycleGraph`: the homotopy types for the graphs
  `SimpleGraph.pathGraph n` and `SimpleGraph.cycleGraph n`.
* `IndCx.exists_homotopyEquiv_pathToCycle`, `IndCx.bijective_singularHomologyMap_pathToCycle`: the
  inclusion of the path with `3k + 3` vertices in the cycle with `3k + 4` vertices induces a
  homotopy equivalence of the independence complexes.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Propositions 11.16 and 11.17,
  pp. 193–195.
* D. N. Kozlov, *Complexes of directed trees*, J. Combin. Theory Ser. A 88 (1999).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

namespace IndCx

variable {W : Type} {H : SimpleGraph W}

theorem finite_faces_indPre (A : Finset W) : (indPre H A).faces.Finite :=
  (A.powerset.finite_toSet).subset fun _ hσ => mem_coe.mpr (mem_powerset.mpr hσ.2.1)

section Reductions

variable [DecidableEq W] {A B : Finset W} {x : W}

/-- The link of a vertex `x` in an independence complex is the independence complex on the vertices
that are different from `x` and not adjacent to `x`. -/
theorem link_indPre (hx : x ∈ A) (hB : ∀ y, y ∈ B ↔ y ∈ A ∧ y ≠ x ∧ ¬ H.Adj x y) :
    link (indPre H A) {x} = indPre H B := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, disjoint_singleton_right, union_comm, ← insert_eq]
  constructor
  · rintro ⟨hne, hxσ, -, hA, hind⟩
    refine ⟨hne, fun y hy => (hB y).mpr ⟨hA (mem_insert_of_mem hy), fun h => hxσ (h ▸ hy),
      hind x (mem_insert_self x σ) y (mem_insert_of_mem hy)⟩, fun y hy z hz => ?_⟩
    exact hind y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)
  · rintro ⟨hne, hσ, hind⟩
    refine ⟨hne, fun h => ((hB x).mp (hσ h)).2.1 rfl, insert_nonempty x σ,
      insert_subset hx fun y hy => ((hB y).mp (hσ hy)).1, fun y hy z hz => ?_⟩
    rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
    · exact H.loopless.irrefl _
    · exact ((hB z).mp (hσ hz')).2.2
    · exact fun h => ((hB y).mp (hσ hy')).2.2 h.symm
    · exact hind y hy' z hz'

omit [DecidableEq W] in
/-- The deletion of a vertex `x` in an independence complex is the independence complex on the other
vertices. -/
theorem deletion_indPre (hB : ∀ y, y ∈ B ↔ y ∈ A ∧ y ≠ x) :
    deletion (indPre H A) {x} = indPre H B := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, singleton_subset_iff]
  constructor
  · rintro ⟨⟨hne, hA, hind⟩, hx⟩
    exact ⟨hne, fun y hy => (hB y).mpr ⟨hA hy, fun h => hx (h ▸ hy)⟩, hind⟩
  · rintro ⟨hne, hB', hind⟩
    exact ⟨⟨hne, fun y hy => ((hB y).mp (hB' hy)).1, hind⟩, fun h => ((hB x).mp (hB' h)).2 rfl⟩

/-- An independence complex with a vertex without neighbours is collapsible. -/
theorem collapsible_indPre (hx : x ∈ A) (h : ∀ y ∈ A, ¬ H.Adj x y) : Collapsible (indPre H A) :=
  (isCone_indPre hx h).collapsible (finite_faces_indPre A)

/-- **Removing a dominated vertex.** If `u ≠ v` and every neighbour of `u` in `A` is a neighbour of
`v`, the independence complex on `A` collapses to the independence complex on `A ∖ {v}`. -/
theorem collapsesTo_indPre_erase {u v : W} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (h : ∀ y ∈ A, H.Adj u y → H.Adj v y) :
    CollapsesTo (indPre H A) (indPre H (A.erase v)) := by
  classical
  have hdel : deletion (indPre H A) {v} = indPre H (A.erase v) :=
    deletion_indPre fun y => by rw [mem_erase, and_comm]
  rw [← hdel]
  refine Nerve.collapsesTo_deletion_singleton_of_collapsible_link ?_
  rw [link_indPre (B := A.filter fun y => y ≠ v ∧ ¬ H.Adj v y) hv fun y => mem_filter]
  refine collapsible_indPre (x := u) (mem_filter.mpr ⟨hu, huv, fun hvu => ?_⟩) fun y hy hy' => ?_
  · exact H.loopless.irrefl v (h v hv hvu.symm)
  · exact (mem_filter.mp hy).2.2 (h y (mem_filter.mp hy).1 hy')

end Reductions

/-! ### Paths -/

/-- The vertices `f 0, …, f (n - 1)` are different, and two of them are adjacent if and only if they
are consecutive. -/
def IsInducedPath (H : SimpleGraph W) (f : ℕ → W) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, (f i = f j → i = j) ∧ (H.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i)

namespace IsInducedPath

variable {f : ℕ → W} {n k : ℕ}

theorem mono (h : IsInducedPath H f n) {m : ℕ} (hm : m ≤ n) : IsInducedPath H f m :=
  fun i hi j hj => h i (hi.trans_le hm) j (hj.trans_le hm)

theorem shift {m : ℕ} (h : IsInducedPath H f (n + m)) : IsInducedPath H (fun i => f (i + m)) n :=
  fun i hi j hj => by
    obtain ⟨h₁, h₂⟩ := h (i + m) (by omega) (j + m) (by omega)
    exact ⟨fun e => by have := h₁ e; omega, h₂.trans (by omega)⟩

variable [DecidableEq W]

/-- The first step for a path with `n + 3` vertices: the vertex `f 2` is removed by collapses. In
the complex that remains, the link of `f 1` is the independence complex of the path from `f 3`, and
the deletion of `f 1` is collapsible. -/
theorem step (h : IsInducedPath H f (n + 3)) :
    ∃ A : Finset W, CollapsesTo (indPre H ((range (n + 3)).image f)) (indPre H A) ∧
      ({f 1} : Finset W) ∈ indPre H A ∧
      link (indPre H A) {f 1} = indPre H ((range n).image fun i => f (i + 3)) ∧
      Collapsible (deletion (indPre H A) {f 1}) := by
  have hmem : ∀ i < n + 3, f i ∈ (range (n + 3)).image f := fun i hi =>
    mem_image_of_mem f (mem_range.mpr hi)
  have hne : ∀ i < n + 3, ∀ j < n + 3, i ≠ j → f i ≠ f j := fun i hi j hj hij e =>
    hij ((h i hi j hj).1 e)
  have hA : ∀ y, y ∈ ((range (n + 3)).image f).erase (f 2) ↔ ∃ i < n + 3, i ≠ 2 ∧ f i = y := by
    intro y
    rw [mem_erase, mem_image]
    constructor
    · rintro ⟨hy, i, hi, rfl⟩
      exact ⟨i, mem_range.mp hi, fun e => hy (e ▸ rfl), rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      exact ⟨hne i hi 2 (by omega) hi', i, mem_range.mpr hi, rfl⟩
  have h₁ : f 1 ∈ ((range (n + 3)).image f).erase (f 2) := (hA _).mpr ⟨1, by omega, by omega, rfl⟩
  refine ⟨((range (n + 3)).image f).erase (f 2), ?_, ?_, ?_, ?_⟩
  · refine collapsesTo_indPre_erase (hmem 0 (by omega)) (hmem 2 (by omega))
      (hne 0 (by omega) 2 (by omega) (by omega)) fun y hy hy' => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hi := mem_range.mp hi
    have := (h 0 (by omega) i hi).2.mp hy'
    exact (h 2 (by omega) i hi).2.mpr (by omega)
  · refine ⟨singleton_nonempty _, singleton_subset_iff.mpr h₁, fun x hx y hy => ?_⟩
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact H.loopless.irrefl _
  · refine link_indPre h₁ fun y => ?_
    rw [hA, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi := mem_range.mp hi
      exact ⟨⟨i + 3, by omega, by omega, rfl⟩, hne _ (by omega) 1 (by omega) (by omega),
        fun e => by have := (h 1 (by omega) (i + 3) (by omega)).2.mp e; omega⟩
    · rintro ⟨⟨i, hi, hi', rfl⟩, hi₁, hadj⟩
      have h₀ : i ≠ 1 := fun e => hi₁ (e ▸ rfl)
      have : ¬ (1 + 1 = i ∨ i + 1 = 1) := fun e => hadj ((h 1 (by omega) i hi).2.mpr e)
      exact ⟨i - 3, mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩
  · rw [deletion_indPre (B := (((range (n + 3)).image f).erase (f 2)).erase (f 1)) fun y => by
      rw [mem_erase (a := y) (b := f 1), and_comm]]
    refine collapsible_indPre (x := f 0) (mem_erase.mpr ⟨hne 0 (by omega) 1 (by omega) (by omega),
      (hA _).mpr ⟨0, by omega, by omega, rfl⟩⟩) fun y hy hy' => ?_
    obtain ⟨hy₁, hy⟩ := mem_erase.mp hy
    obtain ⟨i, hi, -, rfl⟩ := (hA _).mp hy
    have := (h 0 (by omega) i hi).2.mp hy'
    exact hy₁ (by rw [show i = 1 by omega])

/-- **Paths with `3k + 1` vertices.** The independence complex is collapsible. -/
theorem collapsible (h : IsInducedPath H f (3 * k + 1)) :
    Collapsible (indPre H ((range (3 * k + 1)).image f)) := by
  induction k generalizing f with
  | zero =>
    refine collapsible_indPre (x := f 0) (mem_image_of_mem f (by simp)) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [show i = 0 by simpa using hi]
    exact H.loopless.irrefl _
  | succ k ih =>
    obtain ⟨A, h₁, -, h₂, h₃⟩ := h.step
    refine Collapsible.of_collapsesTo (h₁.trans
      (Nerve.collapsesTo_deletion_singleton_of_collapsible_link ?_)) h₃
    rw [h₂]
    exact ih (IsInducedPath.shift (n := 3 * k + 1) h)

omit [DecidableEq W] in
/-- The independence complex on the empty set has no faces. -/
theorem indPre_empty : indPre H ∅ = ⊥ :=
  bot_unique fun _ hσ => (hσ.1.ne_empty (subset_empty.mp hσ.2.1)).elim

/-- **Paths with `3k + 2` or `3k + 3` vertices.** The independence complex has an acyclic matching
with one critical vertex and one critical face of dimension `k`. -/
theorem hasSphereMatching (hn : n = 3 * k + 2 ∨ n = 3 * k + 3) (h : IsInducedPath H f n) :
    HasSphereMatching (indPre H ((range n).image f)) k 1 := by
  induction k generalizing f n with
  | zero =>
    rcases hn with rfl | rfl
    · have h₀ := h 0 (by omega) 1 (by omega)
      have h₁ : f 1 ∈ (range 2).image f := mem_image_of_mem f (by simp)
      have hi : ∀ y, y ∈ (range 2).image f ↔ y = f 0 ∨ y = f 1 := fun y => by
        rw [mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi := mem_range.mp hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          exacts [Or.inl rfl, Or.inr rfl]
        · rintro (rfl | rfl)
          exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
      have h01 : H.Adj (f 0) (f 1) := h₀.2.mpr (by omega)
      refine HasSphereMatching.of_link_eq_bot (x := f 1) (γ := 0)
        ⟨singleton_nonempty _, singleton_subset_iff.mpr h₁, fun x hx y hy => ?_⟩ ?_ ?_
      · rw [mem_singleton.mp hx, mem_singleton.mp hy]
        exact H.loopless.irrefl _
      · rw [link_indPre (B := ∅) h₁, indPre_empty]
        refine fun y => iff_of_false (notMem_empty y) ?_
        rintro ⟨hy, hy₁, hy₂⟩
        rcases (hi y).mp hy with rfl | rfl
        exacts [hy₂ h01.symm, hy₁ rfl]
      · rw [deletion_indPre (B := {f 0}) fun y => ?_]
        · exact .of_collapsible (collapsible_indPre (mem_singleton_self _) fun y hy => by
            rw [mem_singleton.mp hy]
            exact H.loopless.irrefl _) 0
        · rw [mem_singleton, hi]
          refine ⟨fun e => ⟨Or.inl e, e ▸ h01.ne⟩, fun e => e.1.resolve_right e.2⟩
    · obtain ⟨A, h₁, hv, h₂, h₃⟩ := step (n := 0) h
      refine .of_collapsesTo h₁ (HasSphereMatching.of_link_eq_bot (γ := 0) hv ?_
        (.of_collapsible h₃ 0))
      rw [h₂, range_zero, image_empty, indPre_empty]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨A, h₁, -, h₂, h₃⟩ := h.step
    refine .of_collapsesTo h₁ (HasSphereMatching.of_link_deletion (β := 1) (γ := 0) ?_
      (.of_collapsible h₃ (k + 1)))
    rw [h₂]
    exact ih (by omega) h.shift

/-- The independence complex of a path collapses to the subcomplex on the vertices `f i` with
`i % 3 ≠ 2`. -/
theorem collapsesTo_mod (h : IsInducedPath H f n) :
    CollapsesTo (indPre H ((range n).image f))
      (indPre H (((range n).filter fun i => i % 3 ≠ 2).image f)) := by
  have key : ∀ m, CollapsesTo (indPre H ((range n).image f))
      (indPre H (((range n).filter fun i => i % 3 = 2 → 3 * m ≤ i).image f)) := by
    intro m
    induction m with
    | zero =>
      rw [filter_true_of_mem fun i _ _ => by omega]
    | succ m ih =>
      by_cases hm : 3 * m + 2 < n
      · refine ih.trans ?_
        have hmem : ∀ y, y ∈ ((range n).filter fun i => i % 3 = 2 → 3 * m ≤ i).image f ↔
            ∃ i < n, (i % 3 = 2 → 3 * m ≤ i) ∧ f i = y := fun y => by
          simp only [mem_image, mem_filter, mem_range, and_assoc]
        have e : ((range n).filter fun i => i % 3 = 2 → 3 * (m + 1) ≤ i).image f =
            (((range n).filter fun i => i % 3 = 2 → 3 * m ≤ i).image f).erase (f (3 * m + 2)) := by
          ext y
          rw [mem_erase, hmem]
          simp only [mem_image, mem_filter, mem_range, and_assoc]
          constructor
          · rintro ⟨i, hi, hi', rfl⟩
            refine ⟨fun e => ?_, i, hi, fun h => by have := hi' h; omega, rfl⟩
            have := (h i hi _ hm).1 e
            omega
          · rintro ⟨hy, i, hi, hi', rfl⟩
            have : i ≠ 3 * m + 2 := fun e => hy (e ▸ rfl)
            exact ⟨i, hi, fun h => by have := hi' h; omega, rfl⟩
        rw [e]
        refine collapsesTo_indPre_erase (u := f (3 * m))
          ((hmem _).mpr ⟨3 * m, by omega, by omega, rfl⟩)
          ((hmem _).mpr ⟨3 * m + 2, hm, by omega, rfl⟩) (fun e => ?_) fun y hy hy' => ?_
        · have := (h (3 * m) (by omega) _ hm).1 e
          omega
        · obtain ⟨i, hi, hi', rfl⟩ := (hmem _).mp hy
          have := (h (3 * m) (by omega) i hi).2.mp hy'
          exact (h (3 * m + 2) hm i hi).2.mpr (by omega)
      · convert ih using 3
        refine filter_congr fun i hi => ?_
        have := mem_range.mp hi
        exact ⟨fun h h' => by have := h h'; omega, fun h h' => by have := h h'; omega⟩
  convert key n using 3
  refine filter_congr fun i hi => ?_
  have := mem_range.mp hi
  exact ⟨fun h h' => (h h').elim, fun h h' => by have := h h'; omega⟩

/-- The vertex `f (3i + b)` of a path, for the vertex `(i, b)` of the cross-polytope. -/
def crossVertex (f : ℕ → W) (k : ℕ) (p : Fin (k + 1) × Bool) : W :=
  f (3 * p.1 + if p.2 then 1 else 0)

/-- **Collapses to an explicit sphere.** The independence complex of a path with `n = 3k + 2` or
`n = 3k + 3` vertices collapses to the boundary of the cross-polytope of dimension `k + 1` whose
pairs of opposite vertices are `f (3i)`, `f (3i + 1)` for `0 ≤ i ≤ k`. This is the join of `k + 1`
copies of `S⁰`. -/
theorem collapsesTo_crossBoundary (hn : n = 3 * k + 2 ∨ n = 3 * k + 3) (h : IsInducedPath H f n) :
    Function.Injective (crossVertex f k) ∧ CollapsesTo (indPre H ((range n).image f))
      ((Nerve.crossBoundary (k + 1)).map (crossVertex f k)) := by
  have hlt : ∀ p : Fin (k + 1) × Bool, 3 * (p.1 : ℕ) + (if p.2 then 1 else 0) < n := by
    rintro ⟨i, b⟩
    have := i.2
    dsimp only
    split_ifs <;> omega
  have hinj : Function.Injective (crossVertex f k) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ e
    have := (h _ (hlt (i, b)) _ (hlt (j, c))).1 e
    dsimp only at this
    cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this <;>
      first
      | omega
      | exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  refine ⟨hinj, ?_⟩
  convert h.collapsesTo_mod using 1
  refine SetLike.ext fun σ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨s, ⟨hne, hs⟩, rfl⟩
    refine ⟨hne.image _, fun y hy => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨p, -, rfl⟩ := mem_image.mp hy
      refine mem_image_of_mem f (mem_filter.mpr ⟨mem_range.mpr (hlt p), ?_⟩)
      split_ifs <;> omega
    · obtain ⟨⟨i, b⟩, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨j, c⟩, hq, rfl⟩ := mem_image.mp hy
      have := (h _ (hlt (i, b)) _ (hlt (j, c))).2.mp hxy
      dsimp only at this
      cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this
      · omega
      · obtain rfl : i = j := Fin.ext (by omega)
        exact hs i ⟨hp, hq⟩
      · obtain rfl : i = j := Fin.ext (by omega)
        exact hs i ⟨hq, hp⟩
      · omega
  · rintro ⟨hne, hσ, hind⟩
    have hsurj : ∀ y ∈ σ, ∃ p, crossVertex f k p = y := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hσ hy)
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      have hi := mem_range.mp hi
      refine ⟨(⟨i / 3, by omega⟩, decide (i % 3 = 1)), congrArg f ?_⟩
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    have hσ' : (univ.filter fun p => crossVertex f k p ∈ σ).image (crossVertex f k) = σ := by
      ext y
      rw [mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (mem_filter.mp hp).2
      · intro hy
        obtain ⟨p, rfl⟩ := hsurj y hy
        exact ⟨p, mem_filter.mpr ⟨mem_univ p, hy⟩, rfl⟩
    refine ⟨_, ⟨?_, fun i hi => ?_⟩, hσ'⟩
    · rw [← hσ'] at hne
      exact image_nonempty.mp hne
    · refine hind _ (mem_filter.mp hi.1).2 _ (mem_filter.mp hi.2).2 ?_
      exact (h _ (hlt (i, false)) _ (hlt (i, true))).2.mpr (Or.inl rfl)

end IsInducedPath

/-! ### Cycles -/

/-- The vertices `f 0, …, f (n - 1)` are different, and two of them are adjacent if and only if they
are consecutive in the cyclic order. This is used for `n ≥ 3`. -/
def IsInducedCycle (H : SimpleGraph W) (f : ℕ → W) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, (f i = f j → i = j) ∧
    (H.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n))

namespace IsInducedCycle

variable {f : ℕ → W} {n k : ℕ}

/-- A cycle without one vertex is a path. -/
theorem isInducedPath (h : IsInducedCycle H f (n + 1)) : IsInducedPath H f n := fun i hi j hj => by
  obtain ⟨h₁, h₂⟩ := h i (by omega) j (by omega)
  exact ⟨h₁, h₂.trans (by omega)⟩

variable [DecidableEq W]

/-- In a cycle with `n + 3` vertices, the link and the deletion of the last vertex are the
independence complexes of paths with `n` and `n + 2` vertices. -/
theorem step (h : IsInducedCycle H f (n + 3)) :
    ({f (n + 2)} : Finset W) ∈ indPre H ((range (n + 3)).image f) ∧
      link (indPre H ((range (n + 3)).image f)) {f (n + 2)} =
        indPre H ((range n).image fun i => f (i + 1)) ∧
      deletion (indPre H ((range (n + 3)).image f)) {f (n + 2)} =
        indPre H ((range (n + 2)).image f) := by
  have hx : f (n + 2) ∈ (range (n + 3)).image f := mem_image_of_mem f (by simp)
  have hne : ∀ i < n + 3, i ≠ n + 2 → f i ≠ f (n + 2) := fun i hi hij e =>
    hij ((h i hi _ (by omega)).1 e)
  refine ⟨⟨singleton_nonempty _, singleton_subset_iff.mpr hx, fun x hx y hy => ?_⟩,
    link_indPre hx fun y => ?_, deletion_indPre fun y => ?_⟩
  · rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact H.loopless.irrefl _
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

/-- **Cycles with `3k + 4` vertices.** The independence complex collapses to the independence
complex of the path that is obtained by removing one vertex. -/
theorem collapsesTo (h : IsInducedCycle H f (3 * k + 4)) :
    CollapsesTo (indPre H ((range (3 * k + 4)).image f))
      (indPre H ((range (3 * k + 3)).image f)) := by
  obtain ⟨-, h₁, h₂⟩ := step (n := 3 * k + 1) h
  rw [← h₂]
  refine Nerve.collapsesTo_deletion_singleton_of_collapsible_link ?_
  rw [h₁]
  exact (h.isInducedPath.mono (by omega)).shift.collapsible

/-- **Cycles with `3k + 4` vertices.** There is a matching with one critical vertex and one critical
face of dimension `k`. -/
theorem hasSphereMatching_add_four (h : IsInducedCycle H f (3 * k + 4)) :
    HasSphereMatching (indPre H ((range (3 * k + 4)).image f)) k 1 :=
  .of_collapsesTo h.collapsesTo (h.isInducedPath.hasSphereMatching (Or.inr rfl))

/-- **Cycles with `3k + 5` vertices.** There is a matching with one critical vertex and one critical
face of dimension `k + 1`. -/
theorem hasSphereMatching_add_five (h : IsInducedCycle H f (3 * k + 5)) :
    HasSphereMatching (indPre H ((range (3 * k + 5)).image f)) (k + 1) 1 := by
  obtain ⟨-, h₁, h₂⟩ := step (n := 3 * k + 2) h
  refine HasSphereMatching.of_link_deletion (x := f (3 * k + 2 + 2)) (β := 1) (γ := 0)
    (h₁.symm ▸ ?_) (h₂.symm ▸ HasSphereMatching.of_collapsible ?_ (k + 1))
  · exact IsInducedPath.hasSphereMatching (Or.inl rfl) (h.isInducedPath.mono (by omega)).shift
  · exact IsInducedPath.collapsible (k := k + 1) h.isInducedPath

/-- **Cycles with `3k + 3` vertices.** There is a matching with one critical vertex and two critical
faces of dimension `k`. -/
theorem hasSphereMatching_add_three (h : IsInducedCycle H f (3 * k + 3)) :
    HasSphereMatching (indPre H ((range (3 * k + 3)).image f)) k 2 := by
  obtain ⟨hv, h₁, h₂⟩ := step (n := 3 * k) h
  have h₃ : HasSphereMatching (indPre H ((range (3 * k + 2)).image f)) k 1 :=
    IsInducedPath.hasSphereMatching (Or.inl rfl) h.isInducedPath
  cases k with
  | zero =>
    refine HasSphereMatching.of_link_eq_bot hv ?_ (h₂.symm ▸ h₃)
    rw [h₁, range_zero, image_empty, IsInducedPath.indPre_empty]
  | succ k =>
    refine HasSphereMatching.of_link_deletion (β := 1) (γ := 1) (h₁.symm ▸ ?_) (h₂.symm ▸ h₃)
    exact IsInducedPath.hasSphereMatching (Or.inr rfl) (h.isInducedPath.mono (by omega)).shift

end IsInducedCycle

/-! ### The graphs `pathGraph n` and `cycleGraph n` -/

/-- The image of an independence complex under a map that preserves and reflects adjacency. -/
theorem map_indCx [Fintype W] {W' : Type} [DecidableEq W'] {H' : SimpleGraph W'}
    {f : W → W'} (h : ∀ x y, H'.Adj (f x) (f y) ↔ H.Adj x y) :
    (indCx H).toPreAbstractSimplicialComplex.map f = indPre H' (univ.image f) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨s, ⟨hne, hs⟩, rfl⟩
    refine ⟨hne.image f, image_subset_image (subset_univ s), fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    rw [h]
    exact hs x hx' y hy'
  · rintro ⟨hne, hσ, hind⟩
    obtain ⟨s, -, rfl⟩ := subset_image_iff.mp hσ
    refine ⟨s, ⟨image_nonempty.mp hne, fun x hx y hy => ?_⟩, rfl⟩
    rw [← h]
    exact hind _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)

theorem isInducedPath_pathGraph (n : ℕ) :
    IsInducedPath (SimpleGraph.pathGraph (n + 1)) (Fin.ofNat (n + 1)) (n + 1) := by
  intro i hi j hj
  rw [SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj]
  exact ⟨id, Iff.rfl⟩

theorem isInducedCycle_cycleGraph (n : ℕ) :
    IsInducedCycle (SimpleGraph.cycleGraph (n + 3)) (Fin.ofNat (n + 3)) (n + 3) := by
  intro i hi j hj
  have hi' : (Fin.ofNat (n + 3) i : ℕ) = i := Nat.mod_eq_of_lt hi
  have hj' : (Fin.ofNat (n + 3) j : ℕ) = j := Nat.mod_eq_of_lt hj
  refine ⟨fun e => by rw [← hi', ← hj', e], ?_⟩
  have key (a b : Fin (n + 3)) :
      (a - b).val = if (b : ℕ) ≤ a then (a : ℕ) - b else n + 3 + a - b := by
    have ha := a.2
    have hb := b.2
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SimpleGraph.cycleGraph_adj', key, key, hi', hj']
  split_ifs <;> omega

theorem image_ofNat_range (n : ℕ) :
    (range (n + 1)).image (Fin.ofNat (n + 1)) = (univ : Finset (Fin (n + 1))) :=
  eq_univ_of_forall fun i => mem_image.mpr
    ⟨i, mem_range.mpr i.2, Fin.ext (Nat.mod_eq_of_lt i.2)⟩

section HomotopyTypes

variable [Fintype W] {d β : ℕ}

/-- The realization of the independence complex of a finite graph is homeomorphic to the polyhedron
of the independence complex on the set of all vertices. -/
theorem nonempty_homeomorph_poly_indPre_univ (H : SimpleGraph W) :
    Nonempty ((indCx H).Realization ≃ₜ Nerve.Poly (indPre H univ)) := by
  rw [indPre_univ]
  exact ⟨Nerve.realizationHomeomorph _⟩

theorem nonempty_homotopyEquiv_sphere_indCx (h : HasSphereMatching (indPre H univ) d 1) :
    Nonempty ((indCx H).Realization ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_poly_indPre_univ H
  obtain ⟨f⟩ := h.nonempty_homotopyEquiv_sphere (finite_faces_indPre _)
  exact ⟨e.toHomotopyEquiv.trans f⟩

theorem nonempty_homotopyEquiv_sphereBouquet_indCx (h : HasSphereMatching (indPre H univ) d β) :
    Nonempty ((indCx H).Realization ≃ₕ TopCat.sphereBouquet β d) := by
  obtain ⟨e⟩ := nonempty_homeomorph_poly_indPre_univ H
  obtain ⟨f⟩ := h.nonempty_homotopyEquiv_sphereBouquet (finite_faces_indPre _)
  exact ⟨e.toHomotopyEquiv.trans f⟩

end HomotopyTypes

/-- The independence complex of a path with `3k + 1` vertices is collapsible. -/
theorem collapsible_pathGraph (k : ℕ) :
    Collapsible (indCx (SimpleGraph.pathGraph (3 * k + 1))).toPreAbstractSimplicialComplex := by
  rw [← indPre_univ, ← image_ofNat_range]
  exact (isInducedPath_pathGraph (3 * k)).collapsible

/-- The independence complex of a path with `3k + 1` vertices is contractible. -/
theorem contractibleSpace_pathGraph (k : ℕ) :
    ContractibleSpace (indCx (SimpleGraph.pathGraph (3 * k + 1))).Realization :=
  (CollapsesTo.refl _).contractibleSpace_realization (collapsible_pathGraph k)

theorem hasSphereMatching_pathGraph {n k : ℕ} (hn : n = 3 * k + 2 ∨ n = 3 * k + 3) :
    HasSphereMatching (indPre (SimpleGraph.pathGraph n) univ) k 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← image_ofNat_range]
  exact (isInducedPath_pathGraph n).hasSphereMatching hn

/-- **Independence complexes of paths.** For a path with `3k + 2` or `3k + 3` vertices the
independence complex is homotopy equivalent to the sphere of dimension `k`. -/
theorem nonempty_homotopyEquiv_sphere_pathGraph {n k : ℕ} (hn : n = 3 * k + 2 ∨ n = 3 * k + 3) :
    Nonempty ((indCx (SimpleGraph.pathGraph n)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  nonempty_homotopyEquiv_sphere_indCx (hasSphereMatching_pathGraph hn)

theorem hasSphereMatching_cycleGraph {n k : ℕ} (hn : n = 3 * k + 2 ∨ n = 3 * k + 4) :
    HasSphereMatching (indPre (SimpleGraph.cycleGraph n) univ) k 1 := by
  rcases hn with rfl | rfl
  · cases k with
    | zero =>
      have : SimpleGraph.cycleGraph 2 = SimpleGraph.pathGraph 2 := by
        rw [SimpleGraph.pathGraph_two_eq_top]
        exact SimpleGraph.cycleGraph_two_eq_top
      change HasSphereMatching (indPre (SimpleGraph.cycleGraph 2) univ) 0 1
      rw [this]
      exact hasSphereMatching_pathGraph (Or.inl rfl)
    | succ k =>
      rw [← image_ofNat_range]
      exact (isInducedCycle_cycleGraph (3 * k + 2)).hasSphereMatching_add_five
  · rw [← image_ofNat_range]
    exact (isInducedCycle_cycleGraph (3 * k + 1)).hasSphereMatching_add_four

/-- **Independence complexes of cycles**, the case in which the number of vertices is not divisible
by `3`. For a cycle with `3k + 2` or `3k + 4` vertices the independence complex is homotopy
equivalent to the sphere of dimension `k`. -/
theorem nonempty_homotopyEquiv_sphere_cycleGraph {n k : ℕ} (hn : n = 3 * k + 2 ∨ n = 3 * k + 4) :
    Nonempty ((indCx (SimpleGraph.cycleGraph n)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  nonempty_homotopyEquiv_sphere_indCx (hasSphereMatching_cycleGraph hn)

theorem hasSphereMatching_cycleGraph_two (k : ℕ) :
    HasSphereMatching (indPre (SimpleGraph.cycleGraph (3 * k + 3)) univ) k 2 := by
  rw [← image_ofNat_range]
  exact (isInducedCycle_cycleGraph (3 * k)).hasSphereMatching_add_three

/-- **Independence complexes of cycles**, the case in which the number of vertices is divisible by
`3`. For a cycle with `3k + 3` vertices the independence complex is homotopy equivalent to a wedge
of two spheres of dimension `k`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_cycleGraph (k : ℕ) :
    Nonempty ((indCx (SimpleGraph.cycleGraph (3 * k + 3))).Realization ≃ₕ
      TopCat.sphereBouquet 2 k) :=
  nonempty_homotopyEquiv_sphereBouquet_indCx (hasSphereMatching_cycleGraph_two k)

/-! ### The inclusion of a path in a cycle -/

/-- The path with `n + 2` vertices as an induced subgraph of the cycle with `n + 3` vertices. -/
theorem cycleGraph_adj_castSucc {n : ℕ} (x y : Fin (n + 2)) :
    (SimpleGraph.cycleGraph (n + 3)).Adj x.castSucc y.castSucc ↔
      (SimpleGraph.pathGraph (n + 2)).Adj x y := by
  have hx : Fin.ofNat (n + 3) x = x.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hy : Fin.ofNat (n + 3) y = y.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have := ((isInducedCycle_cycleGraph n).isInducedPath x x.2 y y.2).2
  rw [hx, hy] at this
  rw [this, SimpleGraph.pathGraph_adj]

/-- The simplicial map of independence complexes that is induced by the inclusion of the path with
`n + 2` vertices in the cycle with `n + 3` vertices. -/
def pathToCycle (n : ℕ) :
    SimplicialMap (indCx (SimpleGraph.pathGraph (n + 2))).toPreAbstractSimplicialComplex
      (indCx (SimpleGraph.cycleGraph (n + 3))).toPreAbstractSimplicialComplex where
  toFun := Fin.castSucc
  map_face' σ hσ := by
    refine ⟨hσ.1.image _, fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    rw [cycleGraph_adj_castSucc]
    exact hσ.2 x hx' y hy'

/-- The independence complex of the cycle with `3k + 4` vertices collapses to the image of the
independence complex of the path with `3k + 3` vertices. -/
theorem collapsesTo_map_pathToCycle (k : ℕ) :
    CollapsesTo (indCx (SimpleGraph.cycleGraph (3 * k + 4))).toPreAbstractSimplicialComplex
      ((indCx (SimpleGraph.pathGraph (3 * k + 3))).toPreAbstractSimplicialComplex.map
        (pathToCycle (3 * k + 1))) := by
  have e : (range (3 * k + 3)).image (Fin.ofNat (3 * k + 4)) =
      (univ : Finset (Fin (3 * k + 3))).image Fin.castSucc := by
    rw [← image_ofNat_range, image_image]
    refine image_congr fun i hi => Fin.ext ?_
    have hi := mem_range.mp hi
    change i % (3 * k + 4) = i % (3 * k + 3)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  have h : (pathToCycle (3 * k + 1) : Fin (3 * k + 3) → Fin (3 * k + 4)) = Fin.castSucc := rfl
  rw [h, map_indCx cycleGraph_adj_castSucc, ← e, ← indPre_univ,
    ← image_ofNat_range]
  exact (isInducedCycle_cycleGraph (3 * k + 1)).collapsesTo

/-- **The inclusion of a path in a cycle.** The inclusion of the path with `3k + 3` vertices in the
cycle with `3k + 4` vertices induces a homotopy equivalence of the independence complexes. -/
theorem exists_homotopyEquiv_pathToCycle (k : ℕ) :
    ∃ e : (indCx (SimpleGraph.pathGraph (3 * k + 3))).Realization ≃ₕ
        (indCx (SimpleGraph.cycleGraph (3 * k + 4))).Realization,
      e.toFun = (pathToCycle (3 * k + 1)).realizationMap :=
  exists_homotopyEquiv_realizationMap_of_collapsesTo _ (Fin.castSucc_injective _)
    (collapsesTo_map_pathToCycle k)

/-- The inclusion of the path with `3k + 3` vertices in the cycle with `3k + 4` vertices induces
isomorphisms of the singular homology groups of the independence complexes. -/
theorem bijective_singularHomologyMap_pathToCycle (R : Type) [CommRing R] (k m : ℕ) :
    Function.Bijective ((pathToCycle (3 * k + 1)).realizationMap.singularHomologyMap R m) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_pathToCycle k
  rw [← he]
  exact e.bijective_singularHomologyMap R m

end IndCx

end TopComb
