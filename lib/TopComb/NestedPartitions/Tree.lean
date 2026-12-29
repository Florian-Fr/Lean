module

public import TopComb.NestedPartitions.Refinement

/-!
# Nested convex partitions

Theorem 1.5 of McCourt, McGinnis and Zerbib, arXiv:2612.18899.
The sum type of the child leaf sets indexes the leaves of each subtree.
A node carries its own family of convex partitions.
-/

@[expose] public section

open MeasureTheory Set TopComb.ManyMeasures

namespace TopComb.NestedPartitions

variable {ι : Type} {β : ι → Type}

/-- Intersect each region with all regions of its chosen refinement. -/
def cells (C : ι → Set Plane) (D : ∀ i, β i → Set Plane) (p : Σ i, β i) :=
  C p.1 ∩ D p.1 p.2

theorem partition_cells {C : ι → Set Plane} {D : ∀ i, β i → Set Plane}
    (hc : IsConvexPartition C) (hd : ∀ i, IsConvexPartition (D i))
    {μ : Measure Plane} (hμ : μ ≪ volume) (hp : ∀ p, 0 < μ.real (cells C D p)) :
    IsConvexPartition (cells C D) where
  isClosed p := (hc.isClosed _).inter ((hd _).isClosed _)
  convex p := (hc.convex _).inter ((hd _).convex _)
  interior_nonempty p :=
    interior_of_mass hμ ((hc.convex _).inter ((hd _).convex _)) (hp p)
  iUnion_eq := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, C i by rw [hc.iUnion_eq]; trivial)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, D i j by rw [(hd i).iUnion_eq]; trivial)
    exact mem_iUnion.mpr ⟨⟨i,j⟩, hi, hj⟩
  disjoint_interior := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hn
    by_cases he : i = k
    · subst k
      have hne : j ≠ l := fun e => hn (congrArg (Sigma.mk i) e)
      exact ((hd i).disjoint_interior hne).mono (interior_mono inter_subset_right)
        (interior_mono inter_subset_right)
    · exact (hc.disjoint_interior he).mono (interior_mono inter_subset_left)
        (interior_mono inter_subset_left)

/-- All partitions obtained by first cutting with `F`, then using a
partition from `G i` inside piece `i`. -/
def refineFamily (F : Family ι) (G : ∀ i, Family (β i)) : Family (Σ i, β i) :=
  {P | ∃ C ∈ F, IsConvexPartition C ∧ ∃ D : ∀ i, β i → Set Plane,
    (∀ i, D i ∈ G i ∧ IsConvexPartition (D i)) ∧ P = cells C D}

/-- Closure under simultaneous refinement with arbitrary finite label sets.
The mass at each parent is the sum over its leaf labels. -/
theorem Full.refine [Fintype ι] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    {F : Family ι} {G : ∀ i, Family (β i)} (hf : Full F) (hg : ∀ i, Full (G i)) :
    Full (refineFamily F G) := by
  intro μ hprob hμ hb a ha hs
  let b (i : ι) := ∑ j, a ⟨i, j⟩
  have hp (i : ι) : 0 < b i := Finset.sum_pos (fun _ _ => ha _) Finset.univ_nonempty
  obtain ⟨C, hC, hc, hm⟩ := hf μ hμ hb b hp ((Fintype.sum_sigma a).symm.trans hs)
  have he (i : ι) := (hg i).cut hμ hb (hc.isClosed i).measurableSet
    (show 0 < μ.real (C i) by rw [hm]; exact hp i) (fun j => a ⟨i,j⟩)
      (fun _ => ha _) (hm i).symm
  choose D hD hpart heq using he
  have hr : ∀ p, μ.real (cells C D p) = a p := fun p => heq _ _
  exact ⟨cells C D, ⟨C, hC, hc, D, fun i => ⟨hD i, hpart i⟩, rfl⟩,
    partition_cells hc hpart hμ (fun p => by rw [hr]; exact ha p), hr⟩

/-- A single leaf requires no cuts. -/
def trivialFamily : Family Unit := {fun _ => univ}

theorem full_trivial : Full trivialFamily := by
  intro μ hprob _ _ a _ hs
  refine ⟨fun _ => univ, rfl, ⟨fun _ => isClosed_univ, fun _ => convex_univ,
    fun _ => by simp, iUnion_const _, fun i j h => (h (Subsingleton.elim i j)).elim⟩, ?_⟩
  intro i
  simpa [measureReal_def, eq_comm] using hs

/-- A finite rooted tree of families indexed by its leaves. At each
internal vertex `ι` labels the children and `β i` labels the leaves below
child `i`. Distinct children may carry unrelated families and arities. -/
inductive Tree : (ι : Type) → [Fintype ι] → Family ι → Prop where
  | leaf : Tree Unit trivialFamily
  | branch {ι : Type} [Fintype ι] [Nonempty ι] {β : ι → Type}
      [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] {F : Family ι} {G : ∀ i, Family (β i)}
      (root : Full F) (children : ∀ i, Tree (β i) (G i)) :
      Tree (Σ i, β i) (refineFamily F G)

/-- **Theorem 1.5 of arXiv:2612.18899.** Every positive mass vector on
the leaves is attained by a nested convex partition from the given families. -/
theorem Tree.prescribe [Fintype ι] {F : Family ι} (t : Tree ι F) : Full F := by
  induction t with
  | leaf => exact full_trivial
  | branch root _ ih => exact root.refine ih

end TopComb.NestedPartitions
