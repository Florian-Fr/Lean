module

public import TopComb.Index.GroupGenus

@[expose] public section

/-!
# Open slices and finite genus for free finite-group actions

For a free action of a finite group on a Hausdorff space, every point lies in an open slice
(`exists_isOpenSlice_mem`): separate the point from its finitely many translates. No compactness
is needed for this local statement. On a compact Hausdorff space, a finite subcover then shows
that Schwarz genus is finite exactly when the action is free. The empty space and the trivial
group are included. Freeness is PaperLib's `IsFreeAction`.

This is the compact case of A. S. Schwarz's genus of a principal covering, *The genus of a fiber
space*, Amer. Math. Soc. Transl. (2) 55 (1966). It is an elementary compactness consequence for
the finite-group genus of Blagojević–Karasev, arXiv:1211.5003, Definition 2.1.
-/

noncomputable section

open Set Topology

namespace TopComb.GroupGenus

variable {G : Type*} [Group G] [Finite G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- For a free action of a finite group on a Hausdorff space, every point lies in an open slice.
The slice is the intersection, over the nonidentity `g`, of a neighborhood `U_g` of `x` and the
inverse image under `g` of a neighborhood of `g • x` disjoint from `U_g`. -/
theorem exists_isOpenSlice_mem [T2Space X] [ContinuousConstSMul G X]
    (hfree : IsFreeAction G X) (x : X) : ∃ V : Set X, IsOpenSlice G V ∧ x ∈ V := by
  classical
  have hsep : ∀ g : G, ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ g • x ∈ W ∧
      (g ≠ 1 → Disjoint U W) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _, fun h => (h hg).elim⟩
    · have hne : x ≠ g • x := fun h => hg (hfree h.symm)
      obtain ⟨U, W, hU, hW, hxU, hxW, hUW⟩ := t2_separation hne
      exact ⟨U, W, hU, hW, hxU, hxW, fun _ => hUW⟩
  choose U W hU hW hxU hxW hUW using hsep
  refine ⟨⋂ g : G, (U g ∩ (fun y : X => g • y) ⁻¹' W g), ⟨?_, ?_⟩, ?_⟩
  · exact isOpen_iInter_of_finite fun g =>
      (hU g).inter ((hW g).preimage (continuous_const_smul g))
  · intro g y hy hgy
    by_contra hg
    have h1 : g • y ∈ W g := (mem_iInter.mp hy g).2
    have h2 : g • y ∈ U g := (mem_iInter.mp hgy g).1
    exact Set.disjoint_left.mp (hUW g hg) h2 h1
  · exact mem_iInter.mpr fun g => ⟨hxU g, hxW g⟩

variable [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]

/-- A free continuous action of a finite group on a compact Hausdorff space admits a finite
cover by translates of open slices. This is a compactness consequence for the genus of
arXiv:1211.5003, Definition 2.1. -/
theorem exists_genusLE_of_free (hfree : IsFreeAction G X) : ∃ n, GenusLE G X n := by
  classical
  choose U hs hx using exists_isOpenSlice_mem hfree
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hs x).1) (by
    intro x _
    exact mem_iUnion.mpr ⟨x, hx x⟩)
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun i => U (e i), fun i => hs _, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
  refine ⟨e.symm ⟨y, hyt⟩, 1, ?_⟩
  simpa using hxy

/-- Schwarz genus is finite for a compact Hausdorff free finite-group action, by compactness
and the slice definition of genus (arXiv:1211.5003, Definition 2.1). -/
theorem genus_lt_top_of_free (hfree : IsFreeAction G X) : genus G X < ⊤ :=
  genus_lt_top_iff.mpr (exists_genusLE_of_free hfree)

/-- For a continuous finite-group action on a compact Hausdorff space, Schwarz genus is finite
if and only if the action is free. This includes the empty space and the trivial group; see
the finite-group genus of arXiv:1211.5003, Definition 2.1. -/
theorem genus_lt_top_iff_free : genus G X < ⊤ ↔ IsFreeAction G X := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := genus_lt_top_iff.mp h
    exact hn.isFreeAction
  · exact genus_lt_top_of_free

end TopComb.GroupGenus
