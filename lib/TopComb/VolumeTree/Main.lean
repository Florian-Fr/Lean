module

public import TopComb.VolumeTree.Trees
public import TopComb.PersistentVolume.Barcode
public import TopComb.Polytope.Triangulation

/-!
# Persistence trees in a triangulation of a convex set

Condition 6 and Theorems 7–9 of I. Obayashi, arXiv:1712.05103. The geometric
hypothesis is used just to bound the number of facets incident with each ridge.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}

open PreAbstractSimplicialComplex TopComb.PersistenceModules

omit [LinearOrder V] in
/-- In a geometric triangulation of affine dimension `q + 1`, every ridge has
at most two sides. Even a subcomplex satisfies the required bound. -/
theorem thin_of_triangulation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Geometry.SimplicialComplex ℝ E)
    (hd : Module.finrank ℝ (vectorSpan ℝ T.space) = q + 1)
    (f : V ↪ E) [DecidableEq E]
    (hf : ∀ s ∈ K, s.image f ∈ T.faces) : Thin K q := by
  intro b
  have hr : T.toPreAbstractSimplicialComplex.IsRidge (q + 1) (b.val.val.image f) :=
    isRidge_iff.mpr ⟨hf _ b.val.property, by rw [Finset.card_image_of_injective _ f.injective,
      b.property]⟩
  refine le_trans (Set.encard_le_encard_of_injOn
    (f := fun d : K.RealizationCell (q + 1) => d.val.val.image f) ?_ ?_)
    (Polytope.Triangulation.encard_incidentFacets_le_two hd hr)
  · intro d h
    exact mem_incidentFacets_iff.mpr ⟨hf _ d.val.property, Finset.image_mono f h,
      by rw [Finset.card_image_of_injective _ f.injective, d.property]⟩
  · intro d _ e _ he
    exact Subtype.ext (Subtype.ext (Finset.image_injective f.injective he))

/-- Every pair of distinct endpoints has precisely the prescribed incidence.
In particular a boundary ridge uses one top simplex and the exterior. -/
theorem Dual.incidence (D : Dual X q) (b : K.RealizationCell q)
    (d : K.RealizationCell (q + 1)) :
    b.val.val ⊆ d.val.val ↔
      ¬ (D.left b = inside X d ↔ D.right b = inside X d) := by
  have hr (x : Node X q) :
      read (single d (1 : ZMod 2)) x = if x = inside X d then 1 else 0 := by
    rcases node_cases x with rfl | ⟨a, rfl⟩
    · simp [(inside_lt_outside X d).ne']
    · simp [inside_injective.eq_iff, single_apply, eq_comm]
  rw [← boundaryCell_apply_ne_zero_iff (ZMod 2), ← boundary_single_one, D.row, hr, hr]
  split <;> split <;> simp_all [CharTwo.add_self_eq_zero]

variable [Fintype V]

/-- Edges of Algorithm 3 describe the finite bars of any interval decomposition. -/
theorem Dual.finite_bar_iff (D : Dual X q) {A : Type*} {I : A → Set P}
    (h : IntervalDecomposition (X.diagram (ZMod 2) q) I) {s t : P} (hst : s < t) :
    (∃ i, I i = Set.Ico s t) ↔ ∃ (b : K.RealizationCell q) (d : K.RealizationCell (q + 1)), ∃ y,
      (b, inside X d, y) ∈ D.tree.edges ∧ X.time b = s ∧ X.time d = t := by
  rw [Filtration.finite_bar_iff h hst]
  constructor
  · rintro ⟨b, d, hp, hb, hd⟩
    obtain ⟨y, hy⟩ := D.paired_iff.mp hp
    exact ⟨_, _, y, hy, hb, hd⟩
  · rintro ⟨b, d, y, hy, hb, hd⟩
    have hp := D.paired_iff.mpr ⟨_, hy⟩
    exact ⟨⟨_, hp.positive⟩, _, hp, hb, hd⟩

end TopComb.VolumeTree
