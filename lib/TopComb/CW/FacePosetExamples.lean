module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TopComb.CW.BarycentricSubdivision
public import TopComb.CW.Hemispheres
public import TopComb.Nerve.FiberLemma

/-!
# Face posets of simplicial complexes and of spheres

* The realization of an abstract simplicial complex `K` is a regular CW complex, and its face poset
  is the poset of the faces of `K` (`TopComb.CW.realizationFaceOrderIso`).
* The proper nonempty subsets of a set with `n + 2` elements form the face poset of the boundary of
  the simplex of dimension `n + 1`. Hence the order complex of this poset is a sphere of
  dimension `n` (`TopComb.CW.orderComplexProperSubsetsHomeomorphSphere`).
* The sphere of dimension `n` is a regular CW complex with two cells in every dimension `i ≤ n`,
  the hemispheres of the great sphere of dimension `i`. Its face poset consists of `n + 1` levels
  with two elements each, where every element is larger than all elements of the lower levels. Hence
  the order complex of this poset is a sphere of dimension `n`
  (`TopComb.CW.orderComplexTwoPointLevelsHomeomorphSphere`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)
open AbstractSimplicialComplex

namespace TopComb.CW

/-! ### Simplicial complexes -/

section Simplicial

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The CW structure on the realization of an abstract simplicial complex is regular. -/
theorem isRegularCW_simplicialRealization :
    letI := realizationCWComplex K
    IsRegularCW (univ : Set (Realization K)) := by
  let := realizationCWComplex K
  refine ⟨fun n c => ?_⟩
  obtain ⟨d, rfl⟩ := (realizationCellEquiv K n).symm.surjective c
  rw [map_realizationCellEquiv_symm]
  exact d.injOn_characteristicMap_closedBall

theorem closedSimplex_mem_closedCells (σ : Face K) :
    letI := realizationCWComplex K
    {x : Realization K | x.1.support ⊆ σ.1} ∈ closedCells (Realization K) :=
  letI := realizationCWComplex K
  have h : σ.1.card = σ.1.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm
  ⟨_, _, closedCell_realizationCellEquiv_symm K ⟨σ, h⟩⟩

theorem closedSimplex_subset_iff {σ τ : Face K} :
    ({x : Realization K | x.1.support ⊆ σ.1} ⊆ {x : Realization K | x.1.support ⊆ τ.1}) ↔
      σ ≤ τ := by
  refine ⟨fun h => ?_, fun h x hx => Finset.Subset.trans hx h⟩
  have hcard : σ.1.card = σ.1.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm
  obtain ⟨x, hx⟩ : ({x : Realization K | x.1.support = σ.1}).Nonempty := by
    rw [← RealizationCell.image_characteristicMap_ball (⟨σ, hcard⟩ : RealizationCell K _)]
    exact (nonempty_ball.mpr one_pos).image _
  have h1 : x.1.support ⊆ τ.1 := h (show x.1.support ⊆ σ.1 from hx.le)
  exact (show σ.1 = x.1.support from hx.symm).le.trans h1

/-- The face poset of the realization of an abstract simplicial complex is the poset of its
faces. -/
def realizationFaceOrderIso :
    letI := realizationCWComplex K
    Face K ≃o FacePoset (Realization K) :=
  letI := realizationCWComplex K
  let f : Face K ↪o FacePoset (Realization K) := OrderEmbedding.ofMapLEIff
    (fun σ => ⟨{x : Realization K | x.1.support ⊆ σ.1}, closedSimplex_mem_closedCells K σ⟩)
    fun _ _ => closedSimplex_subset_iff K
  RelIso.ofSurjective f (by
    rintro ⟨_, n, c, rfl⟩
    obtain ⟨d, rfl⟩ := (realizationCellEquiv K n).symm.surjective c
    exact ⟨d.1, Subtype.ext (closedCell_realizationCellEquiv_symm K d).symm⟩)

theorem coe_realizationFaceOrderIso (σ : Face K) :
    letI := realizationCWComplex K
    (realizationFaceOrderIso K σ).1 = {x : Realization K | x.1.support ⊆ σ.1} := rfl

end Simplicial

/-! ### The boundary of a simplex -/

/-- The proper nonempty subsets of a set with `n + 2` elements are the faces of the boundary of the
simplex of dimension `n + 1`. -/
def properSubsetsOrderIso (n : ℕ) : {s : Finset (Fin (n + 2)) // s.Nonempty ∧ s ≠ Finset.univ} ≃o
    Face (standardSuccSimplexBoundary n) where
  toFun s := ⟨s.1, mem_standardSuccSimplexBoundary_iff.mpr
    ⟨s.2.1, Finset.ssubset_univ_iff.mpr s.2.2⟩⟩
  invFun s := ⟨s.1, (mem_standardSuccSimplexBoundary_iff.mp s.2).1,
    Finset.ssubset_univ_iff.mp (mem_standardSuccSimplexBoundary_iff.mp s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

open scoped Classical in
/-- **The order complex of the poset of the proper nonempty subsets** of a set with `n + 2`
elements is homeomorphic to the sphere of dimension `n`. -/
def orderComplexProperSubsetsHomeomorphSphere (n : ℕ) :
    (orderComplex {s : Finset (Fin (n + 2)) // s.Nonempty ∧ s ≠ Finset.univ}).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  letI := realizationCWComplex (standardSuccSimplexBoundary n)
  haveI := isRegularCW_simplicialRealization (standardSuccSimplexBoundary n)
  (Nerve.orderComplexHomeomorphOfOrderIso
    ((properSubsetsOrderIso n).trans (realizationFaceOrderIso _))).trans
    ((FacePoset.realizationHomeomorph _).trans
      (realizationStandardSuccSimplexBoundaryHomeomorphSphere n))

/-! ### Two cells in every dimension -/

section Hemispheres

open TopComb.Hemispheres

variable {n : ℕ}

/-- The CW structure of the sphere with two cells in every dimension is regular. -/
theorem isRegularCW_hemispheres (n : ℕ) :
    letI := Hemispheres.cw n
    IsRegularCW (univ : Set (Examples.Sphere n)) :=
  letI := Hemispheres.cw n
  ⟨fun _ c => fun x hx y hy h => by
    let i : Label n _ := c
    exact (Hemispheres.left (idx i) i.2 _ hx).symm.trans
      ((congrArg (inv (idx i) i.2) h).trans (Hemispheres.left (idx i) i.2 _ hy))⟩

theorem hemisphere_subset_iff {i j : Fin (n + 1)} {b c : Bool} :
    cap i b ⊆ cap j c ↔ i < j ∨ (i, b) = (j, c) := by
  constructor
  · intro h
    have h1 := h (pole_mem i b)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl hij
    · refine Or.inr (Prod.ext rfl ?_)
      have h2 := h1.1
      cases b <;> cases c <;> norm_num [pole, Hemispheres.flip] at *
    · have h2 := h1.2 i hij
      cases b <;> simp [pole, Hemispheres.flip] at h2
  · rintro (h | h)
    · exact subcap i j h b c
    · cases h
      exact Subset.rfl

/-- Let `P` be the poset with `n + 1` levels of two elements each, in which every element is larger
than all elements of the lower levels. It is the face poset of the sphere with two cells in every
dimension. -/
def twoPointLevelsOrderIso {P : Type*} [PartialOrder P] (e : Fin (n + 1) × Bool ≃ P)
    (he : ∀ p q, e p ≤ e q ↔ p.1 < q.1 ∨ p = q) :
    letI := Hemispheres.cw n
    P ≃o FacePoset (Examples.Sphere n) :=
  letI := Hemispheres.cw n
  let f : P ↪o FacePoset (Examples.Sphere n) := OrderEmbedding.ofMapLEIff
    (fun p => ⟨cap (e.symm p).1 (e.symm p).2, (caps _).mpr ⟨_, _, rfl⟩⟩) fun p q => by
      refine hemisphere_subset_iff.trans ?_
      rw [Prod.mk.eta, Prod.mk.eta, ← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  RelIso.ofSurjective f (by
    rintro ⟨S, hS⟩
    obtain ⟨i, b, rfl⟩ := (caps S).mp hS
    refine ⟨e (i, b), Subtype.ext ?_⟩
    change cap (e.symm (e (i, b))).1 (e.symm (e (i, b))).2 = _
    rw [Equiv.symm_apply_apply])

open scoped Classical in
/-- **The order complex of a poset with levels of two elements.** Let `P` be a poset with `n + 1`
levels of two elements each, in which every element is larger than all elements of the lower levels:
the stack of `n + 1` antichains with two elements. The order complex of `P` is homeomorphic to the
sphere of dimension `n`. -/
def orderComplexTwoPointLevelsHomeomorphSphere {P : Type*} [PartialOrder P]
    (e : Fin (n + 1) × Bool ≃ P) (he : ∀ p q, e p ≤ e q ↔ p.1 < q.1 ∨ p = q) :
    (orderComplex P).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  letI := Hemispheres.cw n
  haveI := isRegularCW_hemispheres n
  (Nerve.orderComplexHomeomorphOfOrderIso (twoPointLevelsOrderIso e he)).trans
    (FacePoset.realizationHomeomorph _)

end Hemispheres

end TopComb.CW
