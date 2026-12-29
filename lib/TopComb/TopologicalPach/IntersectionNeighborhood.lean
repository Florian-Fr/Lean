module

public import TopComb.TopologicalPach.IntersectionChain
public import TopComb.TopologicalPach.PullbackFaceChain
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! # Open neighborhoods adapted to the original face images

A finite family of closed subsets admits an open cover in which each member is labelled by
one point and meets only those members of the closed family containing that point.
Consequently a singular simplex subordinate to this cover can have nonzero intersection
cochain values only on original faces whose images contain its label. This gives the
small-support hypotheses of the overlap argument whenever all lower-face point-hitting
densities are small, with no general-position assumption. -/

@[expose] public section
noncomputable section
open Set CategoryTheory MonoidalCategory TauCeti AbstractSimplicialComplex TopComb.Expansion
open scoped Simplicial

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false

section Avoidance

variable {Y : Type} [TopologicalSpace Y] {ι : Type} [Finite ι]

/-- The complement of the union of the closed sets that miss `y`. -/
def avoidanceOpen (A : ι → Set Y) (y : Y) : Set Y := ⋂ i : {i // y ∉ A i}, (A i.1)ᶜ

theorem isOpen_avoidanceOpen (A : ι → Set Y) (hA : ∀ i, IsClosed (A i)) (y : Y) :
    IsOpen (avoidanceOpen A y) := isOpen_iInter_of_finite fun i => (hA i.1).isOpen_compl

omit [TopologicalSpace Y] [Finite ι] in
theorem mem_avoidanceOpen (A : ι → Set Y) (y : Y) : y ∈ avoidanceOpen A y :=
  Set.mem_iInter.2 fun i => i.2

omit [TopologicalSpace Y] [Finite ι] in
theorem iUnion_avoidanceOpen (A : ι → Set Y) : ⋃ y, avoidanceOpen A y = Set.univ :=
  Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, mem_avoidanceOpen A y⟩

omit [TopologicalSpace Y] [Finite ι] in
/-- If a subset of a labelled neighborhood meets one of the original closed sets,
the label itself belongs to that closed set. -/
theorem mem_of_inter_avoidanceOpen (A : ι → Set Y) {y : Y} {B : Set Y} {i : ι}
    (hB : B ⊆ avoidanceOpen A y) (h : (A i ∩ B).Nonempty) : y ∈ A i := by
  obtain ⟨p,hpA,hpB⟩ := h
  by_contra hne
  exact (Set.mem_iInter.1 (hB hpB) ⟨i,hne⟩) hpA

end Avoidance

section Faces

variable {ι : Type} [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι}
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- The image of one original closed face, including its boundary. -/
def originalFaceImage (f : C(K.Realization,Y)) (s : Finset ι) : Set Y :=
  Set.image f (Set.ofPred fun x : K.Realization => x.val.support ⊆ s)

omit [LinearOrder ι] [Fintype ι] [T2Space Y] in
theorem mem_originalFaceImage (f : C(K.Realization,Y)) (s : Finset ι) (y : Y) :
    y ∈ originalFaceImage f s ↔ ∃ x : K.Realization, x.val.support ⊆ s ∧ f x = y := Iff.rfl

omit [Fintype ι] [T2Space Y] in
/-- The closed-face image is exactly the range of the ordered singular simplex. -/
theorem originalFaceImage_eq_range (f : C(K.Realization,Y)) {n : ℕ} (c : RealizationCell K n) :
    originalFaceImage f c.1.1 = Set.range ((TopCat.of Y).toSSetObjEquiv _ (cellSingular f c)) := by
  rw [cellSingular, Equiv.apply_symm_apply, ContinuousMap.coe_comp, Set.range_comp, range_cellSimplexMap]
  rfl

omit [Fintype ι] in
/-- All genuine original face images are compact and hence closed. -/
theorem isClosed_originalFaceImage (f : C(K.Realization,Y)) {s : Finset ι} (hs : s ∈ K)
    (hne : s.Nonempty) : IsClosed (originalFaceImage f s) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let c : RealizationCell K n := ⟨⟨s,hs⟩,hn⟩
  rw [← show c.1.1 = s from rfl, originalFaceImage_eq_range]
  exact (isCompact_range (((TopCat.of Y).toSSetObjEquiv _ (cellSingular f c)).continuous)).isClosed

/-- The nonempty faces of a simplicial complex. -/
abbrev FaceIndex (K : AbstractSimplicialComplex ι) := {s : Finset ι // s ∈ K ∧ s.Nonempty}

/-- The open cover formed from all genuine original face images. -/
def faceImageNeighborhood (f : C(K.Realization,Y)) : Y → Set Y :=
  avoidanceOpen (fun s : FaceIndex K => originalFaceImage f s.1)

theorem isOpen_faceImageNeighborhood (f : C(K.Realization,Y)) (y : Y) :
    IsOpen (faceImageNeighborhood f y) :=
  isOpen_avoidanceOpen _ (fun s => isClosed_originalFaceImage f s.2.1 s.2.2) y

omit [LinearOrder ι] [Fintype ι] [T2Space Y] in
theorem iUnion_faceImageNeighborhood (f : C(K.Realization,Y)) :
    ⋃ y, faceImageNeighborhood f y = Set.univ := iUnion_avoidanceOpen _

open scoped Classical in
/-- The indicator on original faces hitting `y`. -/
def faceImageHit (f : C(K.Realization,Y)) (y : Y) (s : Finset ι) : ZMod 2 :=
  if y ∈ originalFaceImage f s then 1 else 0

omit [LinearOrder ι] [Fintype ι] [T2Space Y] in
theorem faceImageHit_ne_zero_iff (f : C(K.Realization,Y)) (y : Y) (s : Finset ι) :
    faceImageHit f y s ≠ 0 ↔ y ∈ originalFaceImage f s := by
  classical
  unfold faceImageHit
  split <;> simp_all

omit [Fintype ι] [T2Space Y] in
/-- The support of the intersection cochain with a small singular simplex is contained in
that of the point-hitting indicator for a label of its open neighborhood. -/
theorem orderedFaceIntersection_support {p q d : ℕ} (f : C(K.Realization,Y))
    (U : (schains (TopCat.of Y ⊗ TopCat.of Y)).X d ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl (TopCat.of Y))).f d ≫ U = 0)
    (t : (sing Y) _⦋q⦌) (y : Y)
    (ht : Set.range ((TopCat.of Y).toSSetObjEquiv _ t) ⊆ faceImageNeighborhood f y)
    {s : Finset ι} (hs : s ∈ K) (hc : s.card = p+1)
    (hne : intersectionEval U (orderedFaceChain f p s) ((sing Y).ιChainComplex t) ≠ 0) :
    faceImageHit f y s ≠ 0 := by
  have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
  let c : RealizationCell K p := ⟨⟨s,hs⟩,hc⟩
  have hchain : orderedFaceChain f p s = (sing Y).ιChainComplex (cellSingular f c) :=
    orderedFaceChain_cell f c
  rw [hchain] at hne
  have hint := intersectionEval_simplex_support U hU (cellSingular f c) t hne
  rw [← originalFaceImage_eq_range f c] at hint
  exact (faceImageHit_ne_zero_iff f y s).2
    (mem_of_inter_avoidanceOpen (fun s : FaceIndex K => originalFaceImage f s.1)
      (i := ⟨s,hs,hsne⟩) ht hint)

omit [T2Space Y] in
/-- The normalized support of the intersection cochain of a small singular simplex is
at most the normalized face-hitting density at its neighborhood label. This is valid for
any support norm, in particular normalized Hamming norm. -/
theorem orderedFaceIntersection_norm_le {p q d : ℕ} (f : C(K.Realization,Y))
    (U : (schains (TopCat.of Y ⊗ TopCat.of Y)).X d ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl (TopCat.of Y))).f d ≫ U = 0)
    (t : (sing Y) _⦋q⦌) (y : Y)
    (ht : Set.range ((TopCat.of Y).toSSetObjEquiv _ t) ⊆ faceImageNeighborhood f y)
    (N : FaceNorm ι) :
    N.norm {s | s = ∅ ∨ s ∈ K} (p+1)
      (fun s => intersectionEval U (orderedFaceChain f p s) ((sing Y).ιChainComplex t)) ≤
    N.norm {s | s = ∅ ∨ s ∈ K} (p+1) (faceImageHit f y) := by
  refine N.norm_mono fun s hs hc hne => ?_
  have hs' : s ∈ K := by
    rcases hs with he | hs
    · simp [he] at hc
    · exact hs
  exact orderedFaceIntersection_support f U hU t y ht hs' hc hne

end Faces
end TopComb.TopologicalPach
