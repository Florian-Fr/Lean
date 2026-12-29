module

public import TopComb.TopologicalPach.IntersectionSlice
public import TopComb.TopologicalPach.PullbackFaceChain
public import TopComb.TopologicalPach.PullbackCriterion
public import TopComb.TopologicalPach.LowerFace
public import TopComb.TopologicalPach.IntersectionNeighborhood

/-! # Intersection cochains in arbitrary dimension -/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti Finset
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion AbstractSimplicialComplex

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- The intersection cochain for a singular target simplex of dimension `i`, evaluated on an
original source face of complementary dimension. -/
def genericFaceIntersection {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (i : ℕ) (b : (TopCat.toSSet.obj M) _⦋i⦌) :
    Finset (Vert d n) → ZMod 2 :=
  fun s => intersectionEval U (orderedFaceChain f (d-i) s)
    ((TopCat.toSSet.obj M).ιChainComplex b)

/-- The chain-cochain identity for the intersection cochains on the original
source simplices. -/
theorem genericFaceIntersection_chain {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (hU : (schains (M ⊗ M)).d (d+1) d ≫ U = 0)
    {i : ℕ} (hi : i < d) (b : (TopCat.toSSet.obj M) _⦋i+1⦌)
    (s : Finset (Vert d n)) (hs : s ∈ multipartite (Fin (d+1)) (Fin n))
    (hc : s.card = d+1-i) :
    cobdTwo (genericFaceIntersection f U (i+1) b) s =
      ∑ v, genericFaceIntersection f U i ((TopCat.toSSet.obj M).δ v b) s := by
  classical
  have hs' : s ∈ complex d n := by
    have h := hs
    rw [← aug_eq d n] at h
    rcases h with h | h
    · rw [h, Finset.card_empty] at hc
      omega
    · exact h
  let j := d-1-i
  have hj : j+1 = d-i := by omega
  have hj' : j = d-(i+1) := by omega
  have hc' : s.card = j+2 := by omega
  let a := orderedFaceChain f (j+1) s
  let b' := (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo) b
  have hA : a ≫ (schains M).d (j+1) j =
      ∑ v ∈ s, orderedFaceChain f j (s.erase v) := by
    have h := orderedFaceChain_boundary f hs' hc'
    have hEq : (fun a b : Vert d n => LinearOrder.toDecidableEq a b) =
        (fun a b : Vert d n => instDecidableEqProd a b) := Subsingleton.elim _ _
    rw [hEq] at h
    exact h
  have hB : b' ≫ (schains M).d (i+1) i =
      ∑ v, (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo)
        ((TopCat.toSSet.obj M).δ v b) := by
    change (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo) b ≫
      ((TopCat.toSSet.obj M).chainComplex coeffTwo).d (i+1) i = _
    rw [SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul]
  have h := intersectionEval_boundary (p := j+1) (q := i+1) (d := d)
    (by omega) U hU a b'
  erw [ChainComplex.next_nat_succ, ChainComplex.next_nat_succ, hA, hB,
    intersectionEval_sum_left, intersectionEval_sum_right] at h
  rw [cobdTwo_apply]
  unfold genericFaceIntersection
  rw [← hj, ← hj']
  exact h

/-- A nonzero intersection pairing has support in the intersection of the original face
image with the image of the target singular simplex. -/
theorem genericFaceIntersection_support {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl M)).f d ≫ U = 0)
    {i : ℕ} (hi : i ≤ d) (b : (TopCat.toSSet.obj M) _⦋i⦌)
    (s : Finset (Vert d n)) (hs : s ∈ multipartite (Fin (d+1)) (Fin n))
    (hc : s.card = d+1-i) (hne : genericFaceIntersection f U i b s ≠ 0) :
    (originalFaceImage f s ∩ Set.range (M.toSSetObjEquiv _ b)).Nonempty := by
  have hs' : s ∈ complex d n := by
    have h := hs
    rw [← aug_eq d n] at h
    rcases h with h | h
    · rw [h, Finset.card_empty] at hc
      omega
    · exact h
  let c : RealizationCell (complex d n) (d-i) := ⟨⟨s, hs'⟩, by change s.card = (d-i)+1; omega⟩
  have he := orderedFaceChain_cell f c
  have he' : orderedFaceChain f (d-i) s = _ := he
  unfold genericFaceIntersection at hne
  rw [he'] at hne
  have h := intersectionEval_simplex_support U hU (cellSingular f c) b hne
  have hr : Set.range (M.toSSetObjEquiv _ (cellSingular f c)) =
      originalFaceImage f s := (originalFaceImage_eq_range f c).symm
  rwa [hr] at h

open TopComb.Postnikov (H pull)

/-- A point-intersection cochain is exact if every top-degree singular cohomology
class on the target pulls back to zero along the map. -/
theorem genericFaceIntersection_vertex_coboundary {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}} (hd : 0 < d)
    (f : C((complex d n).Realization, M))
    (hpull : ∀ u : H M coeffTwo d, pull f coeffTwo d u = 0)
    (U : (schains (M ⊗ M)).X d ⟶ coeffTwo)
    (hU : (schains (M ⊗ M)).d (d+1) d ≫ U = 0)
    (b : (TopCat.toSSet.obj M) _⦋0⦌) :
    IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1)
      (genericFaceIntersection f U 0 b) := by
  let B : coeffTwo ⟶ (schains M).X 0 := (TopCat.toSSet.obj M).ιChainComplex b
  let z := rightPointCycle U hU B
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hzero : pull f faceCoeff (k+1)
        ((CochainComplex (R := ZMod 2) (sing M)).homologyπ (k+1) z) = 0 :=
    hpull _
  have h := orderedFaceValue_isCoboundary_of_class_pullback_zero f z hzero
  rw [← aug_eq (k+1) n]
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun s hs hc => ?_⟩
  have he := hψ s hs hc
  have hEq : (fun a b : Vert (k+1) n => LinearOrder.toDecidableEq a b) =
      (fun a b : Vert (k+1) n => instDecidableEqProd a b) := Subsingleton.elim _ _
  rw [hEq] at he
  unfold orderedFaceValue at he
  change (show (schains M).X (k+1) ⟶ coeffTwo from
    (singularTwoCochains M).iCycles (k+1) z)
      (orderedFaceChain f (k+1) s (1 : ZMod 2)) = cobdTwo ψ s at he
  dsimp only [z] at he
  rw [rightPointCycle_rep] at he
  unfold genericFaceIntersection
  rw [Nat.sub_zero, ← rightPointCochain_eval]
  exact he

end TopComb.TopologicalPach
