module

public import TopComb.TopologicalPach.IntersectionSlice
public import TopComb.TopologicalPach.PullbackFaceChain
public import TopComb.TopologicalPach.DiagonalProduct
public import TopComb.TopologicalPach.LowerFace
public import TopComb.TopologicalPach.IntersectionNeighborhood

/-! # Intersection cochains of the original colorful faces -/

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
def sphereFaceIntersection {n : ℕ} [LinearOrder (Vert 4 n)]
    (f : C((complex 4 n).Realization, SphereProduct))
    (U : (schains (SphereProduct ⊗ SphereProduct)).X 4 ⟶ coeffTwo)
    (i : ℕ) (b : (TopCat.toSSet.obj SphereProduct) _⦋i⦌) :
    Finset (Vert 4 n) → ZMod 2 :=
  fun s => intersectionEval U (orderedFaceChain f (4-i) s)
    ((TopCat.toSSet.obj SphereProduct).ιChainComplex b)

/-- The chain-cochain identity for the intersection cochains on the original
source simplices. -/
theorem sphereFaceIntersection_chain {n : ℕ} [LinearOrder (Vert 4 n)]
    (f : C((complex 4 n).Realization, SphereProduct))
    (U : (schains (SphereProduct ⊗ SphereProduct)).X 4 ⟶ coeffTwo)
    (hU : (schains (SphereProduct ⊗ SphereProduct)).d 5 4 ≫ U = 0)
    {i : ℕ} (hi : i < 4) (b : (TopCat.toSSet.obj SphereProduct) _⦋i+1⦌)
    (s : Finset (Vert 4 n)) (hs : s ∈ multipartite (Fin 5) (Fin n))
    (hc : s.card = 5-i) :
    cobdTwo (sphereFaceIntersection f U (i+1) b) s =
      ∑ v, sphereFaceIntersection f U i ((TopCat.toSSet.obj SphereProduct).δ v b) s := by
  classical
  have hs' : s ∈ complex 4 n := by
    have h := hs
    rw [← aug_eq 4 n] at h
    rcases h with h | h
    · rw [h, Finset.card_empty] at hc
      omega
    · exact h
  let j := 3-i
  have hj : j+1 = 4-i := by omega
  have hj' : j = 4-(i+1) := by omega
  have hc' : s.card = j+2 := by omega
  let a := orderedFaceChain f (j+1) s
  let b' := (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := coeffTwo) b
  have hA : a ≫ (schains SphereProduct).d (j+1) j =
      ∑ v ∈ s, orderedFaceChain f j (s.erase v) := by
    have h := orderedFaceChain_boundary f hs' hc'
    have hEq : (fun a b : Vert 4 n => LinearOrder.toDecidableEq a b) =
        (fun a b : Vert 4 n => instDecidableEqProd a b) := Subsingleton.elim _ _
    rw [hEq] at h
    exact h
  have hB : b' ≫ (schains SphereProduct).d (i+1) i =
      ∑ v, (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := coeffTwo)
        ((TopCat.toSSet.obj SphereProduct).δ v b) := by
    change (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := coeffTwo) b ≫
      ((TopCat.toSSet.obj SphereProduct).chainComplex coeffTwo).d (i+1) i = _
    rw [SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul]
  have h := intersectionEval_boundary (p := j+1) (q := i+1) (d := 4)
    (by omega) U hU a b'
  erw [ChainComplex.next_nat_succ, ChainComplex.next_nat_succ, hA, hB,
    intersectionEval_sum_left, intersectionEval_sum_right] at h
  rw [cobdTwo_apply]
  unfold sphereFaceIntersection
  rw [← hj, ← hj']
  exact h

/-- A nonzero intersection pairing has support in the intersection of the original face
image with the image of the target singular simplex. -/
theorem sphereFaceIntersection_support {n : ℕ} [LinearOrder (Vert 4 n)]
    (f : C((complex 4 n).Realization, SphereProduct))
    (U : (schains (SphereProduct ⊗ SphereProduct)).X 4 ⟶ coeffTwo)
    (hU : ((singularChains (ZMod 2)).map (diagIncl SphereProduct)).f 4 ≫ U = 0)
    {i : ℕ} (hi : i ≤ 4) (b : (TopCat.toSSet.obj SphereProduct) _⦋i⦌)
    (s : Finset (Vert 4 n)) (hs : s ∈ multipartite (Fin 5) (Fin n))
    (hc : s.card = 5-i) (hne : sphereFaceIntersection f U i b s ≠ 0) :
    (originalFaceImage f s ∩ Set.range (SphereProduct.toSSetObjEquiv _ b)).Nonempty := by
  have hs' : s ∈ complex 4 n := by
    have h := hs
    rw [← aug_eq 4 n] at h
    rcases h with h | h
    · rw [h, Finset.card_empty] at hc
      omega
    · exact h
  let c : RealizationCell (complex 4 n) (4-i) := ⟨⟨s, hs'⟩, by change s.card = (4-i)+1; omega⟩
  have he := orderedFaceChain_cell f c
  have he' : orderedFaceChain f (4-i) s = _ := he
  unfold sphereFaceIntersection at hne
  rw [he'] at hne
  have h := intersectionEval_simplex_support U hU (cellSingular f c) b hne
  have hr : Set.range (SphereProduct.toSSetObjEquiv _ (cellSingular f c)) =
      originalFaceImage f s := (originalFaceImage_eq_range f c).symm
  rwa [hr] at h

end TopComb.TopologicalPach
