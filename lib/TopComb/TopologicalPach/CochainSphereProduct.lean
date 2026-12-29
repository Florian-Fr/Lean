module

public import TopComb.TopologicalPach.PullbackCriterion
public import TopComb.TopologicalPach.IntersectionSlice

/-! # Exact vertex-intersection cochains on the product of two 2-spheres

Pairing the relative diagonal cocycle with a fixed zero-dimensional target simplex gives
a singular cocycle on the first factor. Every top-degree singular class pulls back to
zero under a map from the colorful join of five discrete sets, so each vertex-intersection
cochain of the original faces is a coboundary.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti Expansion MonoidalCategory
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- No non-exact vertex-intersection cochains occur in dimension four for the target
S² × S². The representative on the product need only be a degree-four cocycle. -/
theorem sphereProduct_vertex_intersection_coboundary {n : ℕ} [NeZero n]
    [LinearOrder (Vert 4 n)]
    (f : C((complex 4 n).Realization, (TopCat.sphere 2 ⊗ TopCat.sphere 2 : TopCat)))
    (U : (schains ((TopCat.sphere 2 ⊗ TopCat.sphere 2) ⊗
      (TopCat.sphere 2 ⊗ TopCat.sphere 2))).X 4 ⟶ coeffTwo)
    (hU : (schains ((TopCat.sphere 2 ⊗ TopCat.sphere 2) ⊗
      (TopCat.sphere 2 ⊗ TopCat.sphere 2))).d 5 4 ≫ U = 0)
    (b : (TopCat.toSSet.obj (TopCat.sphere 2 ⊗ TopCat.sphere 2)) _⦋0⦌) :
    IsCoboundary (multipartite (Fin 5) (Fin n)) 5
      (fun s => intersectionEval U (orderedFaceChain f (s.card - 1) s)
        ((TopCat.toSSet.obj (TopCat.sphere 2 ⊗ TopCat.sphere 2)).ιChainComplex b)) := by
  let M := (TopCat.sphere 2 ⊗ TopCat.sphere 2 : TopCat)
  let B : coeffTwo ⟶ (schains M).X 0 := (TopCat.toSSet.obj M).ιChainComplex b
  let z := rightPointCycle U hU B
  have hex := sphereProduct_originalFace_coboundary (d := 3) (a := 1) (b := 1)
    (n := n) rfl f z
  obtain ⟨ψ, hψ⟩ := hex
  refine ⟨ψ, fun s hs hc => ?_⟩
  have hsc : s.card - 1 = 4 := by omega
  change intersectionEval U (orderedFaceChain f (s.card - 1) s) B = cobdTwo ψ s
  rw [hsc, ← rightPointCochain_eval]
  have he := hψ s hs hc
  unfold orderedFaceValue at he
  change (show (schains M).X 4 ⟶ coeffTwo from
    (singularTwoCochains M).iCycles 4 z)
      (orderedFaceChain f 4 s (1 : ZMod 2)) = cobdTwo ψ s at he
  dsimp only [z] at he
  rw [rightPointCycle_rep] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- The version with the fixed source-chain degree, as used by the overlap induction. -/
theorem sphereProduct_vertex_intersection_coboundary_fixed {n : ℕ} [NeZero n]
    [LinearOrder (Vert 4 n)]
    (f : C((complex 4 n).Realization, (TopCat.sphere 2 ⊗ TopCat.sphere 2 : TopCat)))
    (U : (schains ((TopCat.sphere 2 ⊗ TopCat.sphere 2) ⊗
      (TopCat.sphere 2 ⊗ TopCat.sphere 2))).X 4 ⟶ coeffTwo)
    (hU : (schains ((TopCat.sphere 2 ⊗ TopCat.sphere 2) ⊗
      (TopCat.sphere 2 ⊗ TopCat.sphere 2))).d 5 4 ≫ U = 0)
    (b : (TopCat.toSSet.obj (TopCat.sphere 2 ⊗ TopCat.sphere 2)) _⦋0⦌) :
    IsCoboundary (multipartite (Fin 5) (Fin n)) 5
      (fun s => intersectionEval U (orderedFaceChain f 4 s)
        ((TopCat.toSSet.obj (TopCat.sphere 2 ⊗ TopCat.sphere 2)).ιChainComplex b)) := by
  obtain ⟨ψ, hψ⟩ := sphereProduct_vertex_intersection_coboundary f U hU b
  refine ⟨ψ, fun s hs hc => ?_⟩
  have he := hψ s hs hc
  change intersectionEval U (orderedFaceChain f (s.card-1) s)
    ((TopCat.toSSet.obj (TopCat.sphere 2 ⊗ TopCat.sphere 2)).ιChainComplex b) = _ at he
  rw [show s.card-1 = 4 by omega] at he
  exact he

end TopComb.TopologicalPach
