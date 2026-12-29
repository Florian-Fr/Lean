module

public import TopComb.TopologicalPach.ManifoldMultipartite
public import TopComb.TopologicalPach.ManifoldSingularOverlap
public import TopComb.TopologicalPach.IntersectionFaces
public import TopComb.TopologicalPach.IntersectionDegree
public import TopComb.TopologicalPach.CochainSphereProduct
public import TopComb.TopologicalPach.DiagonalSmallChain

/-!
# The supported exact intersection certificate for S² × S²

If lower-dimensional face images have small point-hitting densities, the diagonal
cocycle gives a large exact top-dimensional point-intersection cochain. We apply
the chain-cochain overlap argument to the small singular simplicial set of an
open cover adapted to the face images. Neither a general-position approximation
nor a triangulation of the target is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti Finset
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion AbstractSimplicialComplex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem sphereProduct_dense_coboundary_of_small_lower :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex 4 n).Realization, SphereProduct)),
      (∀ (p : SphereProduct) (r : ℕ), 1 ≤ r → r ≤ 4 →
        (normalizedNorm (multipartite (Fin 5) (Fin n))).norm
          (multipartite (Fin 5) (Fin n)) r (faceHitIndicator f p) ≤ μ) →
      ∃ (p : SphereProduct) (z : Finset (Vert 4 n) → ZMod 2),
        IsCoboundary (multipartite (Fin 5) (Fin n)) 5 z ∧
        μ ≤ (normalizedNorm (multipartite (Fin 5) (Fin n))).norm
          (multipartite (Fin 5) (Fin n)) 5 z ∧
        ∀ a : Fin 5 → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p := by
  classical
  let L : ℝ := 5 * 4^5
  let μ : ℝ := 1 / (10 * (5*L)^4)
  have hL : 0 ≤ L := by positivity
  have hμ : 0 < μ := by positivity
  have hconst : max 1 ((4+1 : ℝ) * L)^4 * (μ + 4*μ) < 1 := by
    norm_num [L, μ]
  refine ⟨μ, hμ, fun n _ f hsmall => ?_⟩
  let _ : LinearOrder (Vert 4 n) := linearOrderOfSTO WellOrderingRel
  have : T2Space Sphere2 := inferInstanceAs
    (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
  have : T2Space SphereProduct := inferInstanceAs (T2Space (Sphere2 × Sphere2))
  let S := multipartite (Fin 5) (Fin n)
  let N := normalizedNorm S
  have hcof : ∀ r, 1 ≤ r → r ≤ 4 → IsCofilling N S r L := by
    intro r _ hr
    have h := (multipartite_uniform_cofilling (κ := Fin 5) (β := Fin n)
      (show r < Fintype.card (Fin 5) by simpa using Nat.lt_succ_of_le hr)).1
    simpa [N,S,L] using h
  have hvan : ∀ r, 1 ≤ r → r ≤ 4 → CohomologyVanishes S r := by
    intro r _ hr
    exact (multipartite_uniform_cofilling (κ := Fin 5) (β := Fin n)
      (show r < Fintype.card (Fin 5) by simpa using Nat.lt_succ_of_le hr)).2
  have hN : N.norm S 1 1 = 1 := by
    apply normalizedNorm_norm_one
    exact ⟨{(0,0)}, SetChain.mem_facesFin.2 ⟨by simp [S,multipartite], by simp⟩⟩
  obtain ⟨u, hu⟩ := exists_sphereProductDiagonalRepresentative
  let U := diagonalRepresentative SphereProduct 4 u
  have hUc := diagonalRepresentative_cocycle SphereProduct 4 u
  have hUr := diagonalRepresentative_relative SphereProduct 4 u
  let O := faceImageNeighborhood f
  have hO : ∀ y, IsOpen (O y) := isOpen_faceImageNeighborhood f
  have hcov : ⋃ y, O y = Set.univ := iUnion_faceImageNeighborhood f
  obtain ⟨m, hm⟩ := exists_ne_zero_SphereProductH4
  let T := SphereProduct.smallSingularSubcomplex O
  let D : SSet := T
  obtain ⟨F, c, hc, hcm⟩ := exists_small_sSet_cycle O hO hcov 4 m
  let j : D ⟶ TopCat.toSSet.obj SphereProduct := T.ι
  let V := fun i : ℕ => D _⦋i⦌
  let bdy : ∀ i, V (i+1) → Fin (i+2) → V i := fun i t a => D.δ a t
  let I : ∀ i, V i → Finset (Vert 4 n) → ZMod 2 :=
    fun i t => sphereFaceIntersection f U i (j.app _ t)
  have hdd : ∀ i (z : V i → ZMod 2) (t : V (i+2)),
      ∑ v : Fin (i+3), ∑ w : Fin (i+2), z (bdy i (bdy (i+1) t v) w) = 0 :=
    sSet_face_sum_sq_zero D
  have hchain : ∀ i < 4, ∀ t : V (i+1), ∀ s ∈ S, #s = 5-i →
      cobdTwo (I (i+1) t) s = ∑ v, I i (bdy i t v) s := by
    intro i hi t s hs hsc
    have h := sphereFaceIntersection_chain f U hUc hi (j.app _ t) s hs hsc
    change cobdTwo (sphereFaceIntersection f U (i+1) (j.app _ t)) s = _
    rw [h]
    rfl
  have hv : ∀ t : V 0, IsCoboundary S 5 (I 0 t) := by
    intro t
    exact sphereProduct_vertex_intersection_coboundary_fixed f U hUc (j.app _ t)
  have hsl : ∀ i, 1 ≤ i → i ≤ 4 → ∀ t : V i, N.norm S (5-i) (I i t) ≤ μ := by
    intro i hi hid t
    obtain ⟨y, hy⟩ := (TopCat.mem_smallSingularSubcomplex_iff
      SphereProduct O (j.app _ t)).1 t.property
    have h := orderedFaceIntersection_norm_le (p := 4-i) f U hUr (j.app _ t) y hy N
    have he : (Set.ofPred fun s : Finset (Vert 4 n) => s = ∅ ∨ s ∈ complex 4 n) = S := aug_eq 4 n
    rw [he, show 4-i+1=5-i by omega] at h
    have hh : faceImageHit f y = faceHitIndicator f y := by rfl
    rw [hh] at h
    exact h.trans (hsmall y (5-i) (by omega) (by omega))
  have hcycle : ∀ g : ∀ i, V i → ZMod 2, ∑ t ∈ F, targetFaceSum bdy g 4 t = 0 := by
    intro g
    exact sSet_cycle_face_sum_zero D F c hc (g 3)
  have hdegree : ∀ s ∈ S, s.card = 1 → ∑ t ∈ F, I 4 t s = 1 := by
    intro s hs hsc
    have hs' : s ∈ complex 4 n := ⟨Finset.card_pos.1 (by omega), hs⟩
    let cell : RealizationCell (complex 4 n) 0 := ⟨⟨s,hs'⟩,hsc⟩
    have ha : orderedFaceChain f 0 s =
        (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := coeffTwo) (cellSingular f cell) :=
      orderedFaceChain_cell f cell
    have hh : homologyMap (SSet.chainComplexMap j K₂) 4
        ((D.chainComplex K₂).homologyπ 4 c) ≠ 0 := fun h => hm (hcm.symm.trans h)
    have h := sphereProduct_intersection_degree u hu j F c hc hh (cellSingular f cell)
    unfold I sphereFaceIntersection
    rw [ha]
    exact h
  obtain ⟨t, ht⟩ := exists_large_singular_vertex_intersection
    bdy hdd hN hL hμ.le hμ.le hcof hvan I hchain hv hsl F hcycle hdegree hconst
  let b := j.app _ t
  let p := TopCat.toSSetObj₀Equiv b
  refine ⟨p, I 0 t, hv t, ht.le, fun a ha => ?_⟩
  have hs : transversal a ∈ S := (transversal_mem a).2
  have hsc : (transversal a).card = 5 := card_transversal a
  have h := sphereFaceIntersection_support f U hUr (i := 0) (by omega) b (transversal a)
    hs hsc ha
  obtain ⟨q, hq, hq'⟩ := h
  have hqeq : q = p := by
    obtain ⟨w, rfl⟩ := hq'
    dsimp only [p]
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact congrArg (SphereProduct.toSSetObjEquiv _ b) (Subsingleton.elim w default)
  exact (mem_hitIn f p a).2 ((mem_originalFaceImage f _ p).1 (hqeq ▸ hq))

end TopComb.TopologicalPach
