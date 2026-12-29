module

public import TopComb.TopologicalPach.ManifoldMultipartite
public import TopComb.TopologicalPach.ManifoldSingularOverlap
public import TopComb.TopologicalPach.GenericFaces
public import TopComb.TopologicalPach.DiagonalGeneralDegree
public import TopComb.TopologicalPach.DiagonalSmallChain

/-! # Supported exact intersection cochains in arbitrary dimension

The same small singular-cycle argument works in every dimension for a Hausdorff
target with a supported relative diagonal class and a homology class of slice
degree one. A map with zero top-degree cohomology pullback yields exact
intersection cochains on the original colorful faces. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Limits MonoidalCategory HomologicalComplex TauCeti Finset
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion AbstractSimplicialComplex
open TopComb.Postnikov (H pull)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem diagonal_dense_coboundary_of_small_lower {d : ℕ} (hd : 2 ≤ d)
    {M : TopCat.{0}} [T2Space M]
    (Δ : (diagPair M).singularCohomology coeffTwo (ZMod 2) coeffTwo d)
    (m : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj M)
    (hslice : ∀ y : M, M.singularKronecker (ZMod 2) d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d Δ)) m = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      (∀ u : H M coeffTwo d, pull f coeffTwo d u = 0) →
      (∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ μ) →
      ∃ (p : M) (z : Finset (Vert d n) → ZMod 2),
        IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        μ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        ∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p := by
  classical
  let L : ℝ := (d+1 : ℝ) * 4^(d+1)
  let B : ℝ := max 1 ((d+1 : ℝ) * L)
  let μ : ℝ := 1 / (2 * B^d * (1+(d:ℝ)))
  have hL : 0 ≤ L := by positivity
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμ : 0 < μ := by positivity
  have hconst : max 1 ((d+1 : ℝ) * L)^d * (μ + d*μ) < 1 := by
    change B^d * (μ + d*μ) < 1
    calc
      _ = (1/2 : ℝ) := by
        dsimp only [μ]
        field_simp [ne_of_gt (pow_pos hB d)]
      _ < 1 := by norm_num
  refine ⟨μ, hμ, fun n _ f hpull hsmall => ?_⟩
  let _ : LinearOrder (Vert d n) := linearOrderOfSTO WellOrderingRel
  let S := multipartite (Fin (d+1)) (Fin n)
  let N := normalizedNorm S
  have hcof : ∀ r, 1 ≤ r → r ≤ d → IsCofilling N S r L := by
    intro r _ hr
    have h := (multipartite_uniform_cofilling (κ := Fin (d+1)) (β := Fin n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)).1
    simpa [N,S,L, Nat.cast_add] using h
  have hvan : ∀ r, 1 ≤ r → r ≤ d → CohomologyVanishes S r := by
    intro r _ hr
    exact (multipartite_uniform_cofilling (κ := Fin (d+1)) (β := Fin n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)).2
  have hN : N.norm S 1 1 = 1 := by
    apply normalizedNorm_norm_one
    exact ⟨{(0,0)}, SetChain.mem_facesFin.2 ⟨by simp [S,multipartite], by simp⟩⟩
  obtain ⟨u, hu⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (diagCochains M) d Δ
  let U := diagonalRepresentative M d u
  have hUc := diagonalRepresentative_cocycle M d u
  have hUr := diagonalRepresentative_relative M d u
  let O := faceImageNeighborhood f
  have hO : ∀ y, IsOpen (O y) := isOpen_faceImageNeighborhood f
  have hcov : ⋃ y, O y = Set.univ := iUnion_faceImageNeighborhood f
  let T := M.smallSingularSubcomplex O
  let D : SSet := T
  obtain ⟨F, c, hc, hcm⟩ := exists_small_sSet_cycle O hO hcov d m
  let j : D ⟶ TopCat.toSSet.obj M := T.ι
  let V := fun i : ℕ => D _⦋i⦌
  let bdy : ∀ i, V (i+1) → Fin (i+2) → V i := fun i t a => D.δ a t
  let I : ∀ i, V i → Finset (Vert d n) → ZMod 2 :=
    fun i t => genericFaceIntersection f U i (j.app _ t)
  have hdd : ∀ i (z : V i → ZMod 2) (t : V (i+2)),
      ∑ v : Fin (i+3), ∑ w : Fin (i+2), z (bdy i (bdy (i+1) t v) w) = 0 :=
    sSet_face_sum_sq_zero D
  have hchain : ∀ i < d, ∀ t : V (i+1), ∀ s ∈ S, #s = d+1-i →
      cobdTwo (I (i+1) t) s = ∑ v, I i (bdy i t v) s := by
    intro i hi t s hs hsc
    have h := genericFaceIntersection_chain f U hUc hi (j.app _ t) s hs hsc
    change cobdTwo (genericFaceIntersection f U (i+1) (j.app _ t)) s = _
    rw [h]
    rfl
  have hv : ∀ t : V 0, IsCoboundary S (d+1) (I 0 t) := by
    intro t
    exact genericFaceIntersection_vertex_coboundary (show 0 < d by omega) f hpull U hUc (j.app _ t)
  have hsl : ∀ i, 1 ≤ i → i ≤ d → ∀ t : V i, N.norm S (d+1-i) (I i t) ≤ μ := by
    intro i hi hid t
    obtain ⟨y, hy⟩ := (TopCat.mem_smallSingularSubcomplex_iff
      M O (j.app _ t)).1 t.property
    have h := orderedFaceIntersection_norm_le (p := d-i) f U hUr (j.app _ t) y hy N
    have he : (Set.ofPred fun s : Finset (Vert d n) => s = ∅ ∨ s ∈ complex d n) = S := aug_eq d n
    rw [he, show d-i+1=d+1-i by omega] at h
    have hh : faceImageHit f y = faceHitIndicator f y := by rfl
    rw [hh] at h
    exact h.trans (hsmall y (d+1-i) (by omega) (by omega))
  have hcycle : ∀ g : ∀ i, V i → ZMod 2, ∑ t ∈ F, targetFaceSum bdy g d t = 0 := by
    intro g
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact sSet_cycle_face_sum_zero D F c hc (g k)
  have hdegree : ∀ s ∈ S, s.card = 1 → ∑ t ∈ F, I d t s = 1 := by
    intro s hs hsc
    have hs' : s ∈ complex d n := ⟨Finset.card_pos.1 (by omega), hs⟩
    let cell : RealizationCell (complex d n) 0 := ⟨⟨s,hs'⟩,hsc⟩
    have ha : orderedFaceChain f 0 s =
        (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo) (cellSingular f cell) :=
      orderedFaceChain_cell f cell
    have h := diagonal_intersection_degree Δ u hu m hslice j F c hc hcm (cellSingular f cell)
    unfold I genericFaceIntersection
    rw [Nat.sub_self, ha]
    exact h
  obtain ⟨t, ht⟩ := exists_large_singular_vertex_intersection
    bdy hdd hN hL hμ.le hμ.le hcof hvan I hchain hv hsl F hcycle hdegree hconst
  let b := j.app _ t
  let p := TopCat.toSSetObj₀Equiv b
  refine ⟨p, I 0 t, hv t, ht.le, fun a ha => ?_⟩
  have hs : transversal a ∈ S := (transversal_mem a).2
  have hsc : (transversal a).card = d+1 := card_transversal a
  have h := genericFaceIntersection_support f U hUr (i := 0) (by omega) b (transversal a)
    hs hsc ha
  obtain ⟨q, hq, hq'⟩ := h
  have hqeq : q = p := by
    obtain ⟨w, rfl⟩ := hq'
    dsimp only [p]
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact congrArg (M.toSSetObjEquiv _ b) (Subsingleton.elim w default)
  exact (mem_hitIn f p a).2 ((mem_originalFaceImage f _ p).1 (hqeq ▸ hq))

end TopComb.TopologicalPach
