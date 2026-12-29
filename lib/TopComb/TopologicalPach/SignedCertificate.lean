module

public import TopComb.TopologicalPach.SignedGenericFaces
public import TopComb.TopologicalPach.SignedSingularOverlap
public import TopComb.TopologicalPach.SignedDiagonalEvaluation
public import TopComb.TopologicalPach.SignedSharp
public import TopComb.TopologicalPach.ManifoldMultipartite

/-! # Signed supported-diagonal certificate on actual colorful joins

Normalize each complementary-dimensional intersection cochain by the nonzero
Koszul factor needed to turn the signed shuffle identity into a chain-cochain
map. The top-degree weighted cycle pairing remains nonzero. Uniform signed
cofilling then supplies a dense exact point cochain.
-/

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

variable {R : Type} [Field R]

/-- Normalize the sign of the complementary-dimensional shuffle pairing. -/
def intersectionSign (R : Type) [Field R] (d i : ℕ) : R :=
  Nat.rec (motive := fun _ => R) 1 (fun k a => a / ((-1 : R)^(d-k+1))) i

theorem intersectionSign_ne_zero (d i : ℕ) : intersectionSign R d i ≠ 0 := by
  induction i with
  | zero => exact (one_ne_zero : (1 : R) ≠ 0)
  | succ i ih =>
    exact div_ne_zero ih (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : R) ≠ 0)))

theorem intersectionSign_step (d i : ℕ) :
    intersectionSign R d (i+1) * (-1 : R)^(d-i+1) = intersectionSign R d i := by
  exact div_mul_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : R) ≠ 0)))

/-- A normalized field-valued supported diagonal forces a dense exact original-face
point cochain whenever all lower-face hitting densities are small. -/
theorem fieldDiagonal_dense_coboundary_of_small_lower {d : ℕ} (hd : 2 ≤ d)
    {M : TopCat.{0}} [T2Space M]
    (Δ : (diagPair M).singularCohomology (fieldCoeff R) R (fieldCoeff R) d)
    (m : ((singularHomologyFunctor (ModuleCat.{0} R) d).obj (fieldCoeff R)).obj M)
    (hslice : ∀ y : M, M.singularKronecker R d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ (fieldCoeff R) R (fieldCoeff R) d Δ)) m = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex d n).Realization, M)),
      (∀ u : H M (fieldCoeff R) d, pull f (fieldCoeff R) d u = 0) →
      (∀ (p : M) (r : ℕ), 1 ≤ r → r ≤ d →
        (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
          (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) ≤ μ) →
      letI := pachColorOrder d n
      ∃ (p : M) (z : Finset (Vert d n) → R),
        IsSignedCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        μ ≤ signedNorm (normalizedNorm (multipartite (Fin (d+1)) (Fin n)))
          (multipartite (Fin (d+1)) (Fin n)) (d+1) z ∧
        ∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p := by
  classical
  let L : ℝ := 4^(d+1)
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
  let _ : LinearOrder (Vert d n) := pachColorOrder d n
  let S := multipartite (Fin (d+1)) (Fin n)
  let N := normalizedNorm S
  have hcof : ∀ r, 1 ≤ r → r ≤ d → SignedCofilling R N S r L := by
    intro r _ hr
    have h := signedCofilling_multipartite (K := R) (κ := Fin (d+1)) (β := Fin n)
      (pachColorOrder_respects d n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)
    simpa [N,S,L] using h
  have hvan : ∀ r, 1 ≤ r → r ≤ d → SignedCohomologyVanishes R S r := by
    intro r _ hr
    exact signedCohomologyVanishes_multipartite (K := R) (κ := Fin (d+1)) (β := Fin n)
      (pachColorOrder_respects d n)
      (show r < Fintype.card (Fin (d+1)) by simpa using Nat.lt_succ_of_le hr)
  have hN : N.norm S 1 1 = 1 := by
    apply normalizedNorm_norm_one
    exact ⟨{(0,0)}, SetChain.mem_facesFin.2 ⟨by simp [S,multipartite], by simp⟩⟩
  obtain ⟨u, hu⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (fieldDiagCochains R M) d Δ
  let U := fieldDiagonalRepresentative M d u
  have hUc := fieldDiagonalRepresentative_cocycle M d u
  have hUr := fieldDiagonalRepresentative_relative M d u
  let O := faceImageNeighborhood f
  have hO : ∀ y, IsOpen (O y) := isOpen_faceImageNeighborhood f
  have hcov : ⋃ y, O y = Set.univ := iUnion_faceImageNeighborhood f
  let T := M.smallSingularSubcomplex O
  let D : SSet := T
  obtain ⟨F, c, z, hz, hzm⟩ := exists_weighted_small_sSet_cycle O hO hcov d m
  let j : D ⟶ TopCat.toSSet.obj M := T.ι
  let V := fun i : ℕ => D _⦋i⦌
  let bdy : ∀ i, V (i+1) → Fin (i+2) → V i := fun i t a => D.δ a t
  let I : ∀ i, V i → Finset (Vert d n) → R :=
    fun i t => intersectionSign R d i • fieldGenericFaceIntersection f U i (j.app _ t)
  have hdd : ∀ i (q : V i → R) (t : V (i+2)),
      ∑ v : Fin (i+3), (-1 : ℤ)^v.val •
        ∑ w : Fin (i+2), (-1 : ℤ)^w.val • q (bdy i (bdy (i+1) t v) w) = 0 :=
    fieldSSet_face_sum_sq_zero D
  have hchain : ∀ i < d, ∀ t : V (i+1), ∀ s ∈ S, #s = d+1-i →
      signedCobd R (I (i+1) t) s = signedTargetFaceSum bdy I (i+1) t s := by
    intro i hi t s hs hc
    change signedCobd R (intersectionSign R d (i+1) •
      fieldGenericFaceIntersection f U (i+1) (j.app _ t)) s = _
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      fieldGenericFaceIntersection_chain f U hUc hi (j.app _ t) s hs hc,
      ← mul_assoc, intersectionSign_step]
    change intersectionSign R d i * ∑ v : Fin (i+2), (-1 : R)^v.val *
        fieldGenericFaceIntersection f U i ((TopCat.toSSet.obj M).δ v (j.app _ t)) s =
      (∑ v : Fin (i+2), (-1 : ℤ)^v.val •
        (intersectionSign R d i • fieldGenericFaceIntersection f U i (j.app _ (bdy i t v)))) s
    rw [Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
      Int.cast_neg, Int.cast_one, smul_eq_mul, smul_eq_mul]
    rw [mul_left_comm]
    rfl
  have hv : ∀ t : V 0, IsSignedCoboundary S (d+1) (I 0 t) := by
    intro t
    simpa [I,intersectionSign] using
      fieldGenericFaceIntersection_vertex_coboundary (show 0 < d by omega) f hpull U hUc (j.app _ t)
  have hsl : ∀ i, 1 ≤ i → i ≤ d → ∀ t : V i, signedNorm N S (d+1-i) (I i t) ≤ μ := by
    intro i hi hid t
    obtain ⟨y, hy⟩ := (TopCat.mem_smallSingularSubcomplex_iff
      M O (j.app _ t)).1 t.property
    dsimp only [I]
    rw [signedNorm_smul N (intersectionSign_ne_zero d i)]
    exact (fieldGenericFaceIntersection_norm_le f U hUr hid (j.app _ t) y hy N).trans
      (hsmall y (d+1-i) (by omega) (by omega))
  have hcycle : ∀ g : ∀ i, V i → R, ∑ t ∈ F, c t * signedTargetFaceSum bdy g d t = 0 := by
    intro g
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact fieldSSet_cycle_face_sum_zero D F c z hz (g k)
  have hdegree : ∀ s ∈ S, #s = 1 → ∑ t ∈ F, c t * I d t s ≠ 0 := by
    intro s hs hc
    have hs' : s ∈ complex d n := ⟨Finset.card_pos.1 (by omega), hs⟩
    let cell : RealizationCell (complex d n) 0 := ⟨⟨s,hs'⟩,hc⟩
    have ha : fieldOrderedFaceChain (R := R) f 0 s =
        (TopCat.toSSet.obj M).ιChainComplex (R := fieldCoeff R) (cellSingular f cell) :=
      fieldOrderedFaceChain_cell (R := R) f cell
    have h := fieldDiagonal_intersection_degree Δ u hu m hslice j F c z hz hzm (cellSingular f cell)
    have he : ∑ t ∈ F, c t * I d t s =
      intersectionSign R d d * (∑ t ∈ F, c t * fieldIntersectionEval U
        ((TopCat.toSSet.obj M).ιChainComplex (cellSingular f cell))
        ((TopCat.toSSet.obj M).ιChainComplex (j.app _ t))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold I fieldGenericFaceIntersection
      rw [Pi.smul_apply, smul_eq_mul, Nat.sub_self, ha, mul_left_comm]
    rw [he, h, mul_one]
    exact intersectionSign_ne_zero d d
  obtain ⟨t, ht⟩ := exists_large_signed_singular_vertex_intersection
    bdy hdd hN hL hμ.le hμ.le hcof hvan I hchain hv hsl F c hcycle hdegree hconst
  let b := j.app _ t
  let p := TopCat.toSSetObj₀Equiv b
  refine ⟨p, I 0 t, hv t, ht.le, fun a ha => ?_⟩
  have hs : transversal a ∈ S := (transversal_mem a).2
  have hsc : (transversal a).card = d+1 := card_transversal a
  have hne : fieldGenericFaceIntersection f U 0 b (transversal a) ≠ 0 := by
    simpa [I, intersectionSign, b] using ha
  have h := fieldGenericFaceIntersection_support f U hUr (i := 0) (by omega) b (transversal a)
    hs hsc hne
  obtain ⟨q, hq, hq'⟩ := h
  have hqeq : q = p := by
    obtain ⟨w, rfl⟩ := hq'
    dsimp only [p]
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact congrArg (M.toSSetObjEquiv _ b) (Subsingleton.elim w default)
  exact (mem_hitIn f p a).2 ((mem_originalFaceImage f _ p).1 (hqeq ▸ hq))

end TopComb.TopologicalPach
