module

public import TopComb.TopologicalPach.SignedIntersectionSlice
public import TopComb.TopologicalPach.SignedFaceChain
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

variable {R : Type} [Field R]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- The intersection cochain for a singular target simplex of dimension `i`, evaluated on an
original source face of complementary dimension. -/
def fieldGenericFaceIntersection {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (i : ℕ) (b : (TopCat.toSSet.obj M) _⦋i⦌) :
    Finset (Vert d n) → R :=
  fun s => fieldIntersectionEval U (fieldOrderedFaceChain (R := R) f (d-i) s)
    ((TopCat.toSSet.obj M).ιChainComplex b)

/-- The chain-cochain identity for the intersection cochains on the original
source simplices. -/
theorem fieldGenericFaceIntersection_chain {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (M ⊗ M)).d (d+1) d ≫ U = 0)
    {i : ℕ} (hi : i < d) (b : (TopCat.toSSet.obj M) _⦋i+1⦌)
    (s : Finset (Vert d n)) (hs : s ∈ multipartite (Fin (d+1)) (Fin n))
    (hc : s.card = d+1-i) :
    signedCobd R (fieldGenericFaceIntersection f U (i+1) b) s =
      (-1 : R)^(d-i+1) * ∑ v, (-1 : R)^v.val *
        fieldGenericFaceIntersection f U i ((TopCat.toSSet.obj M).δ v b) s := by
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
  let a := fieldOrderedFaceChain (R := R) f (j+1) s
  let b' := (TopCat.toSSet.obj M).ιChainComplex (R := (fieldCoeff R)) b
  have hA : a ≫ (fieldChains R M).d (j+1) j =
      ∑ v ∈ s, SetChain.sgn R s v • fieldOrderedFaceChain (R := R) f j (s.erase v) := by
    have h := fieldOrderedFaceChain_boundary (R := R) f hs' hc'
    have hEq : (fun a b : Vert d n => LinearOrder.toDecidableEq a b) =
        (fun a b : Vert d n => instDecidableEqProd a b) := Subsingleton.elim _ _
    rw [hEq] at h
    exact h
  have hB : b' ≫ (fieldChains R M).d (i+1) i =
      ∑ v, (-1 : R)^v.val • (TopCat.toSSet.obj M).ιChainComplex (R := (fieldCoeff R))
        ((TopCat.toSSet.obj M).δ v b) := by
    change (TopCat.toSSet.obj M).ιChainComplex (R := (fieldCoeff R)) b ≫
      ((TopCat.toSSet.obj M).chainComplex (fieldCoeff R)).d (i+1) i = _
    rw [SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h := fieldIntersectionEval_boundary (p := j+1) (q := i+1) (d := d)
    (by omega) U hU a b'
  erw [ChainComplex.next_nat_succ, ChainComplex.next_nat_succ, hA, hB,
    fieldIntersectionEval_sum_left, fieldIntersectionEval_sum_right] at h
  have h1 : (∑ v ∈ s, fieldIntersectionEval U
      (SetChain.sgn R s v • fieldOrderedFaceChain (R := R) f j (s.erase v)) b') =
        ∑ v ∈ s, SetChain.sgn R s v *
          fieldIntersectionEval U (fieldOrderedFaceChain (R := R) f j (s.erase v)) b' :=
    Finset.sum_congr rfl fun v _ => fieldIntersectionEval_smul_left U _ _ _
  have h2 : (∑ v : Fin (i+2), fieldIntersectionEval U a ((-1 : R)^v.val •
      (TopCat.toSSet.obj M).ιChainComplex ((TopCat.toSSet.obj M).δ v b))) =
        ∑ v : Fin (i+2), (-1 : R)^v.val * fieldIntersectionEval U a
          ((TopCat.toSSet.obj M).ιChainComplex ((TopCat.toSSet.obj M).δ v b)) :=
    Finset.sum_congr rfl fun v _ => fieldIntersectionEval_smul_right U _ _ _
  rw [h1,h2] at h
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul] at h
  rw [signedCobd_apply]
  unfold fieldGenericFaceIntersection
  rw [← hj, ← hj']
  have hEq : (fun a b : Vert d n => LinearOrder.toDecidableEq a b) =
      (fun a b : Vert d n => instDecidableEqProd a b) := Subsingleton.elim _ _
  rw [hEq]
  exact h

/-- A nonzero intersection pairing has support in the intersection of the original face
image with the image of the target singular simplex. -/
theorem fieldGenericFaceIntersection_support {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}}
    (f : C((complex d n).Realization, M))
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (hU : ((singularChains R).map (diagIncl M)).f d ≫ U = 0)
    {i : ℕ} (hi : i ≤ d) (b : (TopCat.toSSet.obj M) _⦋i⦌)
    (s : Finset (Vert d n)) (hs : s ∈ multipartite (Fin (d+1)) (Fin n))
    (hc : s.card = d+1-i) (hne : fieldGenericFaceIntersection f U i b s ≠ 0) :
    (originalFaceImage f s ∩ Set.range (M.toSSetObjEquiv _ b)).Nonempty := by
  have hs' : s ∈ complex d n := by
    have h := hs
    rw [← aug_eq d n] at h
    rcases h with h | h
    · rw [h, Finset.card_empty] at hc
      omega
    · exact h
  let c : RealizationCell (complex d n) (d-i) := ⟨⟨s, hs'⟩, by change s.card = (d-i)+1; omega⟩
  have he := fieldOrderedFaceChain_cell (R := R) f c
  have he' : fieldOrderedFaceChain (R := R) f (d-i) s = _ := he
  unfold fieldGenericFaceIntersection at hne
  rw [he'] at hne
  have h := fieldIntersectionEval_simplex_support U hU (cellSingular f c) b hne
  have hr : Set.range (M.toSSetObjEquiv _ (cellSingular f c)) =
      originalFaceImage f s := (originalFaceImage_eq_range f c).symm
  rwa [hr] at h

open TopComb.Postnikov (H pull)

section Pullback

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
variable {Y : Type} [TopologicalSpace Y]

/-- The zero class of a singular pullback suffices to produce an exact cochain on original faces. -/
theorem fieldOrderedFaceValue_isCoboundary_of_class_pullback_zero (f : C(K.Realization,Y))
    {n : ℕ} (z : (CochainComplex (R := R) (sing Y)).cycles (n+1))
    (hz : pull f (fieldCoeff R) (n+1)
      ((CochainComplex (R := R) (sing Y)).homologyπ (n+1) z) = 0) :
    IsSignedCoboundary {s | s = ∅ ∨ s ∈ K} (n+2)
      (fieldOrderedFaceValue f (n+1) ((CochainComplex (R := R) (sing Y)).iCycles (n+1) z)) := by
  apply fieldOrderedFaceValue_isCoboundary_of_pullback_zero f z
  let F := SSet.cochainComplexMap (R := (fieldCoeff R)) (k := R) (M := (fieldCoeff R))
    (TopCat.toSSet.map (TopCat.ofHom f))
  have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F (n+1)) z
  change _ = (CochainComplex (R := R) (sing K.Realization)).homologyπ (n+1)
    (HomologicalComplex.cyclesMap F (n+1) z) at hn
  rw [← hn]
  exact hz

end Pullback


/-- A point-intersection cochain is exact if every top-degree singular cohomology
class on the target pulls back to zero along the map. -/
theorem fieldGenericFaceIntersection_vertex_coboundary {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}} (hd : 0 < d)
    (f : C((complex d n).Realization, M))
    (hpull : ∀ u : H M (fieldCoeff R) d, pull f (fieldCoeff R) d u = 0)
    (U : (fieldChains R (M ⊗ M)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (M ⊗ M)).d (d+1) d ≫ U = 0)
    (b : (TopCat.toSSet.obj M) _⦋0⦌) :
    IsSignedCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1)
      (fieldGenericFaceIntersection f U 0 b) := by
  let B : (fieldCoeff R) ⟶ (fieldChains R M).X 0 := (TopCat.toSSet.obj M).ιChainComplex b
  let z := fieldRightPointCycle U hU B
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hzero : pull f (fieldCoeff R) (k+1)
        ((CochainComplex (R := R) (sing M)).homologyπ (k+1) z) = 0 :=
    hpull _
  have h := fieldOrderedFaceValue_isCoboundary_of_class_pullback_zero f z hzero
  rw [← aug_eq (k+1) n]
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun s hs hc => ?_⟩
  have he := hψ s hs hc
  unfold fieldOrderedFaceValue at he
  change (show (fieldChains R M).X (k+1) ⟶ (fieldCoeff R) from
    (singularFieldCochains R M).iCycles (k+1) z)
      (fieldOrderedFaceChain (R := R) f (k+1) s (1 : R)) = signedCobd R ψ s at he
  dsimp only [z] at he
  rw [fieldRightPointCycle_rep] at he
  unfold fieldGenericFaceIntersection
  rw [Nat.sub_zero, ← fieldRightPointCochain_eval]
  exact he

/-- An intersection with a small singular simplex has support only on the
original faces containing the neighborhood's label. -/
theorem fieldGenericFaceIntersection_norm_le {d n : ℕ} [LinearOrder (Vert d n)]
    {M : TopCat.{0}} [T2Space M]
    (f : C((complex d n).Realization, M))
    (U : (fieldChains R (M ⊗ M)).X d ⟶ fieldCoeff R)
    (hU : ((singularChains R).map (diagIncl M)).f d ≫ U = 0)
    {i : ℕ} (hi : i ≤ d) (b : (TopCat.toSSet.obj M) _⦋i⦌)
    (y : M) (hb : Set.range (M.toSSetObjEquiv _ b) ⊆ faceImageNeighborhood f y)
    (N : FaceNorm (Vert d n)) :
    signedNorm N (multipartite (Fin (d+1)) (Fin n)) (d+1-i)
      (fieldGenericFaceIntersection f U i b) ≤
    N.norm (multipartite (Fin (d+1)) (Fin n)) (d+1-i) (faceHitIndicator f y) := by
  unfold signedNorm
  refine N.norm_mono fun s hs hc hne => ?_
  have h := fieldGenericFaceIntersection_support f U hU hi b s hs hc
    ((signedSupportIndicator_ne_zero _ _).mp hne)
  have hs' : s ∈ complex d n := ⟨Finset.card_pos.1 (by omega), hs⟩
  exact (faceImageHit_ne_zero_iff f y s).2
    (mem_of_inter_avoidanceOpen (fun s : FaceIndex (complex d n) => originalFaceImage f s.1)
      (i := ⟨s,hs',Finset.card_pos.1 (by omega)⟩) hb h)

end TopComb.TopologicalPach
