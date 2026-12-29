module

public import TopComb.GTheorem.PoincareDuality
public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.FaceNumbers.VertexLinks

/-! # Monotonicity and deletion for h-numbers

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open GTheorem FaceRing MvPolynomial TauCeti FaceNumbers Pseudomanifold Rigidity

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {K L : PreAbstractSimplicialComplex ι}
  {n : ℕ} {k : Type*} [Field k]

omit [LinearOrder ι] in
private theorem rank_mono (h : L ≤ K) (Θ : Matrix (Fin n) ι k) (i : ℕ) :
    Module.finrank k (gradedPiece L Θ i) ≤ Module.finrank k (gradedPiece K Θ i) := by
  let W := homogeneousSubmodule ι k i
  let f := (reduction K Θ).toLinearMap.domRestrict W
  let g := (reduction L Θ).toLinearMap.domRestrict W
  have hs : LinearMap.ker f ≤ LinearMap.ker g := by
    intro p hp
    change reduction K Θ p.val = 0 at hp
    obtain ⟨r,q,hr,he⟩ := reduction_eq_zero_iff.mp hp
    change reduction L Θ p.val = 0
    refine reduction_eq_zero_iff.mpr ⟨r,q,fun m hm h' => hr m hm ?_,he⟩
    exact h'.imp_right fun ht => h ht
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hs
  have h₄ : Module.finrank k (LinearMap.range g) ≤ Module.finrank k (LinearMap.range f) := by
    omega
  have hL : LinearMap.range g = gradedPiece L Θ i := LinearMap.range_domRestrict _ _
  have hK : LinearMap.range f = gradedPiece K Θ i := LinearMap.range_domRestrict _ _
  rwa [hL,hK] at h₄

/-- Stanley's monotonicity for Cohen–Macaulay subcomplexes of the same dimension.
Use a common system of linear parameters after passing to an infinite field. -/
theorem h_mono (h : L ≤ K) (hK : IsCohenMacaulay k K) (hL : IsCohenMacaulay k L)
    (hpk : K.IsPure n) (hpl : L.IsPure n) (hk : K ≠ ⊥) (hl : L ≠ ⊥) (i : ℕ) :
    L.hNumber (n+1) i ≤ K.hNumber (n+1) i := by
  let φ := algebraMap k (AlgebraicClosure k)
  obtain ⟨Θ,hΘ⟩ := exists_spansInitial_of_infinite (AlgebraicClosure k) (n+1) K
  have hΘ' : SpansInitial L Θ := fun s hs => hΘ s (hs.imp_right fun ht => h ht)
  rw [← finrank_gradedPiece_of_isCohenMacaulay (hK.ringHom φ) hpk hk hΘ,
    ← finrank_gradedPiece_of_isCohenMacaulay (hL.ringHom φ) hpl hl hΘ']
  exact_mod_cast rank_mono h Θ i

/-- Lemma 4.1 in the dimension-preserving case used for doubly
Cohen–Macaulay complexes. -/
theorem h_delete {v : ι} (hv : {v} ∈ K) (n i : ℕ) :
    K.hNumber (n+1) (i+1) = (deletion K {v}).hNumber (n+1) (i+1) +
      (link K {v}).hNumber n i := by
  have h0 : ∀ j, K.augFaceCount (j+1) =
      (deletion K {v}).augFaceCount (j+1) + (link K {v}).augFaceCount j := by
    rintro (_|j)
    · rw [augFaceCount_succ,augFaceCount_succ,augFaceCount_zero,
        faceCount_zero_eq_deletion_add_one (Set.toFinite _) hv]
    · rw [augFaceCount_succ,augFaceCount_succ,augFaceCount_succ,
        faceCount_succ_eq_deletion_add_link (Set.toFinite _)]
  have he : K.hPolynomial (n+1) = (deletion K {v}).hPolynomial (n+1) +
      Polynomial.X * (link K {v}).hPolynomial n := by
    rw [hPolynomial_def,hPolynomial_def,hPolynomial_def,
      sum_range_succ' _ (n+1),sum_range_succ' _ (n+1)]
    simp only [h0,Nat.cast_add,map_add,add_mul,sum_add_distrib,augFaceCount_zero,mul_sum]
    rw [add_right_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right,pow_succ]
    ring
  rw [hNumber_def,he,Polynomial.coeff_add,Polynomial.coeff_X_mul,
    ← hNumber_def,← hNumber_def]

end TopComb.FlagPseudomanifolds
