module

public import TopComb.MissingFaces.FlagSpheres
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-! # The h-polynomial of the cross-polytope boundary

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical


open MissingFaces Polynomial

/-- The join of `d` pairs of points. A face omits at least one vertex from each pair. -/
def cross (d : ℕ) : PreAbstractSimplicialComplex (Fin d × Fin 2) where
  faces := {s | s.Nonempty ∧ s ∈ crossPolytopeBoundary d}
  isRelLowerSet_faces := by
    rintro s ⟨hs,hs'⟩
    refine ⟨hs,fun t h ht => ⟨ht,?_⟩⟩
    intro i
    obtain ⟨j,hj⟩ := hs' i
    exact ⟨j,fun e => hj (h e)⟩

theorem cross_count (d i : ℕ) : (cross d).augFaceCount i = 2^i * d.choose i := by
  obtain ⟨F,hF,he⟩ := exists_facePoly_crossPolytopeBoundary d
  rw [mul_comm,← coeff_cross,← he,coeff_facePoly]
  cases i with
  | zero =>
    have he : F.filter (fun s => #s = 0) = {∅} := by
      ext s
      rw [mem_filter,card_eq_zero,mem_singleton]
      exact ⟨And.right,by rintro rfl; exact ⟨by
        rw [← mem_coe,hF]
        exact fun _ => ⟨0,notMem_empty _⟩,rfl⟩⟩
    rw [he,card_singleton,augFaceCount_zero]
  | succ i =>
    rw [augFaceCount_succ,faceCount_def,← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter]
    change (s.Nonempty ∧ s ∈ crossPolytopeBoundary d) ∧ #s = i+1 ↔ _
    rw [← hF,mem_coe]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨card_pos.mp (by rw [h.2]; omega),h.1⟩,h.2⟩⟩

theorem cross_poly (d : ℕ) : (cross d).hPolynomial d = (1 + X)^d := by
  rw [hPolynomial_def, show (1+X : ℤ[X]) = 2*X+(1-X) by ring,add_pow]
  apply sum_congr rfl
  intro i _
  rw [cross_count]
  push_cast
  simp only [map_mul,map_pow,map_ofNat,map_natCast]
  ring

theorem cross_number (d i : ℕ) : (cross d).hNumber d i = (d.choose i : ℤ) := by
  rw [hNumber_def,cross_poly,coeff_one_add_X_pow]

end TopComb.FlagPseudomanifolds
