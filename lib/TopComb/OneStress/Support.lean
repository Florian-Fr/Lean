module

public import TopComb.GNumbers.Socle
public import TopComb.GNumbers.VertexSums
public import TopComb.GNumbers.InducedEdges
public import TopComb.GNumbers.StarDimension
public import TopComb.GNumbers.VertexStresses

/-!
# The support of the unique stress

For Theorem 2.5 of arXiv:2604.16905 in dimensions at least four, the
vanishing of the degree-one socle gives the support assertion of
Proposition 2.10 of Nevo and Novinsky in the case of one stress.
A subcomplex with nonzero degree-two quotient contains every vertex.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

open MvPolynomial

/-- Hypotheses of Theorem 2.5, with `n` the dimension of the sphere. -/
structure Prime (k : Type*) [Field k] (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop where
  dim : 4 ≤ n
  sphere : IsSphereInClass k (n - 1) n K
  one : gNumber K (n + 1) 2 = 1

namespace Prime

variable (H : Prime k K n)
include H

theorem rank : finrank (GenericField k ι (n+1)) (stressPiece k K n 2) = 1 := by
  have hn := H.dim
  exact_mod_cast (finrank_stressPiece H.sphere.isGorensteinStar
    (by omega : 2 * 2 ≤ n+1)).trans H.one

/-- A nonzero restricted stress space preserves all quadratic ideal memberships. -/
theorem quadratic (hle : L ≤ K)
    (hr : 0 < finrank (GenericField k ι (n+1)) (stressPiece k L n 2))
    {p : MvPolynomial ι (GenericField k ι (n+1))} (hp : p.IsHomogeneous 2)
    (hp' : p ∈ stressIdeal k L n) : p ∈ stressIdeal k K n := by
  let F := GenericField k ι (n+1)
  have hi : (stressIdeal k K n).restrictScalars F ≤
      (stressIdeal k L n).restrictScalars F := stressIdeal_anti hle
  let A := stressPiece k K n 2
  have hm : A.map (Submodule.factor hi) = stressPiece k L n 2 := by
    unfold A stressPiece quotientPiece
    rw [← Submodule.map_comp, Submodule.factor_comp_mk]
  have hd : finrank F A = finrank F (A.map (Submodule.factor hi)) := by
    have hu := finrank_stressPiece_le_of_le (k := k) (d := n) hle 2
    rw [hm]
    exact le_antisymm (H.rank.trans_le hr) hu
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    ((Submodule.factor hi).submoduleMap_surjective A)
  let q := ((stressIdeal k K n).restrictScalars F).mkQ p
  have hq : q ∈ A := ⟨p, hp, rfl⟩
  have hz : (⟨q, hq⟩ : A) = 0 := by
    apply hj
    rw [map_zero]
    apply Subtype.ext
    change (Submodule.factor hi) q = 0
    exact mkQ_eq_zero_iff.mpr hp'
  exact mkQ_eq_zero_iff.mp (congrArg Subtype.val hz)

/-- A subcomplex carrying a nonzero stress contains the whole vertex set. -/
theorem spanning (hle : L ≤ K)
    (hr : 0 < finrank (GenericField k ι (n+1)) (stressPiece k L n 2))
    {v : ι} (hv : {v} ∈ K) : {v} ∈ L := by
  have hn := H.dim
  by_contra h
  have hx : MvPolynomial.X v ∈ stressIdeal k L n := by
    rw [stressIdeal_eq_genericIdeal]
    exact X_mem_faceFormIdeal h
  have hs : IsSocle (stressIdeal k K n) 1 (MvPolynomial.X v) := by
    refine ⟨isHomogeneous_X _ _, fun w => H.quadratic hle hr ?_ (Ideal.mul_mem_left _ _ hx)⟩
    exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have hm := mem_soclePiece_iff.mpr ⟨_, hs, rfl⟩
  rw [H.sphere.soclePiece_eq_bot (by omega : 1 + (n-1) ≤ n) (by omega), Submodule.mem_bot] at hm
  exact H.sphere.X_notMem_stressIdeal (by omega) (by omega) hv (mkQ_eq_zero_iff.mp hm)

end Prime

end TopComb.OneStress
