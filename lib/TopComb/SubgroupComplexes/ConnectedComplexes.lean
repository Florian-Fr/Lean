module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TopComb.CW.SphereWedgeCount
public import TopComb.CohenMacaulay.Basic
public import TopComb.Morse.Wedge

/-!
# Highly connected finite simplicial complexes

`TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow`: a finite simplicial complex `K` of
dimension at most `d` whose realization is `(d - 1)`-connected is homotopy equivalent to a wedge of
`|χ̃(K)|` spheres of dimension `d`, and `χ̃(K)` has the sign `(-1) ^ d`.

This is the form of `TopComb.nonempty_homotopyEquiv_sphereBouquet_iff` for the combinatorial Euler
characteristic of a simplicial complex. It applies to homotopy Cohen–Macaulay complexes.
-/

@[expose] public section

open TauCeti AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopologicalSpace
open scoped ContinuousMap

namespace TopComb

/-- **Highly connected finite simplicial complexes are wedges of spheres.** Let `K` be a finite
simplicial complex of dimension at most `d` whose realization is `(d - 1)`-connected. Then
`(-1) ^ d χ̃(K) ≥ 0`, and `K` is homotopy equivalent to a wedge of `|χ̃(K)|` spheres of dimension
`d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow {ι : Type}
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (h : IsConnBelow d K.Realization) :
    (K.reducedEulerChar.natAbs : ℤ) = (-1) ^ d * K.reducedEulerChar ∧
      Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet K.reducedEulerChar.natAbs d) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex K
  have hcell (m : ℕ) (hm : d < m) :
      IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set K.Realization) m) :=
    ⟨fun c => by
      have := hd _ (realizationCellEquiv K m c).1.2
      rw [(realizationCellEquiv K m c).2] at this
      omega⟩
  obtain ⟨J, ⟨e⟩⟩ := exists_homotopyEquiv_sphereWedge_univ hcell (connGE_sub_one_iff.2 h)
  have := finite_of_homotopyEquiv_sphereWedge e
  obtain ⟨e'⟩ := nonempty_homeomorph_sphereBouquet J d
  have e'' := e.trans e'.toHomotopyEquiv
  have hχ : K.reducedEulerChar = (-1) ^ d * Nat.card J := by
    have h₁ := eulerChar_eq_of_homotopyEquiv_sphereBouquet e''
    rw [eulerChar_realization] at h₁
    rw [K.reducedEulerChar_eq_sub_one, AbstractSimplicialComplex.eulerChar_def,
      PreAbstractSimplicialComplex.eulerChar_def]
    exact sub_eq_iff_eq_add'.2 h₁
  have habs : K.reducedEulerChar.natAbs = Nat.card J := by
    rw [hχ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast]
  rw [habs]
  refine ⟨?_, ⟨e''⟩⟩
  rw [hχ, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨d, rfl⟩, one_mul]

end TopComb
