module

public import TopComb.MonomialIdeals.EagonReiner

/-!
# The projective dimension of Cohen–Macaulay face rings

Let `K` be a simplicial complex on a set of `n` vertices, not the full simplex, and let `d` be the
largest number of vertices of a face of `K`. The Krull dimension of the face ring `k[K]` is `d` by
`TopComb.FaceRing.ringKrullDim_stanleyReisnerRing_field`.

* `TopComb.MonomialIdeals.le_projDim_faceRing`: the projective dimension of `k[K]` over the
  polynomial ring is at least `n - d`.
* `TopComb.MonomialIdeals.projDim_faceRing_eq_iff`: it is equal to `n - d` if and only if `k[K]` is
  Cohen–Macaulay. For the depth `n - pd k[K]` of the formula of Auslander and Buchsbaum this is the
  characterization of Cohen–Macaulay rings by the equality of depth and dimension.

The proof uses the theorems of Terai and of Eagon and Reiner.

## References

* J. A. Eagon and V. Reiner, *Resolutions of Stanley–Reisner rings and Alexander duality*, J. Pure
  Appl. Algebra 130 (1998).
* C. A. Francisco, J. Mermin and J. Schweig, *A survey of Stanley–Reisner theory*.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.MonomialIdeals

variable {ι : Type*} {k : Type*} [Field k] [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The monomials in the face ideal of the Alexander dual have degree at least `n - d`. -/
theorem card_sub_le_degree (hK : univ ∉ K) (hd : ∀ σ ∈ K, σ.card ≤ d) {m : ι →₀ ℕ}
    (hm : monomial m (1 : k) ∈ stanleyReisnerIdeal k K.alexanderDual.faceIdeal) :
    Fintype.card ι - d ≤ m.degree := by
  rw [monomial_mem_faceIdeal, mem_alexanderDual_iff_compl hK, not_not] at hm
  have h1 : (m.supportᶜ).card ≤ d := by
    rcases hm with h | h
    · rw [h, card_empty]; exact Nat.zero_le d
    · exact hd _ h
  rw [card_compl] at h1
  have h2 : m.support.card ≤ m.degree := by
    rw [← degree_faceExp]
    exact Finsupp.degree_mono (faceExp_le_iff.mpr Subset.rfl)
  omega

/-- The monomials of largest faces have complements that are generators of the dual face ideal. -/
theorem exists_minimal_degree_le (hK : univ ∉ K) (hd' : ∃ σ ∈ augFaces K, σ.card = d) :
    ∃ a : ι →₀ ℕ, Minimal (fun b => monomial b (1 : k) ∈
      stanleyReisnerIdeal k K.alexanderDual.faceIdeal) a ∧ a.degree ≤ Fintype.card ι - d := by
  obtain ⟨σ, hσ, rfl⟩ := hd'
  have h1 : monomial (faceExp σᶜ) (1 : k) ∈ stanleyReisnerIdeal k K.alexanderDual.faceIdeal := by
    rwa [monomial_mem_faceIdeal, mem_alexanderDual_iff_compl hK, not_not, support_faceExp,
      compl_compl]
  obtain ⟨a, ha, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun b => monomial b (1 : k) ∈ stanleyReisnerIdeal k K.alexanderDual.faceIdeal) _ h1
  refine ⟨a, hmin, (Finsupp.degree_mono ha).trans ?_⟩
  rw [degree_faceExp, card_compl]

/-- The projective dimension of a face ring is at least the number of vertices minus the dimension.
-/
theorem le_projDim_faceRing (hK : univ ∉ K) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hd' : ∃ σ ∈ augFaces K, σ.card = d) :
    ((Fintype.card ι - d : ℕ) : ℕ∞) ≤
      projDim (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) := by
  rw [projDim_faceRing hK]
  obtain ⟨a, ha, -⟩ := exists_minimal_degree_le (k := k) hK hd'
  refine le_trans ?_ (le_regularity
    ((bettiNumber_idealPiece_zero_ne_zero_iff (isMonomialIdeal_faceIdeal _)).mpr ha))
  rw [Nat.sub_zero, Nat.cast_le]
  exact card_sub_le_degree hK hd ha.1

/-- **The projective dimension of Cohen–Macaulay face rings.** Let `K` be a complex on `n` vertices,
not the full simplex, and `d` the largest number of vertices of a face. The face ring `k[K]` is
Cohen–Macaulay if and only if its projective dimension over the polynomial ring is `n - d`. -/
theorem projDim_faceRing_eq_iff (hK : univ ∉ K) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hd' : ∃ σ ∈ augFaces K, σ.card = d) :
    projDim (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) = (Fintype.card ι - d : ℕ) ↔
      TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) := by
  have hdual : K.alexanderDual.alexanderDual = K :=
    alexanderDual_alexanderDual_of_univ_notMem hK
  have hER := hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay (k := k)
    (univ_notMem_alexanderDual K)
  rw [hdual] at hER
  rw [← hER]
  have hI := isMonomialIdeal_faceIdeal (k := k) K.alexanderDual
  constructor
  · intro h
    rw [projDim_faceRing hK] at h
    refine ⟨_, (hasLinearResolution_idealPiece_iff hI).mpr ⟨fun a ha => le_antisymm ?_
      (card_sub_le_degree hK hd ha.1), h.le⟩⟩
    have h1 := le_regularity ((bettiNumber_idealPiece_zero_ne_zero_iff hI).mpr ha)
    rwa [h, Nat.sub_zero, Nat.cast_le] at h1
  · rintro ⟨e, he⟩
    refine le_antisymm ?_ (le_projDim_faceRing hK hd hd')
    obtain ⟨h1, h2⟩ := (hasLinearResolution_idealPiece_iff hI).mp he
    obtain ⟨a, ha, hae⟩ := exists_minimal_degree_le (k := k) hK hd'
    rw [projDim_faceRing hK]
    exact h2.trans (Nat.cast_le.mpr (h1 a ha ▸ hae))

end TopComb.MonomialIdeals
