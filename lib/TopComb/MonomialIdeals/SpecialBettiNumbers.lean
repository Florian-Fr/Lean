module

public import TopComb.GraphComplexes.MatchingZModThree
public import TopComb.MonomialIdeals.Squarefree
public import TopComb.Simplicial.ConnectedSums
public import TopComb.SimplicialTopology.LowDegreeHomology

/-!
# The Betti numbers `β_{k-1,k}` of face rings

Let `K` be a simplicial complex on a finite vertex set `V` and let `F[K]` be its face ring over a
field `F`. By Hochster's formula the graded Betti number `β_{i,j}(F[K])` is the sum of the
dimensions of the reduced homology groups `H̃_{j-i-1}(K[W]; F)` of the induced subcomplexes on `j`
vertices. For `j = i + 1` this is the reduced homology in degree zero, which counts components.

* `TopComb.MonomialIdeals.gradedBettiNumber_faceRing`: **Hochster's formula for the graded Betti
  numbers**.
* `TopComb.MonomialIdeals.finrank_homologyOfCard_one_add_one`: the dimension of `H̃_0(K[W]; F)` is
  one less than the number of components of `K[W]`, for a nonempty set `W`.
* `TopComb.MonomialIdeals.gradedBettiNumber_eq_specialBetti`: **`β_{k-1,k}(F[K]) = b_k(K)` for
  `k ≥ 1`**, where `b_k(K)` is the sum of `cc(K[W]) - 1` over the sets `W` of `k` vertices.

The graded Betti number `TopComb.MonomialIdeals.gradedBettiNumber` is the dimension of the part of
degree `j` of `Tor_i(F[K], F)` over the polynomial ring, written as the homology of the Koszul
complex (`TopComb.MonomialIdeals.torEquivKoszulHomologyX`). This is the number of the generators of
degree `j` in step `i` of a minimal free resolution.

## References

* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, in: Ring Theory II,
  Dekker, 1977, 171–223.
* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing TopComb.ComplexSums

namespace TopComb.MonomialIdeals

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Hochster's formula for the graded Betti numbers** (M. Hochster, 1977): for `i ≤ j` the Betti
number `β_{i,j}(F[K])` is the sum over the sets `W` of `j` vertices of the dimensions of the reduced
homology of the induced subcomplex on the chains with `j - i` vertices, that is, in degree
`j - i - 1`. -/
theorem gradedBettiNumber_faceRing (F : Type*) [Field F] (K : PreAbstractSimplicialComplex ι)
    {i j : ℕ} (hij : i ≤ j) :
    gradedBettiNumber (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) i j =
      ∑ W ∈ powersetCard j (univ : Finset ι),
        Module.finrank F (homologyOfCard F (restrictFaces K W) (j - i)) := by
  classical
  have h1 : ∀ a : ι →₀ ℕ, (∑ᶠ _ : a.degree = j,
      bettiNumber (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) i a) =
        if a.degree = j then
          bettiNumber (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) i a else 0 :=
    fun a => finsum_eq_if
  rw [gradedBettiNumber, finsum_congr h1,
    finsum_eq_sum_of_support_subset (s := (powersetCard j (univ : Finset ι)).image faceExp),
    sum_image fun W _ W' _ h => faceExp_injective h]
  · refine sum_congr rfl fun W hW => ?_
    have hc := (mem_powersetCard.1 hW).2
    rw [ite_eq_left ((degree_faceExp W).trans hc), bettiNumber_faceRing K (hc ▸ hij), hc]
  · intro a ha
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at ha
    obtain ⟨ha, hb⟩ := ha
    by_contra h2
    refine hb (bettiNumber_faceRing_eq_zero K fun W _ hW => h2 ?_)
    rw [coe_image]
    exact ⟨W, mem_powersetCard.2 ⟨subset_univ W, by rw [← degree_faceExp W, hW, ha]⟩, hW⟩

omit [Fintype ι] in
/-- **The reduced homology in degree zero counts components**: for a nonempty set `W` of vertices
the dimension of `H̃_0(K[W]; F)` is one less than the number of components of the induced
subcomplex. -/
theorem finrank_homologyOfCard_one_add_one (F : Type*) [Field F] (K : AbstractSimplicialComplex ι)
    {W : Finset ι} (hW : W.Nonempty) :
    Module.finrank F (homologyOfCard F (restrictFaces K.toPreAbstractSimplicialComplex W) 1) + 1 =
      ComplexSums.numComponents K W := by
  classical
  have : Nonempty (W : Set ι) := hW.to_subtype
  have h1 : ∀ t, t ∈ restrictFaces K.toPreAbstractSimplicialComplex W ↔
      ∃ s ∈ augFaces (K.restrict (W : Set ι)).toPreAbstractSimplicialComplex,
        s.image Subtype.val = t := by
    intro t
    constructor
    · rintro ⟨ht, htW⟩
      have h2 : (t.subtype (· ∈ (W : Set ι))).image Subtype.val = t := by
        ext x
        simp only [mem_image, mem_subtype, Subtype.exists, exists_and_left, exists_prop,
          exists_eq_right_right, mem_coe, and_iff_left_iff_imp]
        exact fun hx => htW hx
      refine ⟨t.subtype (· ∈ (W : Set ι)), ?_, h2⟩
      rcases ht with rfl | ht
      · exact .inl (by ext; simp)
      · refine .inr ?_
        rwa [K.restrict_toPreAbstractSimplicialComplex,
          PreAbstractSimplicialComplex.mem_restrict_iff, h2]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, fun x hx => ?_⟩
      · rcases hs with rfl | hs
        · exact .inl (image_empty _)
        · rw [K.restrict_toPreAbstractSimplicialComplex,
            PreAbstractSimplicialComplex.mem_restrict_iff] at hs
          exact .inr hs
      · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact y.2
  obtain ⟨e⟩ := GraphComplexes.nonempty_redHom_equiv_of_image F Subtype.val_injective h1 0
  have hfin : ∀ [DecidableEq (W : Set ι)],
      Finite (VertexComponents.Components (K.restrict (W : Set ι))) := Quot.finite _
  rw [finrank_homologyOfCard_succ, ← e.finrank_eq,
    SimplicialTopology.finrank_redHom_zero_add_one, ComplexSums.numComponents]
  congr!

/-- **The Betti numbers `β_{k-1,k}` of a face ring**: for `k ≥ 1` and every field `F` the graded
Betti number `β_{k-1,k}(F[K])` is the special graded Betti number `b_k(K)`, the sum of
`cc(K[W]) - 1` over the sets `W` of `k` vertices (M. Hochster, 1977; Section 1 of
arXiv:0902.2444). The Betti number is the dimension of the part of degree `k` of the Koszul homology
that computes `Tor_{k-1}(F[K], F)`. -/
theorem gradedBettiNumber_eq_specialBetti (F : Type*) [Field F] (K : AbstractSimplicialComplex ι)
    {k : ℕ} (hk : 1 ≤ k) :
    (gradedBettiNumber (ringQuotPiece
      (stanleyReisnerIdeal F K.toPreAbstractSimplicialComplex.faceIdeal)) (k - 1) k : ℤ) =
        ComplexSums.specialBetti K k := by
  rw [gradedBettiNumber_faceRing F _ (Nat.sub_le k 1), Nat.cast_sum, ComplexSums.specialBetti]
  refine sum_congr rfl fun W hW => ?_
  have hW : W.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 hW).2]; omega)
  rw [← finrank_homologyOfCard_one_add_one F K hW, Nat.sub_sub_self hk, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]

end TopComb.MonomialIdeals
