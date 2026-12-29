module

public import TopComb.Leray.HigherChordality
public import TopComb.MonomialIdeals.Froberg

/-!
# Higher chordality and linear resolutions

For a complex without missing faces of dimension greater than `k`, resolution chordality in the
degrees `k, …, 2k - 1` is equivalent to the bound `k` for the Leray number and for the regularity of
the face ring. If all missing faces have dimension `k`, this is equivalent to the linearity of the
resolution of the face ideal. For `k = 1` these are the theorems on chordal graphs.

* `TopComb.MonomialIdeals.isResolutionChordal_tfae`,
  `TopComb.MonomialIdeals.isResolutionChordal_tfae_linear`: the equivalences of K. A. Adiprasito,
  E. Nevo and J. A. Samper.
* `TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal`: **a graph is decomposition
  `1`-chordal over a field if and only if it is chordal**.

## References

* K. A. Adiprasito, E. Nevo, J. A. Samper, *Higher chordality: from graphs to complexes*, Proc.
  Amer. Math. Soc., arXiv:1503.05620.
* R. Fröberg, *On Stanley–Reisner rings*, Banach Center Publ. 26 (1990), 57–70.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.Leray TopComb.Laplacian
  TopComb.SetChain TopComb.FaceRing

namespace TopComb.MonomialIdeals

variable {ι F : Type*} [Field F] [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {k : ℕ}

/-- **Chordality, Leray numbers and regularity** (Theorem 5.1, (1)–(4), of arXiv:1503.05620). Let
`K` be a complex without missing faces of dimension greater than `k`, and let `F` be a field. The
following are equivalent: `K` is resolution `i`-chordal for `k ≤ i ≤ 2k - 1`; `K` is resolution
`i`-chordal for all `i ≥ k`; `K` is `k`-Leray; the regularity of the face ring `F[K]` is at most
`k`. -/
theorem isResolutionChordal_tfae (hm : MissingFacesLE (augFaces K) (k + 1)) :
    List.TFAE [∀ i, k ≤ i → i < 2 * k → IsResolutionChordal F i (augFaces K),
      ∀ i, k ≤ i → IsResolutionChordal F i (augFaces K), IsLeray F k (augFaces K),
      regularity (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) ≤ k] := by
  tfae_have 1 → 3 := isLeray_of_isResolutionChordal (isLowerSet_augFaces K) hm
  tfae_have 3 ↔ 2 := isLeray_iff_isResolutionChordal
  tfae_have 2 → 1 := fun h i hi _ => h i hi
  tfae_have 3 ↔ 4 := by rw [regularity_faceRing, lerayNumber_le_iff]
  tfae_finish

omit [Fintype ι] in
/-- If all missing faces of `K` have `d` vertices, then the minimal generators of the face ideal
have degree `d`. -/
theorem degree_eq_of_minimal_faceIdeal {d : ℕ}
    (hm : ∀ f, f ∉ augFaces K → (∀ s ⊂ f, s ∈ augFaces K) → #f = d) {a : ι →₀ ℕ}
    (ha : Minimal (fun b => monomial b (1 : F) ∈ stanleyReisnerIdeal F K.faceIdeal) a) :
    a.degree = d := by
  have h1 : a.support ∉ augFaces K := monomial_mem_faceIdeal.1 ha.prop
  have h2 : a = faceExp a.support := by
    have h3 : faceExp a.support ≤ a := faceExp_le_iff.2 Subset.rfl
    refine le_antisymm (ha.le_of_le (monomial_mem_faceIdeal.2 ?_) h3) h3
    rwa [support_faceExp]
  rw [h2, degree_faceExp]
  refine hm _ h1 fun s hs => ?_
  by_contra hsK
  have h3 : a ≤ faceExp s := ha.le_of_le (monomial_mem_faceIdeal.2 (by rwa [support_faceExp]))
    (faceExp_le_iff.2 hs.1)
  exact hs.2 (support_faceExp s ▸ Finsupp.support_mono h3)

/-- Let all missing faces of `K` have dimension `k`, and let `K` have a missing face. The face ideal
has a `(k + 1)`-linear resolution if and only if the regularity of the face ring is at most `k`. -/
theorem hasLinearResolution_iff_regularity_le [Nonempty ι] (hK : univ ∉ K)
    (hm : ∀ f, f ∉ augFaces K → (∀ s ⊂ f, s ∈ augFaces K) → #f = k + 1) :
    HasLinearResolution (idealPiece (stanleyReisnerIdeal F K.faceIdeal)) (k + 1) ↔
      regularity (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) ≤ k := by
  have hI := isMonomialIdeal_faceIdeal (k := F) K
  have hK' : univ ∉ augFaces K := fun h => h.elim (fun h => univ_nonempty.ne_empty h) hK
  rw [hasLinearResolution_idealPiece_iff hI,
    and_iff_right fun a ha => degree_eq_of_minimal_faceIdeal hm ha,
    regularity_idealPiece hI (faceIdeal_ne_bot hK') faceIdeal_ne_top, Nat.cast_add, Nat.cast_one]
  exact ENat.add_le_add_iff_right ENat.one_ne_top

/-- **Chordality and linear resolutions** (Theorem 5.1 of arXiv:1503.05620). Let `K` be a complex
all of whose missing faces have dimension `k`, not the full simplex, and let `F` be a field. The
following are equivalent: `K` is resolution `i`-chordal for `k ≤ i ≤ 2k - 1`; `K` is resolution
`i`-chordal for all `i ≥ k`; `K` is `k`-Leray; the regularity of the face ring `F[K]` is at most
`k`; the face ideal of `K` has a linear resolution; the Alexander dual of `K` is Cohen–Macaulay over
`F`. -/
theorem isResolutionChordal_tfae_linear [Nonempty ι] (hK : univ ∉ K)
    (hm : ∀ f, f ∉ augFaces K → (∀ s ⊂ f, s ∈ augFaces K) → #f = k + 1) :
    List.TFAE [∀ i, k ≤ i → i < 2 * k → IsResolutionChordal F i (augFaces K),
      ∀ i, k ≤ i → IsResolutionChordal F i (augFaces K), IsLeray F k (augFaces K),
      regularity (ringQuotPiece (stanleyReisnerIdeal F K.faceIdeal)) ≤ k,
      ∃ d, HasLinearResolution (idealPiece (stanleyReisnerIdeal F K.faceIdeal)) d,
      IsCohenMacaulay F K.alexanderDual] := by
  have h := isResolutionChordal_tfae (F := F)
    (missingFacesLE_iff.2 fun f hf hmin => (hm f hf hmin).le)
  have hI := isMonomialIdeal_faceIdeal (k := F) K
  have hK' : univ ∉ augFaces K := fun h => h.elim (fun h => univ_nonempty.ne_empty h) hK
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 4 → 5 := fun h => ⟨k + 1, (hasLinearResolution_iff_regularity_le hK hm).2 h⟩
  tfae_have 5 → 4 := by
    rintro ⟨d, hd⟩
    obtain ⟨a, ha⟩ := exists_bettiNumber_zero_ne_zero hI (faceIdeal_ne_bot hK')
    have h1 := hd 0 a ha
    rw [degree_eq_of_minimal_faceIdeal hm ((bettiNumber_idealPiece_zero_ne_zero_iff hI).1 ha),
      zero_add] at h1
    subst h1
    exact (hasLinearResolution_iff_regularity_le hK hm).1 hd
  tfae_have 5 ↔ 6 := hasLinearResolution_faceIdeal_iff hK
  tfae_finish

/-- **Chordal graphs** (Fact 3.1 (1) of arXiv:1503.05620). The complex of the vertices and the edges
of a finite graph is decomposition `1`-chordal over a field if and only if the graph is chordal. In
particular, this does not depend on the field. -/
theorem isDecompositionChordal_one_iff_isChordal (G : SimpleGraph ι) :
    IsDecompositionChordal F 1 {s | s ∈ cliqueFaces G univ ∧ #s ≤ 2} ↔ IsChordal G := by
  have hS : IsLowerSet {s | s ∈ cliqueFaces G univ ∧ #s ≤ 2} := fun s t hts hs =>
    ⟨cliqueFaces_down G univ s hs.1 t hts, (card_le_card hts).trans hs.2⟩
  have h1 : cliqueComplex ι 1 {s | s ∈ cliqueFaces G univ ∧ #s ≤ 2} = cliqueFaces G univ := by
    ext s
    constructor
    · refine fun h => ⟨subset_univ s, fun u hu v hv huv => ?_⟩
      have h2 := (h {u, v} (insert_subset hu (singleton_subset_iff.2 hv)) (card_pair huv).le).1.2
      exact h2 (by simp) (by simp) huv
    · exact fun h t ht hk => ⟨cliqueFaces_down G univ s h t ht, hk⟩
  have hm : MissingFacesLE (cliqueFaces G univ) (1 + 1) := by
    intro s hs
    obtain ⟨u, hu, v, hv, huv, h2⟩ : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra! h
      exact hs ⟨subset_univ s, fun u hu v hv huv => h u hu v hv huv⟩
    exact ⟨{u, v}, insert_subset hu (singleton_subset_iff.2 hv), fun h =>
      h2 (h.2 (by simp) (by simp) huv), (card_pair huv).le⟩
  rw [isDecompositionChordal_iff_cliqueComplex hS, h1, ← isLeray_one_cliqueFaces_iff F]
  refine ⟨fun h => isLeray_of_isResolutionChordal (fun s t hts hs => cliqueFaces_down G univ s hs t
    hts) hm fun i hi hi' => ?_, fun h => isLeray_iff_isResolutionChordal.1 h 1 le_rfl⟩
  obtain rfl : i = 1 := by omega
  exact h

end TopComb.MonomialIdeals
