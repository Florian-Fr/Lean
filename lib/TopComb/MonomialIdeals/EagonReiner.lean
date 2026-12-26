module

public import TopComb.CohenMacaulay.Purity
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.GraphComplexes.AlexanderDuality
public import TopComb.MonomialIdeals.Regularity

/-!
# Linear resolutions and the Alexander dual

Let `K` be a simplicial complex on finitely many vertices, not the full simplex, `I_K` its face
ideal and `K^∨` its Alexander dual.

* `TopComb.MonomialIdeals.HasLinearResolution`: a multigraded module has a `d`-linear resolution if
  `β_{i,a} ≠ 0` implies `|a| = i + d`.
* `TopComb.MonomialIdeals.hasLinearResolution_idealPiece_iff`: a monomial ideal has a `d`-linear
  resolution if and only if its minimal generators have degree `d` and its regularity is at most
  `d`.
* `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff`: **the theorem of Eagon and Reiner**:
  `I_K` has a linear resolution if and only if `K^∨` is Cohen–Macaulay over `k`. The form with the
  face ring is `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay`.
* `TopComb.MonomialIdeals.projDim_faceRing`: **the theorem of Terai**: `pd k[K] = reg I_{K^∨}`.

## References

* J. A. Eagon and V. Reiner, *Resolutions of Stanley–Reisner rings and Alexander duality*, J. Pure
  Appl. Algebra 130 (1998).
* N. Terai, *Alexander duality theorem and Stanley–Reisner rings*, 1999.
* C. A. Francisco, J. Mermin and J. Schweig, *A survey of Stanley–Reisner theory*.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.MonomialIdeals

variable {ι : Type*} {k : Type*} [Field k] [Fintype ι] [LinearOrder ι]

/-! ### Linear resolutions -/

/-- A multigraded module has a **`d`-linear resolution** if `β_{i,a} ≠ 0` implies `|a| = i + d`.
The module `0` has this property for all `d`. -/
def HasLinearResolution {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι k) M] [Module k M]
    [IsScalarTower k (MvPolynomial ι k) M] (𝓜 : (ι →₀ ℕ) → Submodule k M) (d : ℕ) : Prop :=
  ∀ i a, bettiNumber 𝓜 i a ≠ 0 → a.degree = i + d

/-- If the monomials of a monomial ideal have degree at least `d`, then `β_{i,a}(I) ≠ 0` implies
`|a| ≥ i + d`. -/
theorem add_le_degree_of_bettiNumber_ne_zero {I : Ideal (MvPolynomial ι k)} (hI : IsMonomialIdeal I)
    {d : ℕ} (hd : ∀ m : ι →₀ ℕ, monomial m (1 : k) ∈ I → d ≤ m.degree) {i : ℕ} {a : ι →₀ ℕ}
    (h : bettiNumber (idealPiece I) i a ≠ 0) : i + d ≤ a.degree := by
  rw [Ne, bettiNumber_idealPiece_eq_zero_iff hI] at h
  obtain ⟨τ, hτ, hc⟩ : ∃ τ ∈ upperKoszul I a, τ.card = i := by
    by_contra! hcon
    exact h (Leray.acyc_of_card_ne hcon)
  have h1 := hd _ hτ.2
  have h2 : (a - faceExp τ).degree + τ.card = a.degree := by
    rw [← degree_faceExp τ, ← map_add, tsub_add_cancel_of_le hτ.1]
  omega

/-- A monomial ideal has a `d`-linear resolution if and only if its minimal generators have degree
`d` and its regularity is at most `d`. -/
theorem hasLinearResolution_idealPiece_iff {I : Ideal (MvPolynomial ι k)} (hI : IsMonomialIdeal I)
    {d : ℕ} : HasLinearResolution (idealPiece I) d ↔
      (∀ a : ι →₀ ℕ, Minimal (fun b => monomial b (1 : k) ∈ I) a → a.degree = d) ∧
        regularity (idealPiece I) ≤ d := by
  constructor
  · refine fun h => ⟨fun a ha => ?_, regularity_le_iff.mpr fun i a ha => ?_⟩
    · rw [h 0 a ((bettiNumber_idealPiece_zero_ne_zero_iff hI).mpr ha), zero_add]
    · rw [h i a ha, Nat.add_sub_cancel_left]
  · rintro ⟨h1, h2⟩ i a h
    have h3 := add_le_degree_of_bettiNumber_ne_zero hI (d := d) (fun m hm => ?_) h
    · have h4 := regularity_le_iff.mp h2 i a h
      rw [Nat.cast_le] at h4
      omega
    · obtain ⟨b, hbm, hb⟩ := exists_minimal_le_of_wellFoundedLT
        (fun b : ι →₀ ℕ => monomial b (1 : k) ∈ I) m hm
      exact (h1 b hb).symm.le.trans (Finsupp.degree_mono hbm)

/-! ### The links in the Alexander dual -/

variable [Nonempty ι] {K : PreAbstractSimplicialComplex ι}

omit [LinearOrder ι] in
theorem dualOn_univ_augFaces [DecidableEq ι] (hK : univ ∉ K) :
    Leray.dualOn univ (augFaces K) = augFaces K.alexanderDual := by
  ext s
  rw [Leray.mem_dualOn, mem_alexanderDual_iff_compl hK, ← compl_eq_univ_sdiff]
  exact and_iff_right (subset_univ s)

omit [Fintype ι] [Nonempty ι] in
/-- The faces of the link of a face, with the empty face, are the link in `augFaces L`. -/
theorem augFaces_link_eq {L : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ augFaces L) : augFaces (link L σ) = Leray.link (augFaces L) σ := by
  ext τ
  rw [mem_augFaces_link hσ, Leray.mem_link]

/-- The Betti numbers of the face ideal of `K` and the links in the Alexander dual. -/
theorem bettiNumber_faceIdeal_eq_zero_iff (hK : univ ∉ K) {i : ℕ} {W : Finset ι} :
    bettiNumber (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) i (faceExp W) = 0 ↔
      Acyc k (Leray.link (augFaces K.alexanderDual) Wᶜ) i := by
  rw [bettiNumber_faceIdeal, finrank_homologyOfCard_eq_zero_iff, dualOn_univ_augFaces hK]

/-- A nonzero Betti number of the face ideal of `K` is in the degree of the complement of a face of
the Alexander dual with a link that has homology. -/
theorem exists_face_of_bettiNumber_ne_zero (hK : univ ∉ K) {i : ℕ} {a : ι →₀ ℕ}
    (h : bettiNumber (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) i a ≠ 0) :
    ∃ σ ∈ augFaces K.alexanderDual, a = faceExp σᶜ ∧
      ¬ Acyc k (Leray.link (augFaces K.alexanderDual) σ) i := by
  have ha : ∀ v, a v ≤ 1 :=
    not_not.mp (mt (bettiNumber_faceIdeal_eq_zero_of_not_le_one K i) h)
  rw [eq_faceExp_support ha, Ne, bettiNumber_faceIdeal_eq_zero_iff hK] at h
  refine ⟨a.supportᶜ, ?_, by rw [compl_compl, ← eq_faceExp_support ha], h⟩
  by_contra hσ
  refine h (Leray.acyc_of_card_ne fun s hs => absurd ?_ hσ)
  exact isLowerSet_augFaces _ subset_union_right hs.2

/-! ### The theorem of Eagon and Reiner -/

/-- If `I_K` has a `d`-linear resolution, then the faces of the Alexander dual are contained in
faces with exactly `n - d` vertices. -/
theorem HasLinearResolution.card_add_le (hK : univ ∉ K) {d : ℕ}
    (h : HasLinearResolution (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) d) {σ : Finset ι}
    (hσ : σ ∈ augFaces K.alexanderDual) : σ.card + d ≤ Fintype.card ι := by
  obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite (augFaces K.alexanderDual)).exists_le_maximal hσ
  have h1 : bettiNumber (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) 0 (faceExp τᶜ) ≠ 0 := by
    rw [Ne, bettiNumber_faceIdeal_eq_zero_iff hK, compl_compl, acyc_zero_iff, not_imp]
    refine ⟨⟨disjoint_empty_left _, by rw [empty_union]; exact hτ.prop⟩, ?_⟩
    rintro ⟨v, hv1, hv2⟩
    have := hτ.le_of_ge hv2 subset_union_right
    exact disjoint_singleton_left.mp hv1 (this (mem_union_left _ (mem_singleton_self v)))
  have h2 := h _ _ h1
  rw [degree_faceExp, card_compl] at h2
  have h3 := card_le_card hστ
  have h4 := card_le_univ τ
  omega

/-- **The theorem of Eagon and Reiner.** Let `K` be a complex on a finite set of vertices, not the
full simplex, and `k` a field. The face ideal of `K` has a linear resolution if and only if the
Alexander dual of `K` is Cohen–Macaulay over `k`. -/
theorem hasLinearResolution_faceIdeal_iff (hK : univ ∉ K) :
    (∃ d, HasLinearResolution (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) d) ↔
      IsCohenMacaulay k K.alexanderDual := by
  constructor
  · rintro ⟨d, h⟩ σ hσ τ hτ
    rw [isAcyclicBelow_iff]
    intro j hj
    rw [augFaces_link_eq hσ]
    by_contra hA
    have h1 : bettiNumber (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) j (faceExp σᶜ) ≠ 0 := by
      rwa [Ne, bettiNumber_faceIdeal_eq_zero_iff hK, compl_compl]
    have h2 := h _ _ h1
    rw [degree_faceExp, card_compl] at h2
    have hτ' : τ ∈ augFaces (link K.alexanderDual σ) := .inr hτ
    rw [mem_augFaces_link hσ] at hτ'
    have h3 := h.card_add_le hK hτ'.2
    rw [card_union_of_disjoint hτ'.1] at h3
    have h4 := card_le_univ σ
    omega
  · intro h
    obtain ⟨N, hN, hN'⟩ : ∃ N, (∀ σ ∈ augFaces K.alexanderDual, σ.card ≤ N) ∧
        ∀ σ ∈ augFaces K.alexanderDual, ∃ τ ∈ augFaces (link K.alexanderDual σ),
          τ.card + σ.card = N := by
      by_cases hbot : K.alexanderDual = ⊥
      · have h0 : ∀ σ ∈ augFaces K.alexanderDual, σ = ∅ := by
          rintro σ (hσ | hσ)
          · exact hσ
          · rw [hbot] at hσ
            exact absurd hσ notMem_bot
        exact ⟨0, fun σ hσ => by rw [h0 σ hσ, card_empty], fun σ hσ =>
          ⟨∅, empty_mem_augFaces, by rw [h0 σ hσ, card_empty]⟩⟩
      · obtain ⟨d, hd⟩ := h.exists_isPure (n := Fintype.card ι) fun τ _ => card_le_univ τ
        have hle : ∀ σ ∈ augFaces K.alexanderDual, σ.card ≤ d + 1 := by
          rintro σ (rfl | hσ)
          · exact Nat.zero_le _
          · exact hd.card_le hσ
        refine ⟨d + 1, hle, fun σ hσ => ?_⟩
        rcases (hle σ hσ).eq_or_lt with h1 | h1
        · exact ⟨∅, empty_mem_augFaces, by rw [h1, card_empty, zero_add]⟩
        · obtain ⟨τ, hτ, hτd⟩ := exists_mem_link_card_eq hd hbot hσ (Nat.lt_succ_iff.mp h1)
          exact ⟨τ, .inr hτ, by omega⟩
    refine ⟨Fintype.card ι - N, fun i a hia => ?_⟩
    obtain ⟨σ, hσ, rfl, hA⟩ := exists_face_of_bettiNumber_ne_zero hK hia
    rw [degree_faceExp, card_compl]
    have h1 : ¬ i < N - σ.card := fun hlt => hA <| by
      obtain ⟨τ, hτ, hτN⟩ := hN' σ hσ
      rcases hτ with rfl | hτ
      · rw [card_empty] at hτN
        omega
      · rw [← augFaces_link_eq hσ]
        exact isAcyclicBelow_iff.mp (h σ hσ τ hτ) i (by omega)
    have h2 : ¬ N - σ.card < i := fun hlt => hA <| Leray.acyc_of_card_ne fun s hs => by
      have := hN _ hs.2
      rw [card_union_of_disjoint hs.1] at this
      omega
    have h3 := hN σ hσ
    have h4 : N ≤ Fintype.card ι := by
      obtain ⟨τ, hτ, hτN⟩ := hN' σ hσ
      rw [mem_augFaces_link hσ] at hτ
      rw [← hτN, ← card_union_of_disjoint hτ.1]
      exact card_le_univ _
    omega

/-- **The theorem of Eagon and Reiner for the face ring.** If `K` is not the full simplex, the face
ideal of `K` has a linear resolution if and only if the face ring of the Alexander dual of `K` is a
Cohen–Macaulay ring. -/
theorem hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay (hK : univ ∉ K) :
    (∃ d, HasLinearResolution (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) d) ↔
      TauCeti.Ring.IsCohenMacaulay (K.alexanderDual.StanleyReisnerRing k) := by
  rw [hasLinearResolution_faceIdeal_iff hK, ringIsCohenMacaulay_stanleyReisnerRing_iff]

/-! ### The theorem of Terai -/

omit [Nonempty ι] in
theorem faceIdeal_ne_bot (hK : univ ∉ augFaces K) : stanleyReisnerIdeal k K.faceIdeal ≠ ⊥ := by
  intro h
  have h1 : monomial (faceExp univ) (1 : k) ∈ stanleyReisnerIdeal k K.faceIdeal :=
    monomial_mem_faceIdeal.mpr (by rwa [support_faceExp])
  rw [h, Ideal.mem_bot, monomial_eq_zero] at h1
  exact one_ne_zero h1

/-- The projective dimension of the face ideal of `K` is the regularity of the face ring of the
Alexander dual. -/
theorem projDim_faceIdeal (hK : univ ∉ K) :
    projDim (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) =
      regularity (ringQuotPiece (stanleyReisnerIdeal k K.alexanderDual.faceIdeal)) := by
  rw [regularity_faceRing]
  refine le_antisymm (projDim_le_iff.mpr fun i a h => le_iInf₂ fun d hd => ?_) ?_
  · obtain ⟨σ, hσ, -, hA⟩ := exists_face_of_bettiNumber_ne_zero hK h
    rw [Nat.cast_le]
    by_contra! hlt
    rcases i with _ | i
    · omega
    · exact hA ((Leray.isLeray_iff_link (isLowerSet_augFaces _) (Set.toFinite _)).mp hd σ hσ i
        (by omega))
  · by_cases htop : projDim (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) = ⊤
    · rw [htop]; exact le_top
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hr, Leray.lerayNumber_le_iff,
      Leray.isLeray_iff_link (isLowerSet_augFaces _) (Set.toFinite _)]
    intro σ _ i hi
    by_contra hA
    have h1 : bettiNumber (idealPiece (stanleyReisnerIdeal k K.faceIdeal)) (i + 1)
        (faceExp σᶜ) ≠ 0 := by
      rwa [Ne, bettiNumber_faceIdeal_eq_zero_iff hK, compl_compl]
    have h2 := le_projDim h1
    rw [← hr, Nat.cast_le] at h2
    omega

/-- **The theorem of Terai.** Let `K` be a complex on a finite set of vertices, not the full
simplex. The projective dimension of the face ring of `K` is the regularity of the face ideal of the
Alexander dual. -/
theorem projDim_faceRing (hK : univ ∉ K) :
    projDim (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) =
      regularity (idealPiece (stanleyReisnerIdeal k K.alexanderDual.faceIdeal)) := by
  have h1 : univ ∉ augFaces K := by rwa [mem_augFaces_of_nonempty univ_nonempty]
  have h2 : univ ∉ augFaces K.alexanderDual := by
    rw [mem_alexanderDual_iff_compl hK, compl_univ, not_not]
    exact empty_mem_augFaces
  rw [projDim_ringQuotPiece (isMonomialIdeal_faceIdeal K) (faceIdeal_ne_bot h1) faceIdeal_ne_top,
    projDim_faceIdeal hK, regularity_idealPiece (isMonomialIdeal_faceIdeal _) (faceIdeal_ne_bot h2)
      faceIdeal_ne_top]

end TopComb.MonomialIdeals
