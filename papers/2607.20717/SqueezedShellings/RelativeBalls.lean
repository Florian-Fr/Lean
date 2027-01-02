module

public import SqueezedShellings.RestrictionFaces

/-!
# Relative squeezed balls are shellable

Theorems 2.4 and 4.10 and Remark 4.15 of arXiv:2607.20717.

* `SqueezedShellings.theorem_4_10`: **a relative squeezed ball `B(I, J)` is a shellable ball, and
  the order `<_B` is a shelling order of its facets**; `SqueezedShellings.isRestrictionFace_XB`:
  the restriction face of `F` is `X_B(F)`.
* `SqueezedShellings.theorem_2_4`: squeezed balls are shellable.
* `SqueezedShellings.remark_4_15`, `SqueezedShellings.remark_4_15_sub`: the `h`-numbers and the
  stackedness of `B(I, J)` and of `B(I, I - 1)`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t n : ℕ} {I J : Finset (Fin t → ℕ)}
  {tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop}

private theorem isShellingOf_and_restrictionSet (ht : 1 ≤ t) (hI : I ⊆ family n t)
    (hJI : Prec J I) (h : IsTotalOrderFamily n t tot) {m : ℕ} {e : Fin m → Fin t → ℕ}
    (he : IsIncreasingList (ideal I \ ideal J : Finset _) (ballLT t tot I) e) :
    IsShellingOf (relBall I J) (2 * t - 1) (fun j => facet (e j)) ∧
      ∀ j, restrictionSet (fun j => facet (e j)) j = ballFace t (ideal I) (e j) := by
  obtain ⟨h1, h2⟩ := isShellingOrder_facet (isInitialSet_ideal I)
    (isCompatible_of_isTotalOrderFamily h (isInitialSet_ideal I) (ideal_subset_family hI))
    hJI.subset_lowered (fun b hb a ha hle => (isInitialSet_ideal J).mem_of_le b hb a
      ((isInitialSet_ideal I).isAdmissible a ha) hle) ht he.1
    (fun i j hij => ballLT_iff.1 (he.2 i j hij))
  exact ⟨⟨h1, relativeBall_eq_ofFacets he.1⟩, h2⟩

/-- **The restriction face of a facet `F` of `B = B(I) ∖ B(J)` in the order `<_B` is `X_B(F)`.** -/
theorem isRestrictionFace_XB (ht : 1 ≤ t) (hI : I ⊆ family n t) (hJI : Prec J I)
    (h : IsTotalOrderFamily n t tot) {m : ℕ} {e : Fin m → Fin t → ℕ}
    (he : IsIncreasingList (ideal I \ ideal J : Finset _) (ballLT t tot I) e) (j : Fin m) :
    Shelling.IsRestrictionFace (fun j => facet (e j)) j (XB t I (e j)) := by
  obtain ⟨⟨h1, -⟩, h2⟩ := isShellingOf_and_restrictionSet ht hI hJI h he
  obtain ⟨X, hX⟩ := (Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace
    (isShellingOrder_iff.1 h1).1).1 h1 j
  have h3 : e j ∈ ideal I \ ideal J := mem_coe.1 (he.1 ▸ Set.mem_range_self j)
  rwa [XB_eq (mem_sdiff.1 h3).1, ← h2 j, ← hX.eq_restrictionSet]

/-- **Theorem 4.10.** Let `I` and `J` be antichains of `𝓕^{[1,n]}_{2t}` with `J ≺_p I`, and let
`I` be nonempty. Then `B(I, J) = B(I) ∖ B(J)` is a shellable ball of dimension `2t - 1`, and the
total order `<_B` is a shelling order of its facets. -/
theorem theorem_4_10 (ht : 1 ≤ t) (hI : I ⊆ family n t) (hne : I.Nonempty) (hJI : Prec J I)
    (h : IsTotalOrderFamily n t tot) :
    IsSimplicialBall (relBall I J) (2 * t - 1) ∧ (relBall I J).IsShellable (2 * t - 1) ∧
      (IsStrictTotalOrder (ideal I \ ideal J : Finset _) fun b a => ballLT t tot I b.1 a.1) ∧
      ∀ (m : ℕ) (e : Fin m → Fin t → ℕ),
        IsIncreasingList (ideal I \ ideal J : Finset _) (ballLT t tot I) e →
          IsShellingOf (relBall I J) (2 * t - 1) fun j => facet (e j) := by
  refine ⟨⟨?_, LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall
    (isCombinatorialBall_relativeBall (isInitialSet_ideal I) (isInitialSet_ideal J)
      hJI.subset_lowered ht (ideal_nonempty hI hne))⟩, ?_, isStrictTotalOrder_ballLT hI h J,
    fun m e he => (isShellingOf_and_restrictionSet ht hI hJI h he).1⟩
  all_goals obtain ⟨m, e, he⟩ := exists_ball_list hI h J
  · exact (isShellingOf_and_restrictionSet ht hI hJI h he).1.isShellable.isPure
  · exact (isShellingOf_and_restrictionSet ht hI hJI h he).1.isShellable

/-- **Theorem 2.4** (G. Kalai). Every squeezed ball is shellable. -/
theorem theorem_2_4 (ht : 1 ≤ t) (I : Finset (Fin t → ℕ)) : (ball I).IsShellable (2 * t - 1) := by
  rw [← relBall_empty]
  exact isShellable_relativeBall (isInitialSet_ideal I) (isInitialSet_ideal ∅)
    (prec_empty I).subset_lowered ht

/-- **Remark 4.15.** Let `J ≺_p I` with `𝓕(I)` nonempty. The restriction faces of `B(I, J)` have at
most `t` elements, `h_i(B(I, J)) = 0` for `i > t`, and `B(I, J)` is `t`-stacked: its faces of
dimension at most `(2t - 1) - t - 1` belong to the boundary. -/
theorem remark_4_15 (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    (∀ a ∈ ideal I \ ideal J, (XB t I a).card ≤ t) ∧
      (∀ i, t < i → (relBall I J).hNumber (2 * t) i = 0) ∧
      ∀ σ ∈ relBall I J, σ.card + t + 1 ≤ 2 * t → σ ∈ relSphere I J := by
  have hI := isInitialSet_ideal I
  refine ⟨fun a ha => ?_, fun i hi => hNumber_relativeBall_eq_zero hI (isInitialSet_ideal J)
    hJI.subset_lowered ht hne hi, fun σ hσ hc => mem_boundary_of_card_lt hI ht hσ (by omega)⟩
  rw [XB_eq (mem_sdiff.1 ha).1]
  exact card_ballFace_le hI (mem_sdiff.1 ha).1

/-- **Remark 4.15, the case `J = I - 1`.** The restriction faces of `B(I, I - 1)` have less than `t`
elements, `h_i(B(I, I - 1)) = 0` for `i ≥ t`, and `B(I, I - 1)` is `(t - 1)`-stacked: its faces of
dimension at most `(2t - 1) - (t - 1) - 1` belong to the boundary. -/
theorem remark_4_15_sub (ht : 1 ≤ t) (hne : (ideal I).Nonempty) :
    (∀ a ∈ ideal I \ ideal (sub I), (XB t I a).card < t) ∧
      (∀ i, t ≤ i → (relBall I (sub I)).hNumber (2 * t) i = 0) ∧
      ∀ σ ∈ relBall I (sub I), σ.card + (t - 1) + 1 ≤ 2 * t → σ ∈ relSphere I (sub I) := by
  have hI := isInitialSet_ideal I
  simp only [relSphere, relBall, ideal_sub]
  refine ⟨fun a ha => ?_, fun i hi => hNumber_lowered_eq_zero hI ht hne hi,
    fun σ hσ hc => mem_boundary_of_card_le hI ht hσ (by omega)⟩
  rw [XB_eq (mem_sdiff.1 ha).1]
  exact card_ballFace_lt hI (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2

end SqueezedShellings
