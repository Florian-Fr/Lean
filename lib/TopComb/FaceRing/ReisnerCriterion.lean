module

public import TopComb.FaceRing.Koszul
public import TopComb.FaceRing.Reisner

/-!
# Reisner's criterion

G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976), 30–49: the face
ring of a finite complex `K` over a field `k` is Cohen–Macaulay if and only if the reduced homology
of the link of every face, including the empty face, vanishes in the degrees below the dimension of
the link, that is, if `K` is Cohen–Macaulay over `k` (`TopComb.IsCohenMacaulay`).

* `TopComb.FaceRing.isCohenMacaulay_of_isWeaklyRegular`: **the necessity**: if the faces of `K` have
  at most `d + 1` vertices and polynomials without constant term form a weakly regular sequence of
  length `d + 1` on the face ring, `K` is pure of dimension `d` and Cohen–Macaulay over `k`.
* `TopComb.FaceRing.isCohenMacaulay_iff_exists_isWeaklyRegular`: **Reisner's criterion**, over an
  infinite field, in terms of regular sequences of linear forms.

The proof of the necessity uses the Koszul complex of the face ring (`TopComb.FaceRing.Koszul`).
-/

public section

open MvPolynomial PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  RingTheory.Sequence

namespace TopComb.FaceRing

variable {ι : Type*} {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- Linear forms have no constant term. -/
theorem toMvPolynomial_mem_span_X {R : Type*} [CommRing R] {n : ℕ} [Fintype ι]
    (Θ : Matrix (Fin n) ι R) (i : Fin n) :
    Θ.toMvPolynomial i ∈ Ideal.span (Set.range (X : ι → MvPolynomial ι R)) := by
  rw [Matrix.toMvPolynomial]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [← mul_one (Θ i v), ← C_mul_monomial]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

/-- If the Koszul cohomology of the face ring for the variables vanishes in the degrees below
`d + 1`, the homology of the link of every face `σ` vanishes in the degrees below `d - |σ|`. -/
theorem isAcyclicBelow_link_of_koszulExact [LinearOrder ι]
    (h : ∀ i < d + 1, KoszulExact (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i)
    {σ : Finset ι} (hσ : σ ∈ augFaces K) : IsAcyclicBelow k (link K σ) (d + 1 - σ.card) := by
  refine isAcyclicBelow_iff.mpr fun j hj => ?_
  have hlink : augFaces (link K σ) = Leray.link (augFaces K) σ :=
    Set.ext fun τ => (mem_augFaces_link hσ).trans Leray.mem_link.symm
  rw [hlink]
  exact acyc_link_of_forall_disjoint k σ (fun s t hts hs => augFaces_down s hs t hts) (r := d + 1)
    (fun U i hi => acyc_restriction_of_koszulExact (h _ hi)) (by omega)

/-- **The necessity in Reisner's criterion.** Let the faces of the finite complex `K` have at most
`d + 1` vertices, and let `d + 1` polynomials without constant term form a weakly regular sequence on
the face ring `k[K]`. Then `K` is pure of dimension `d` and Cohen–Macaulay over `k`. -/
theorem isCohenMacaulay_of_isWeaklyRegular [DecidableEq ι] (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d + 1) {rs : List (MvPolynomial ι k)}
    (hrs : ∀ r ∈ rs, r ∈ Ideal.span (Set.range (X : ι → MvPolynomial ι k)))
    (hlen : rs.length = d + 1) (h : IsWeaklyRegular (K.StanleyReisnerRing k) rs) :
    K.IsPure d ∧ K ≠ ⊥ ∧ IsCohenMacaulay k K := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  have hl : ∀ σ ∈ augFaces K, IsAcyclicBelow k (link K σ) (d + 1 - σ.card) := fun σ hσ =>
    isAcyclicBelow_link_of_koszulExact
      (fun i hi => koszulExact_of_isWeaklyRegular X hrs h (hlen ▸ hi)) hσ
  refine ⟨isPure_of_isAcyclicBelow_link hK hd hl, ?_, isCohenMacaulay_of_isAcyclicBelow_link hd hl⟩
  rintro rfl
  have := hl ∅ empty_mem_augFaces
  rw [link_empty] at this
  obtain ⟨v, hv⟩ := (this.mono (by simp)).exists_mem
  exact notMem_bot hv

/-- **Reisner's criterion** (G. A. Reisner, 1976). Let `K` be a complex of dimension `d` on a finite
vertex set, and let `k` be an infinite field. Then `K` is Cohen–Macaulay over `k` if and only if the
face ring `k[K]` has a regular sequence of `d + 1` linear forms. The number `d + 1` is the Krull
dimension of `k[K]`. -/
theorem isCohenMacaulay_iff_exists_isWeaklyRegular [Fintype ι] [DecidableEq ι] [Infinite k]
    (hd : ∀ σ ∈ K, σ.card ≤ d + 1) (hσ : ∃ σ ∈ K, σ.card = d + 1) :
    IsCohenMacaulay k K ↔
      ∃ Θ : Matrix (Fin (d + 1)) ι k, IsWeaklyRegular (K.StanleyReisnerRing k) (formList Θ) := by
  constructor
  · intro hK
    obtain ⟨σ, hσK, hc⟩ := hσ
    have hmax : Maximal (· ∈ K) σ := ⟨hσK, fun τ hτ hs =>
      (Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hd τ hτ)).ge⟩
    have hpure : K.IsPure d := by
      have := hK.isPure hmax
      rwa [hc, Nat.add_sub_cancel] at this
    obtain ⟨Θ, hΘ⟩ := exists_spansInitial_of_infinite k (d + 1) K
    exact ⟨Θ, isWeaklyRegular_formList_of_isCohenMacaulay hK hpure
      (fun h => notMem_bot (h ▸ hσK)) hΘ⟩
  · rintro ⟨Θ, hΘ⟩
    refine (isCohenMacaulay_of_isWeaklyRegular (Set.toFinite _) hd (fun r hr => ?_)
      (length_formList Θ) hΘ).2.2
    rw [formList, List.mem_map] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact toMvPolynomial_mem_span_X Θ i

end TopComb.FaceRing
