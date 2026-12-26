module

public import TopComb.FixedPointTheorems.ReducedLefschetzNumber

/-!
# Invariant faces and the Lefschetz number on reduced homology

Let `f : K → K` be a simplicial map of a finite nonempty simplicial complex. A face `s` with
`f(s) = s` is invariant; its orientation is preserved if `f` permutes the vertices of `s` by an even
permutation, that is, `TopComb.faceSign f s = 1`, and reversed if the permutation is odd, that is,
`TopComb.faceSign f s = -1`. Let `φᵢ⁺` and `φᵢ⁻` be the numbers of the invariant `i`-dimensional
faces of the two kinds, and `Λ` the Lefschetz number on reduced homology
(`TopComb.reducedLefschetzNumber`).

* `TopComb.reducedLefschetzNumber_realizationMap_add_one` (H. Hopf):
  `Λ(|f|) + 1 = ∑ (-1)ⁱ (φᵢ⁺ - φᵢ⁻)`;
* `TopComb.reducedLefschetzNumber_realizationMap_eq_neg_one`: `Λ(|f|) = -1` if there are no
  invariant faces;
* `TopComb.reducedLefschetzNumber_realizationMap_eq_reducedEulerChar`: if `f` fixes the vertices of
  all invariant faces, then `Λ(|f|)` is the reduced Euler characteristic of the subcomplex of the
  faces whose vertices are fixed;
* `TopComb.reducedLefschetzNumber_orderComplexMap`: for an order-preserving map `f` of a finite
  poset, `Λ(|Δ(f)|)` is the Möbius number `μ(0, 1)` of the poset of the fixed points of `f` with an
  additional least and greatest element.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex

namespace TopComb

/-- The values of the sign of a vertex map on a set. -/
theorem faceSign_eq_ite {ι : Type*} (f : ι → ι) (s : Finset ι) :
    faceSign f s = (if faceSign f s = 1 then 1 else 0) - if faceSign f s = -1 then 1 else 0 := by
  classical
  by_cases h : Set.BijOn f s s
  · rw [faceSign_eq_sign h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (facePerm f s h)) with h | h <;> simp [h]
  · simp [faceSign, h]

/-- The signed number of the invariant faces of a finite complex, sorted by dimension. -/
theorem finsum_faceSign_eq_finsum_ncard {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (f : ι → ι) (hfin : K.faces.Finite) :
    ∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (({s | s ∈ K ∧ s.card = i + 1 ∧ faceSign f s = 1}.ncard : ℤ) -
        {s | s ∈ K ∧ s.card = i + 1 ∧ faceSign f s = -1}.ncard) := by
  classical
  have hset (i : ℕ) (e : ℤ) : {s | s ∈ K ∧ s.card = i + 1 ∧ faceSign f s = e} =
      ↑((hfin.toFinset.filter fun s => s.card - 1 = i).filter fun s => faceSign f s = e) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_filter, mem_filter, Set.Finite.mem_toFinset, and_assoc]
    refine and_congr_right fun hs => and_congr_left fun _ => ?_
    have := (K.isRelLowerSet_faces hs).1.card_pos
    change s.card = _ ↔ _
    omega
  let N := hfin.toFinset.sup card
  have hmaps : ∀ s ∈ hfin.toFinset, s.card - 1 ∈ range (N + 1) := fun s hs => by
    have : s.card ≤ N := le_sup (f := card) hs
    exact mem_range.2 (by omega)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← sum_fiberwise_of_maps_to hmaps,
    finsum_eq_sum_of_support_subset (s := range (N + 1))]
  · refine sum_congr rfl fun i _ => ?_
    rw [hset, hset, Set.ncard_coe_finset, Set.ncard_coe_finset, card_filter, card_filter]
    push_cast
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨hs', rfl⟩ := mem_filter.1 hs
    have := (K.isRelLowerSet_faces (hfin.mem_toFinset.1 hs')).1.card_pos
    rw [← faceSign_eq_ite, show s.card + 1 = s.card - 1 + 2 by omega, pow_add, neg_one_sq, mul_one]
  · intro i hi
    by_contra hiN
    refine hi ?_
    have he : hfin.toFinset.filter (fun s => s.card - 1 = i) = ∅ :=
      filter_eq_empty_iff.2 fun s hs h => hiN (mem_coe.2 (h ▸ hmaps s hs))
    dsimp only
    rw [hset, hset, he]
    simp

section Simplicial

variable {ι : Type} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (k : Type) [Field k]

/-- The two Lefschetz numbers of a map of a finite nonempty complex. -/
theorem lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite {ι : Type} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) {k : Type} [Field k]
    (f : C(K.Realization, K.Realization)) :
    f.lefschetzNumber k = reducedLefschetzNumber k f + 1 := by
  have : Finite K.faces := hfin
  have : Finite ι := Finite.of_injective (β := K.faces) (fun v => ⟨{v}, K.singleton_mem v⟩)
    fun _ _ h => singleton_injective (congrArg Subtype.val h)
  have : Nonempty K.Realization := ‹Nonempty ι›.map (AbstractSimplicialComplex.vertex K)
  have : CompactSpace K.Realization := K.compactSpace_realization_iff_finite.2 inferInstance
  have := (isTriangulable_realization K).finiteCWType
  exact TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one f

variable [Nonempty ι]

/-- **The Hopf trace formula for invariant faces** (H. Hopf; Björner, *Topological methods*,
(13.2)). For a simplicial map `f` of a finite nonempty complex,
`Λ(|f|) + 1 = ∑ (-1)ⁱ (φᵢ⁺ - φᵢ⁻)`, where `φᵢ⁺` and `φᵢ⁻` are the numbers of the `i`-dimensional
faces with `f(s) = s` whose orientation is preserved and reversed. -/
theorem reducedLefschetzNumber_realizationMap_add_one (hfin : K.faces.Finite) :
    reducedLefschetzNumber k f.realizationMap + 1 =
      ((∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (({s | s ∈ K ∧ s.card = i + 1 ∧ faceSign f s = 1}.ncard : ℤ) -
        {s | s ∈ K ∧ s.card = i + 1 ∧ faceSign f s = -1}.ncard) : ℤ) : k) := by
  rw [← lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite hfin,
    lefschetzNumber_realizationMap_eq_finsum f k hfin]
  exact congrArg _ (finsum_faceSign_eq_finsum_ncard f hfin)

/-- If a simplicial map `f` of a finite nonempty complex maps no face onto itself, then
`Λ(|f|) = -1`. -/
theorem reducedLefschetzNumber_realizationMap_eq_neg_one (hfin : K.faces.Finite)
    (h : ∀ s ∈ K, s.image f ≠ s) : reducedLefschetzNumber k f.realizationMap = -1 := by
  rw [← add_eq_zero_iff_eq_neg,
    ← lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite hfin]
  by_contra hne
  obtain ⟨s, hs, hs'⟩ := exists_face_image_eq_of_lefschetzNumber_ne_zero hfin hne
  exact h s hs hs'

/-- **Simplicial maps that fix the vertices of the invariant faces** (Björner, *Topological
methods*, (13.5)): `Λ(|f|)` is the reduced Euler characteristic of the subcomplex of the faces whose
vertices are fixed by `f`. -/
theorem reducedLefschetzNumber_realizationMap_eq_reducedEulerChar (hfin : K.faces.Finite)
    (hreg : ∀ s ∈ K, s.image f = s → ∀ v ∈ s, f v = v) :
    reducedLefschetzNumber k f.realizationMap =
      ((Nerve.fullSub K.toPreAbstractSimplicialComplex {v | f v = v}).reducedEulerChar : k) := by
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def, Int.cast_sub, Int.cast_one,
    ← lefschetzNumber_realizationMap_eq_eulerChar f k hfin hreg,
    lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite hfin, add_sub_cancel_right]

end Simplicial

/-- **The Lefschetz number of an order-preserving map** (K. Baclawski, A. Björner; Björner,
*Topological methods*, Section 13). Let `f` be an order-preserving map of a finite nonempty poset
`P`. Then `Λ(|Δ(f)|)` is the Möbius number `μ(0, 1)` of the poset of the fixed points of `f` with an
additional least element `0` and greatest element `1`. -/
theorem reducedLefschetzNumber_orderComplexMap {P : Type} [PartialOrder P] [Finite P] [Nonempty P]
    [DecidableEq P] (f : P →o P) (k : Type) [Field k]
    [LocallyFiniteOrder (WithBot (WithTop {p : P // f p = p}))]
    [DecidableEq (WithBot (WithTop {p : P // f p = p}))] :
    reducedLefschetzNumber k (AbstractSimplicialComplex.orderComplexMap f).realizationMap =
      IncidenceAlgebra.mu k (⊥ : WithBot (WithTop {p : P // f p = p})) ⊤ := by
  have hfin : (orderComplex P).faces.Finite := Set.toFinite _
  have h := lefschetzNumber_realizationMap_eq_finsum
    (AbstractSimplicialComplex.orderComplexMap f) k hfin
  rw [lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite hfin] at h
  rw [mu_withBot_withTop_eq_reducedEulerChar]
  refine add_right_cancel (b := 1) (h.trans ?_)
  rw [show ⇑(AbstractSimplicialComplex.orderComplexMap f) = f from
    funext (AbstractSimplicialComplex.orderComplexMap_apply f)]
  exact_mod_cast congrArg (Int.cast : ℤ → k) (finsum_faceSign_eq_eulerChar_fixedPoints f.monotone)

end TopComb
