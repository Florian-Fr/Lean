module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# The tolerance matroids of a matroid

Let `M` be a matroid with rank function `r` on a finite ground set, and let `t` be a natural number.
The sets `I` with `|I| ≤ r(I) + t` are the independent sets of a matroid
(`TopComb.Leray.toleranceMatroid`): they are the unions of an independent set of `M` and a set of at
most `t` elements (`TopComb.Leray.toleranceMatroid_indep_iff_exists`). The rank of a set `A` in this
matroid is `min(|A|, r(A) + t)` (`TopComb.Leray.toleranceMatroid_eRk`). For `t = 0` it is `M`
(`TopComb.Leray.toleranceMatroid_zero`).

The matroid is the union of `M` and the uniform matroid of rank `t`. Its independent sets form the
`t`-tolerance complex of `M`.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for d-collapsible and d-Leray
  complexes*, arXiv:2305.12360, Section 3.
-/

@[expose] public section

noncomputable section

namespace TopComb.Leray

variable {α : Type*} (M : Matroid α) [hM : M.Finite] (t : ℕ)

/-- The **tolerance matroid** of a matroid `M` on a finite ground set: the independent sets are the
sets `I` with `|I| ≤ r(I) + t`, where `r` is the rank function of `M` (Lemma 3.1 of
arXiv:2305.12360). -/
def toleranceMatroid : Matroid α :=
  (IndepMatroid.ofFinite hM.ground_finite
    (fun I => I ⊆ M.E ∧ I.encard ≤ M.eRk I + t)
    ⟨Set.empty_subset _, by simp⟩
    (fun I J hJ hIJ => by
      refine ⟨hIJ.trans hJ.1, ?_⟩
      have h1 := M.eRk_le_eRk_add_eRk_sdiff hIJ
      have h2 := M.eRk_le_encard (J \ I)
      have h3 := Set.encard_sdiff_add_encard_of_subset hIJ
      have hfin : (J \ I).encard ≠ ⊤ :=
        Set.encard_ne_top_iff.2 ((hM.ground_finite.subset hJ.1).sdiff)
      refine (ENat.add_le_add_iff_left hfin).1 ?_
      calc (J \ I).encard + I.encard = J.encard := h3
        _ ≤ M.eRk J + t := hJ.2
        _ ≤ (M.eRk I + (J \ I).encard) + t := by gcongr; exact h1.trans (by gcongr)
        _ = (J \ I).encard + (M.eRk I + t) := by ac_rfl)
    (fun I J hI hJ hIJ => by
      have hIfin := hM.ground_finite.subset hI.1
      have hJfin := hM.ground_finite.subset hJ.1
      have hlt : I.encard < J.encard := by
        rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq]
        exact_mod_cast hIJ
      rcases hI.2.lt_or_eq with h | h
      · obtain ⟨e, heJ, heI⟩ : ∃ e ∈ J, e ∉ I :=
          Set.not_subset.1 fun hJI => absurd (Set.encard_le_encard hJI) (not_le.2 hlt)
        refine ⟨e, heJ, heI, Set.insert_subset (hJ.1 heJ) hI.1, ?_⟩
        rw [Set.encard_insert_of_notMem heI]
        exact (Order.add_one_le_of_lt h).trans (by gcongr; exact M.eRk_mono (Set.subset_insert _ _))
      · have hr : M.eRk I < M.eRk J := by
          by_contra hcon
          have h1 : J.encard ≤ I.encard := by
            rw [h]
            exact hJ.2.trans (by gcongr; exact not_lt.1 hcon)
          exact absurd h1 (not_le.2 hlt)
        obtain ⟨e, he, heq⟩ := M.exists_eRk_insert_eq_add_one_of_lt hr
        refine ⟨e, he.1, he.2, Set.insert_subset (hJ.1 he.1) hI.1, ?_⟩
        rw [Set.encard_insert_of_notMem he.2, heq, h]
        exact le_of_eq (by ac_rfl))
    fun I hI => hI.1).matroid

@[simp] theorem toleranceMatroid_ground : (toleranceMatroid M t).E = M.E := rfl

theorem toleranceMatroid_indep_iff {I : Set α} :
    (toleranceMatroid M t).Indep I ↔ I ⊆ M.E ∧ I.encard ≤ M.eRk I + t := Iff.rfl

instance toleranceMatroid_finite : (toleranceMatroid M t).Finite := ⟨hM.ground_finite⟩

/-- The tolerance matroid for `t = 0` is the matroid itself. -/
@[simp] theorem toleranceMatroid_zero : toleranceMatroid M 0 = M := by
  refine Matroid.ext_indep rfl fun I hI => ?_
  have hfin : M.IsRkFinite I := M.isRkFinite_set I
  rw [toleranceMatroid_indep_iff, Nat.cast_zero, add_zero]
  exact ⟨fun h => hfin.indep_of_encard_le_eRk h.2, fun h => ⟨hI, h.eRk_eq_encard.ge⟩⟩

/-- **The rank function of the tolerance matroid** is `min(|A|, r(A) + t)` (Lemma 3.2 of
arXiv:2305.12360). -/
theorem toleranceMatroid_eRk {A : Set α} (hA : A ⊆ M.E) :
    (toleranceMatroid M t).eRk A = min A.encard (M.eRk A + t) := by
  refine le_antisymm (le_min (Matroid.eRk_le_encard _ _) ?_) ?_
  · refine Matroid.eRk_le_iff.2 fun I hIA hI => hI.2.trans ?_
    gcongr
    exact M.eRk_mono hIA
  · obtain ⟨J, hJ⟩ := M.exists_isBasis A hA
    have hJr := hJ.eRk_eq_encard
    -- a set between a basis of `A` and `A`
    obtain ⟨U, hJU, hUA, hU⟩ : ∃ U, J ⊆ U ∧ U ⊆ A ∧ U.encard = min A.encard (M.eRk A + t) :=
      Set.exists_superset_subset_encard_eq hJ.subset
        (le_min (Set.encard_le_encard hJ.subset) (by rw [hJr]; exact le_self_add)) (min_le_left _ _)
    refine Matroid.le_eRk_iff.2 ⟨U, hUA, ⟨hUA.trans hA, ?_⟩, hU⟩
    rw [hU]
    refine (min_le_right _ _).trans ?_
    gcongr
    rw [hJr, ← hJ.indep.eRk_eq_encard]
    exact M.eRk_mono hJU

/-- The independent sets of the tolerance matroid are the unions of an independent set of `M` and a
set of at most `t` elements; that is, the tolerance matroid is the union of `M` and the uniform
matroid of rank `t`. -/
theorem toleranceMatroid_indep_iff_exists {I : Set α} : (toleranceMatroid M t).Indep I ↔
    I ⊆ M.E ∧ ∃ J ⊆ I, M.Indep J ∧ (I \ J).encard ≤ t := by
  rw [toleranceMatroid_indep_iff]
  refine and_congr_right fun hI => ⟨fun h => ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := M.exists_isBasis I hI
    refine ⟨J, hJ.subset, hJ.indep, ?_⟩
    have hfin : J.encard ≠ ⊤ :=
      Set.encard_ne_top_iff.2 (hM.ground_finite.subset (hJ.subset.trans hI))
    rw [hJ.eRk_eq_encard, ← Set.encard_sdiff_add_encard_of_subset hJ.subset, add_comm] at h
    exact (ENat.add_le_add_iff_left hfin).1 h
  · rintro ⟨J, hJI, hJ, h⟩
    rw [← Set.encard_sdiff_add_encard_of_subset hJI, add_comm, ← hJ.eRk_eq_encard]
    exact add_le_add (M.eRk_mono hJI) h

end TopComb.Leray
