module

public import DimensionalHelly.Defs
public import DimensionalHelly.KimLew
public import TopComb.Leray.ToleranceMatroid
public import Mathlib.Combinatorics.Matroid.Sum

/-!
# The join of a skeleton and a simplex

The construction of Section 7 of arXiv:2609.36242. Let `V` be the disjoint union of `E` and `Q`. In
the formal statements `E` is a finite set of vertices and `Q` is its complement.

* `skeletonJoin d E`: the complex `X_d(E, Q)` of all sets with at most `d` elements in `E`.
* `uniformMatroid a E`: the uniform matroid `U_{a,E}`.
* `sumMatroid a E`: the matroid `U_{a,E} ⊕ U_{b,Q}` with `b = |Q|`.
* `observation_7_1_i`, `observation_7_1_ii_isBase`, `observation_7_1_ii_outside`,
  `observation_7_1_iii`: Observation 7.1.
* `kimLewCondition_skeletonJoin`: the Kim–Lew condition for this complex and matroid.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The complex `X_d(E, Q)`, the join of the `(d - 1)`-skeleton of the simplex on `E` and the full
simplex on the complement `Q` of `E`: the sets with at most `d` elements in `E`. -/
def skeletonJoin (d : ℕ) (E : Finset α) : Set (Finset α) := {S | #(S ∩ E) ≤ d}

/-- The `(d - 1)`-skeleton `K_d(E)` of the simplex on `E`: the subsets of `E` with at most `d`
elements. -/
def skeleton (d : ℕ) (E : Finset α) : Set (Finset α) := {S | S ⊆ E ∧ #S ≤ d}

/-- The uniform matroid `U_{a,E}` on the finite set `E`: the independent sets are the subsets of `E`
with at most `a` elements. -/
def uniformMatroid (a : ℕ) (E : Finset α) : Matroid α :=
  haveI : (Matroid.loopyOn (E : Set α)).Finite := ⟨E.finite_toSet⟩
  toleranceMatroid (Matroid.loopyOn (E : Set α)) a

/-- The matroid `U_{a,E} ⊕ U_{b,Q}`, where `Q` is the complement of `E` and `b = |Q|`. -/
def sumMatroid (a : ℕ) (E : Finset α) : Matroid α :=
  (uniformMatroid a E).disjointSum (uniformMatroid #Eᶜ Eᶜ) (by
    change Disjoint (E : Set α) ((Eᶜ : Finset α) : Set α)
    rw [disjoint_coe]
    exact disjoint_compl_right)

variable {R : Type*} [CommRing R] {d a : ℕ} {E : Finset α}

omit [LinearOrder α] [Fintype α] in
theorem uniformMatroid_indep_iff {S : Finset α} :
    (uniformMatroid a E).Indep S ↔ S ⊆ E ∧ #S ≤ a := by
  have : (Matroid.loopyOn (E : Set α)).Finite := ⟨E.finite_toSet⟩
  have h0 : (Matroid.loopyOn (E : Set α)).eRk S = 0 := by simp
  rw [uniformMatroid, toleranceMatroid_indep_iff, h0, zero_add, Matroid.loopyOn_ground,
    Set.encard_coe_eq_coe_finsetCard, coe_subset, Nat.cast_le]

theorem sumMatroid_ground : (sumMatroid a E).E = Set.univ := by
  rw [sumMatroid, Matroid.disjointSum_ground_eq]
  change (E : Set α) ∪ ((Eᶜ : Finset α) : Set α) = Set.univ
  rw [← coe_union, union_compl, coe_univ]

theorem sumMatroid_indep_iff {S : Finset α} : (sumMatroid a E).Indep S ↔ #(S ∩ E) ≤ a := by
  rw [sumMatroid, Matroid.disjointSum_indep_iff]
  change (uniformMatroid a E).Indep (S ∩ E : Set α) ∧
    (uniformMatroid #Eᶜ Eᶜ).Indep (S ∩ (Eᶜ : Finset α) : Set α) ∧
      (S : Set α) ⊆ (E : Set α) ∪ ((Eᶜ : Finset α) : Set α) ↔ _
  rw [← coe_inter, ← coe_inter, ← coe_union, coe_subset, uniformMatroid_indep_iff,
    uniformMatroid_indep_iff, union_compl]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨inter_subset_right, h⟩,
    ⟨inter_subset_right, card_le_card inter_subset_right⟩, subset_univ _⟩⟩

omit [Fintype α] in
theorem isLowerSet_skeletonJoin (d : ℕ) (E : Finset α) : IsLowerSet (skeletonJoin d E) :=
  fun _ _ hst hs => (card_le_card (inter_subset_inter_right hst)).trans hs

/-- **Observation 7.1 (i) of arXiv:2609.36242**, first part: the complex `X_d(E, Q)` is `d`-Leray.
-/
theorem observation_7_1_i (R : Type*) [CommRing R] (d : ℕ) (E : Finset α) :
    IsLeray R d (skeletonJoin d E) := by
  refine isLeray_iff_acyc.2 fun W n hn => ?_
  by_cases hW : ∃ v ∈ W, v ∉ E
  · obtain ⟨v, hvW, hvE⟩ := hW
    refine acyc_of_cone R (S := induced (skeletonJoin d E) W) (v := v)
      (fun s hs => ⟨?_, insert_subset hvW hs.2⟩) n
    change #(insert v s ∩ E) ≤ d
    rw [insert_inter_of_notMem hvE]
    exact hs.1
  · push Not at hW
    refine acyc_of_card_ne fun s hs => ?_
    have h1 : #(s ∩ E) ≤ d := hs.1
    rw [inter_eq_left.2 (hs.2.trans hW)] at h1
    omega

omit [Fintype α] in
/-- **Observation 7.1 (i) of arXiv:2609.36242**, second part: the Leray number of the skeleton
`K_d(E)` is `d` if `E` has at least `d + 1` elements. -/
theorem observation_7_1_i_skeleton [Nontrivial R] (hE : d + 1 ≤ #E) :
    lerayNumber R (skeleton d E) = d := by
  refine le_antisymm (isLeray_of_card_le (S := skeleton d E) fun s hs => hs.2).lerayNumber_le ?_
  by_contra! hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
  rw [← hn] at hlt
  have hnd : n < d := by exact_mod_cast hlt
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hE
  have h1 := (lerayNumber_le_iff.1 hn.ge).mem_of_forall_card_le (W := T) fun s hs hsc =>
    ⟨hs.trans hT, by omega⟩
  have := h1.2
  omega

theorem card_inter_of_isBase (ha : a ≤ #E) {B : Finset α} (hB : (sumMatroid a E).IsBase B) :
    #(B ∩ E) = a ∧ Eᶜ ⊆ B := by
  have h1 := sumMatroid_indep_iff.1 hB.indep
  have hins {v : α} (hv : v ∉ B) : a < #(insert v B ∩ E) := by
    by_contra! h
    have h2 := (hB.insert_dep ⟨by rw [sumMatroid_ground]; exact Set.mem_univ v, hv⟩).not_indep
    rw [← coe_insert, sumMatroid_indep_iff] at h2
    exact h2 h
  constructor
  · by_contra hne
    obtain ⟨v, hvE, hvB⟩ : ∃ v ∈ E, v ∉ B := by
      by_contra! h
      rw [inter_eq_right.2 h] at h1 hne
      omega
    have h2 := hins hvB
    rw [insert_inter_of_mem hvE] at h2
    have h3 := card_insert_le v (B ∩ E)
    omega
  · intro v hv
    by_contra hvB
    have h2 := hins hvB
    rw [insert_inter_of_notMem (mem_compl.1 hv)] at h2
    omega

/-- **Observation 7.1 (ii) of arXiv:2609.36242**, first part: the bases of `U_{a,E} ⊕ U_{b,Q}` are
the sets `D ∪ Q`, where `D` is a subset of `E` with `a` elements. -/
theorem observation_7_1_ii_isBase (ha : a ≤ #E) {B : Finset α} :
    (sumMatroid a E).IsBase B ↔ ∃ D ∈ powersetCard a E, B = D ∪ Eᶜ := by
  constructor
  · intro hB
    obtain ⟨h1, h2⟩ := card_inter_of_isBase ha hB
    refine ⟨B ∩ E, mem_powersetCard.2 ⟨inter_subset_right, h1⟩, ?_⟩
    ext v
    have := @h2 v
    simp only [mem_union, mem_inter, mem_compl] at this ⊢
    tauto
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hDE, hDc⟩ := mem_powersetCard.1 hD
    have hinter : (D ∪ Eᶜ) ∩ E = D := by
      ext v
      have := @hDE v
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    have hind : (sumMatroid a E).Indep (D ∪ Eᶜ : Finset α) := by
      rw [sumMatroid_indep_iff, hinter, hDc]
    obtain ⟨C, hC, hsub⟩ := hind.exists_isBase_superset
    obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = C := ⟨C.toFinite.toFinset, by simp⟩
    have hsub' : D ∪ Eᶜ ⊆ b := coe_subset.1 hsub
    obtain ⟨h1, h2⟩ := card_inter_of_isBase ha hC
    have hDb : D = b ∩ E := eq_of_subset_of_card_le
      (subset_inter (subset_union_left.trans hsub') hDE) (by omega)
    have hb : b = D ∪ Eᶜ := by
      refine (subset_antisymm hsub' fun v hv => ?_).symm
      by_cases hvE : v ∈ E
      · rw [hDb]; exact mem_union_left _ (mem_inter.2 ⟨hv, hvE⟩)
      · exact mem_union_right _ (mem_compl.2 hvE)
    rwa [← hb]

/-- **Observation 7.1 (ii) of arXiv:2609.36242**, second part. Let `B` be a basis of
`U_{a,E} ⊕ U_{b,Q}` and `I ⊆ B`. The set `V ∖ Span_M(B ∖ I)` is `I`, if `I` is disjoint from `E`,
and `(E ∖ (B ∖ I)) ∪ (I ∖ E)` otherwise. -/
theorem observation_7_1_ii_outside (ha : a ≤ #E) {B I : Finset α}
    (hB : (sumMatroid a E).IsBase B) (hI : I ⊆ B) :
    outside (sumMatroid a E) (B \ I) = if Disjoint I E then I else E \ (B \ I) ∪ I \ E := by
  obtain ⟨h1, h2⟩ := card_inter_of_isBase ha hB
  have hind : (sumMatroid a E).Indep (B \ I : Finset α) :=
    hB.indep.subset (coe_subset.2 sdiff_subset)
  have hmem (v : α) : v ∈ outside (sumMatroid a E) (B \ I) ↔
      v ∉ B \ I ∧ (v ∈ E → ¬ Disjoint I E) := by
    rw [mem_outside, hind.notMem_closure_iff (by rw [sumMatroid_ground]; exact Set.mem_univ v),
      ← coe_insert, sumMatroid_indep_iff, mem_coe, and_comm]
    refine and_congr_right fun hv => ?_
    have h3 : #((B \ I) ∩ E) + #(I ∩ E) = a := by
      rw [← h1, ← card_union_of_disjoint]
      · congr 1
        ext v
        have := @hI v
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      · exact disjoint_of_subset_left inter_subset_left
          (disjoint_of_subset_right inter_subset_left sdiff_disjoint)
    by_cases hvE : v ∈ E
    · rw [insert_inter_of_mem hvE,
        card_insert_of_notMem fun h => hv (mem_inter.1 h).1, disjoint_iff_inter_eq_empty,
        ← card_eq_zero]
      simp only [hvE, forall_const]
      omega
    · rw [insert_inter_of_notMem hvE]
      simp only [hvE, IsEmpty.forall_iff, iff_true]
      omega
  ext v
  rw [hmem]
  have h3 := @h2 v
  have h4 := @hI v
  rw [mem_compl] at h3
  split_ifs with h
  · have h5 : v ∈ I → v ∉ E := fun hv => disjoint_left.1 h hv
    simp only [h, not_true_eq_false, mem_sdiff]
    tauto
  · simp only [h, not_false_eq_true, mem_sdiff, mem_union]
    tauto

/-- The link of `Q` in the complex `X_d(E, Q)` is the skeleton `K_d(E)`. -/
theorem link_skeletonJoin :
    link (skeletonJoin d E) Eᶜ = skeleton d E := by
  ext S
  have h1 : Disjoint S Eᶜ ↔ S ⊆ E := ⟨fun h v hv => by simpa using disjoint_left.1 h hv,
    fun h => disjoint_left.2 fun v hv => by simpa using h hv⟩
  rw [mem_link, h1]
  refine and_congr_right fun hS => ?_
  change #((S ∪ Eᶜ) ∩ E) ≤ d ↔ _
  rw [union_inter_distrib_right, inter_eq_left.2 hS, inter_comm, inter_compl, union_empty]

/-- **Observation 7.1 (iii) of arXiv:2609.36242.** Let `E` have `d + a` elements with `a ≥ 1`, let
`B` be a basis of `U_{a,E} ⊕ U_{b,Q}`, and let `I` be a subset of `B` with `b` elements. The
link-Leray dimension of `V ∖ Span_M(B ∖ I)` is `d`, if `I = Q`, and `-1` otherwise. -/
theorem observation_7_1_iii [Nontrivial R] (ha : 1 ≤ a) (hE : #E = d + a) {B I : Finset α}
    (hB : (sumMatroid a E).IsBase B) (hI : I ⊆ B) (hIc : #I = #Eᶜ) :
    linkLerayDim R (skeletonJoin d E) (outside (sumMatroid a E) (B \ I)) =
      if I = Eᶜ then (d : ℤ) else -1 := by
  rw [observation_7_1_ii_outside (by omega) hB hI]
  split_ifs with h1 h2 h2
  · subst h2
    have hmem : Eᶜ ∈ skeletonJoin d E := by
      change #(Eᶜ ∩ E) ≤ d
      rw [inter_comm, inter_compl, card_empty]
      exact Nat.zero_le d
    rw [linkLerayDim_of_mem hmem, link_skeletonJoin,
      observation_7_1_i_skeleton (by omega), ENat.toNat_natCast]
  · refine absurd (eq_of_subset_of_card_le (fun v hv => ?_) hIc.ge) h2
    exact mem_compl.2 (disjoint_left.1 h1 hv)
  · subst h2
    exact absurd disjoint_compl_left h1
  · refine linkLerayDim_of_notMem fun hmem => ?_
    have h3 : #((E \ (B \ I) ∪ I \ E) ∩ E) ≤ d := hmem
    have h4 : (E \ (B \ I) ∪ I \ E) ∩ E = E \ ((B \ I) ∩ E) := by
      ext v
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have h5 : (B \ I) ∩ E ⊂ B ∩ E := by
      refine ⟨inter_subset_inter_right sdiff_subset, fun hsub => h1
        (disjoint_left.2 fun v hv hvE => ?_)⟩
      exact (mem_sdiff.1 (mem_inter.1 (hsub (mem_inter.2 ⟨hI hv, hvE⟩))).1).2 hv
    have h6 := card_lt_card h5
    rw [h4, card_sdiff_of_subset inter_subset_right] at h3
    rw [(card_inter_of_isBase (by omega) hB).1] at h6
    omega

/-- The complex `X_d(E, Q)` and the matroid `U_{a,E} ⊕ U_{b,Q}` satisfy the Kim–Lew condition for
`k = a + 1` and all `m`. -/
theorem kimLewCondition_skeletonJoin (m : ℕ) :
    KimLewCondition (skeletonJoin d E) (sumMatroid a E) d m (a + 1) := by
  intro A B hA hB hAB hr
  refine or_iff_not_imp_left.2 fun hAX => ?_
  have hAE : A ⊆ E := by
    have h1 : d + 1 ≤ #(A ∩ E) := Nat.succ_le_of_lt (not_le.1 hAX)
    exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega))
  obtain ⟨v, hvB, hvE⟩ : ∃ v ∈ B, v ∉ E := by
    by_contra! hBE
    have h1 : (sumMatroid a E).eRk (A ∪ B : Finset α) ≤ a := by
      refine Matroid.eRk_le_iff.2 fun J hJ hJi => ?_
      obtain ⟨j, rfl⟩ : ∃ j : Finset α, (j : Set α) = J := ⟨J.toFinite.toFinset, by simp⟩
      have h2 := sumMatroid_indep_iff.1 hJi
      rw [inter_eq_left.2 ((coe_subset.1 hJ).trans (union_subset hAE hBE))] at h2
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast h2
    have h2 := hr.trans h1
    have : a + 1 ≤ a := by exact_mod_cast h2
    omega
  refine ⟨v, hvB, fun σ hσ => ?_⟩
  change #(insert v σ ∩ E) ≤ d
  rw [insert_inter_of_notMem hvE]
  have h1 := card_lt_card hσ
  have h2 : #(σ ∩ E) ≤ #σ := card_le_card inter_subset_left
  omega

end DimensionalHelly
