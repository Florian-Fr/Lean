module

public import SqueezedShellings.BallOrder

/-!
# The restriction faces of the facets of a relative squeezed ball

Definitions 4.11 and 4.12, Propositions 4.13 and 4.14 and Lemmas B.1–B.4 of arXiv:2607.20717.

* `SqueezedShellings.mIndex I a`: the number `m` of Definition 4.11.
* `SqueezedShellings.XB`, `SqueezedShellings.GB`: the sets `X_B(F)` and `G_B(F, x)`.
* `SqueezedShellings.lemma_B_1`, `SqueezedShellings.lemma_B_2`, `SqueezedShellings.lemma_B_3`,
  `SqueezedShellings.lemma_B_4`: the lemmas of Appendix B.
* `SqueezedShellings.proposition_4_13`: for `x ∈ X_B(F)`, the set `G_B(F, x)` is an earlier facet of
  `B` that contains `F ∖ {x}`.
* `SqueezedShellings.proposition_4_14`: the set `X_B(F)` is not contained in an earlier facet.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t n s j : ℕ}

/-! ### The definitions -/

/-- The number `m = min {i : (a_1, …, a_{2i}) ∪ (a_{2i+1} + 1, …, a_{2t} + 1) ∈ B(I)}` of
Definition 4.11. The tuple of this set is `TopComb.Squeezed.raiseFrom i a`. -/
noncomputable def mIndex (I : Finset (Fin t → ℕ)) (a : Fin t → ℕ) : ℕ :=
  sInf {i | raiseFrom i a ∈ ideal I}

/-- **Definition 4.11. The set `X_B(F)`.** It depends only on `I`. In the first case,
`F ∈ B(I) ∖ B(I - 1)` and `min F = 1`, it is `φ_2⁻¹(X_{B'}(F'))`, and the empty set for `t = 1`.
Otherwise it is `{a_{2i} : 1 ≤ i < m} ∪ {a_{2i-1} : m < i ≤ t}`; here `i = p + 1`. -/
noncomputable def XB : ∀ t : ℕ, Finset (Fin t → ℕ) → (Fin t → ℕ) → Finset ℕ
  | 0, _, _ => ∅
  | t + 1, I, a =>
    if a ∉ ideal (sub I) ∧ a 0 = 1 then (XB t (next 1 I) (shiftTail a)).image (· + 2)
    else ((univ.filter fun p : Fin (t + 1) => (p : ℕ) + 1 < mIndex I a).image fun p => a p + 1) ∪
      (univ.filter fun p : Fin (t + 1) => mIndex I a < (p : ℕ) + 1).image a

/-- **Definition 4.12. The set `G_B(F, x)`**, for `x ∈ X_B(F)`. In the first case of Definition 4.11
it is `{1, 2} ∪ φ_2⁻¹(G_{B'}(F', x'))`. Otherwise it is `L(F, x)` if `x = a_{2i}` with
`1 ≤ i < m`, and `R(F, x)` if `x = a_{2i-1}` with `m < i ≤ t`. -/
noncomputable def GB : ∀ t : ℕ, Finset (Fin t → ℕ) → (Fin t → ℕ) → ℕ → Finset ℕ
  | 0, _, _, _ => ∅
  | t + 1, I, a, x =>
    open Classical in
    if a ∉ ideal (sub I) ∧ a 0 = 1 then
      {1, 2} ∪ (GB t (next 1 I) (shiftTail a) (x - 2)).image (· + 2)
    else if ∃ p : Fin (t + 1), (p : ℕ) + 1 < mIndex I a ∧ x = a p + 1 then setL (facet a) x
    else setR (facet a) x

/-! ### The number `m` -/

section Index

variable {I J : Finset (Fin t → ℕ)} {a b : Fin t → ℕ}

theorem mIndex_le_iff (ha : a ∈ ideal I) {i : ℕ} : mIndex I a ≤ i ↔ raiseFrom i a ∈ ideal I := by
  have hI := isInitialSet_ideal I
  refine ⟨fun h => hI.mem_raiseFrom_mono (hI.isAdmissible a ha) h ?_, fun h => Nat.sInf_le h⟩
  exact Nat.sInf_mem (s := {i | raiseFrom i a ∈ ideal I})
    ⟨t, by rw [Set.mem_ofPred_eq, raiseFrom_of_le le_rfl]; exact ha⟩

theorem mIndex_le (ha : a ∈ ideal I) : mIndex I a ≤ t :=
  (mIndex_le_iff ha).2 (by rwa [raiseFrom_of_le le_rfl])

/-- The number `m` is zero if and only if `F ∈ B(I - 1)`. -/
theorem mIndex_eq_zero_iff (ha : a ∈ ideal I) : mIndex I a = 0 ↔ a ∈ ideal (sub I) := by
  rw [← Nat.le_zero, mIndex_le_iff ha, ideal_sub,
    (isInitialSet_ideal I).mem_lowered_iff ((isInitialSet_ideal I).isAdmissible a ha)]

end Index

theorem XB_case_one {I : Finset (Fin (t + 1) → ℕ)} {a : Fin (t + 1) → ℕ}
    (h : a ∉ ideal (sub I) ∧ a 0 = 1) :
    XB (t + 1) I a = (XB t (next 1 I) (shiftTail a)).image (· + 2) := ite_eq_left h

/-- The set `X_B(F)` is the set `TopComb.Squeezed.ballFace` for the initial set. -/
theorem XB_eq {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} (ha : a ∈ ideal I) :
    XB t I a = ballFace t (ideal I) a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [XB, ballFace, ideal_sub, ← ideal_next]
    split_ifs with h
    · have h1 := shiftTail_mem_slice ha
      rw [h.2] at h1
      rw [ih (by rw [ideal_next]; exact h1)]
    · ext v
      rw [mem_upperFace, mem_union, mem_image, mem_image]
      refine or_congr (exists_congr fun p => ?_) (exists_congr fun p => ?_)
      · rw [mem_filter, ← not_le, mIndex_le_iff ha]
        simp
      · rw [mem_filter, Nat.lt_succ_iff, mIndex_le_iff ha]
        simp

/-! ### The lemmas of Appendix B -/

section Appendix

variable {I J : Finset (Fin (s + j) → ℕ)} {a b : Fin (s + j) → ℕ} {p : Fin (s + j)}

/-- **Lemma B.1.** Let `F` be a facet of `B(I)`. For `0 ≤ j < m`, the set `F_{[2j+1, 2t]}` is a
facet of `B(I(F_{[1, 2j]}), a_{2j} + 1) ∖ B(I(F_{[1, 2j]}) - 1, a_{2j} + 1)`, and for `j = m` it
is a facet of `B(I(F_{[1, 2j]}) - 1, a_{2j} + 1)`. Here `t = s + j`. -/
theorem lemma_B_1 (ha : a ∈ ideal I) :
    (j < mIndex I a → tailFrom j a ∈ idealFrom (restrict s (pre j a) I) (lastVtx j a + 1) \
      idealFrom (sub (restrict s (pre j a) I)) (lastVtx j a + 1)) ∧
    (j = mIndex I a →
      tailFrom j a ∈ idealFrom (sub (restrict s (pre j a) I)) (lastVtx j a + 1)) := by
  have hadm := (isInitialSet_ideal I).isAdmissible a ha
  rw [mem_sdiff, mem_idealFrom_restrict_iff hadm fun _ _ => rfl,
    mem_idealFrom_sub_restrict_iff hadm fun _ _ => rfl, ← mIndex_le_iff ha]
  exact ⟨fun h => ⟨ha, not_le.2 h⟩, fun h => h.ge⟩

theorem ne_two_mul_add_one (ha : a ∈ ideal I) (hcase : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a))
    (hp : (p : ℕ) + 1 < mIndex I a) : a p ≠ 2 * p + 1 := by
  have hadm := (isInitialSet_ideal I).isAdmissible a ha
  refine fun h => hcase ⟨fun h1 => ?_, mem_facet.2 ⟨⟨0, by omega⟩, .inl ?_⟩⟩
  · rw [(mIndex_eq_zero_iff ha).2 h1] at hp
    omega
  · exact (hadm.eq_of_le (p := ⟨0, by omega⟩) (Fin.le_def.2 (Nat.zero_le _)) h).symm

/-- The set `G_B(F, x)` in the case 2a of Definition 4.12. -/
theorem GB_case_2a {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} {p : Fin t}
    (hcase : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a)) (hp : (p : ℕ) + 1 < mIndex I a) :
    GB t I a (a p + 1) = setL (facet a) (a p + 1) := by
  cases t with
  | zero => exact p.elim0
  | succ t =>
    have hc : ¬ (a ∉ ideal (sub I) ∧ a 0 = 1) := fun h =>
      hcase ⟨h.1, mem_facet.2 ⟨0, .inl h.2.symm⟩⟩
    rw [GB, ite_eq_right hc, ite_eq_left ⟨p, hp, rfl⟩]

/-- The set `G_B(F, x)` in the case 2b of Definition 4.12. -/
theorem GB_case_2b {I : Finset (Fin t → ℕ)} {a : Fin t → ℕ} {p : Fin t} (ha : a ∈ ideal I)
    (hcase : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a)) (hp : mIndex I a < (p : ℕ) + 1) :
    GB t I a (a p) = setR (facet a) (a p) := by
  have hs := ((isInitialSet_ideal I).isAdmissible a ha).isSpaced
  cases t with
  | zero => exact p.elim0
  | succ t =>
    have hc : ¬ (a ∉ ideal (sub I) ∧ a 0 = 1) := fun h =>
      hcase ⟨h.1, mem_facet.2 ⟨0, .inl h.2.symm⟩⟩
    rw [GB, ite_eq_right hc, ite_eq_right ?_]
    rintro ⟨q, hq, h⟩
    rcases lt_or_ge q p with h1 | h1
    · exact (hs q p h1).ne h.symm
    · have := hs.add_le h1
      omega

/-- **Lemma B.2.** Let `F` be a facet of `B(I)` and let `G = G_B(F, x)` be defined according to the
case 2a of Definition 4.12, that is, `x = a_{2i}` with `1 ≤ i < m`. If
`G_{[1, 2j]} = F_{[1, 2j]}`, that is, for `0 ≤ j ≤ r`, the set `G_{[2j+1, 2t]}` is a facet of
`B(I(F_{[1, 2j]}), a_{2j} + 1) ∖ B(I(F_{[1, 2j]}) - 1, a_{2j} + 1)`. Here `t = s + j`. -/
theorem lemma_B_2 (ha : a ∈ ideal I) (hcase : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a))
    (hp : (p : ℕ) + 1 < mIndex I a) (hb : IsSpaced b) (hG : facet b = GB (s + j) I a (a p + 1))
    (hj : ∀ q : Fin (s + j), (q : ℕ) < j → b q = a q) :
    tailFrom j b ∈ idealFrom (restrict s (pre j a) I) (lastVtx j a + 1) \
      idealFrom (sub (restrict s (pre j a) I)) (lastVtx j a + 1) := by
  have hI := isInitialSet_ideal I
  have hadm := hI.isAdmissible a ha
  rw [GB_case_2a hcase hp, setL_facet hadm] at hG
  obtain rfl := hb.eq_of_facet_subset (hadm.isSpaced.pushLeft hadm.one_le p) hG.subset
  have h1 := (hI.pushLeft_mem_iff ha p).2 (ne_two_mul_add_one ha hcase hp)
  have hadm' := hI.isAdmissible _ h1
  rw [mem_sdiff, mem_idealFrom_restrict_iff hadm' hj, mem_idealFrom_sub_restrict_iff hadm' hj]
  refine ⟨h1, fun h2 => ?_⟩
  have h3 : j ≤ p := by
    by_contra h3
    have h4 := hj p (not_le.1 h3)
    rw [pushLeft_self] at h4
    have := hadm.one_le p
    omega
  refine not_le.2 hp ((mIndex_le_iff ha).2 (hI.mem_of_le _ h2 _ (hadm.raiseFrom _) fun q => ?_))
  have h4 := le_pushLeft a p q
  rw [raiseFrom, raiseFrom]
  split_ifs with h5 h6 h6
  · exact (hj q h6).ge
  · exact h4
  · omega
  · exact (congrArg (· + 1) (pushLeft_of_lt a (Fin.lt_def.2 (by omega)))).ge

/-- **Lemma B.3.** Let `F` be a facet of `B(I) ∖ B(J)` and let `G = G_B(F, x)` be defined
according to the case 2b of Definition 4.12, that is, `x = a_{2i-1}` with `m < i ≤ t`. If `G_{[1,
2j]} = F_{[1, 2j]}`, that is, for `0 ≤ j ≤ r`, the set `G_{[2j+1, 2t]}` is a facet of `B(I(F_{[1,
2j]}), a_{2j} + 1) ∖ B(J(F_{[1, 2j]}), a_{2j} + 1)`. If moreover `j < m`, it is a facet of
`B(I(F_{[1, 2j]}), a_{2j} + 1) ∖ B(I(F_{[1, 2j]}) - 1, a_{2j} + 1)`. Here `t = s + j`. -/
theorem lemma_B_3 (ha : a ∈ ideal I \ ideal J) (hcase : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a))
    (hp : mIndex I a < (p : ℕ) + 1) (hb : IsSpaced b) (hG : facet b = GB (s + j) I a (a p))
    (hj : ∀ q : Fin (s + j), (q : ℕ) < j → b q = a q) :
    tailFrom j b ∈ idealFrom (restrict s (pre j a) I) (lastVtx j a + 1) \
        idealFrom (restrict s (pre j a) J) (lastVtx j a + 1) ∧
      (j < mIndex I a → tailFrom j b ∈ idealFrom (restrict s (pre j a) I) (lastVtx j a + 1) \
        idealFrom (sub (restrict s (pre j a) I)) (lastVtx j a + 1)) := by
  obtain ⟨ha, haJ⟩ := mem_sdiff.1 ha
  have hI := isInitialSet_ideal I
  have hadm := hI.isAdmissible a ha
  rw [GB_case_2b ha hcase hp, setR_facet hadm.isSpaced] at hG
  obtain rfl := hb.eq_of_facet_subset (hadm.isSpaced.pushRight p) hG.subset
  have hadm' := hadm.pushRight p
  have h1 : pushRight a p ∈ ideal I := by
    refine hI.mem_of_le _ ((mIndex_le_iff ha).1 (Nat.lt_succ_iff.1 hp)) _ hadm' fun q => ?_
    rw [raiseFrom]
    split_ifs with h
    · exact (pushRight_of_lt a (Fin.lt_def.2 h)).le
    · exact pushRight_le a p q
  rw [mem_sdiff, mem_sdiff, mem_idealFrom_restrict_iff hadm' hj,
    mem_idealFrom_restrict_iff hadm' hj, mem_idealFrom_sub_restrict_iff hadm' hj]
  refine ⟨⟨h1, fun h => haJ ((isInitialSet_ideal J).mem_of_le _ h a hadm (le_pushRight a p))⟩,
    fun h2 => ⟨h1, fun h3 => not_le.2 h2 ((mIndex_le_iff ha).2
      (hI.mem_of_le _ h3 _ (hadm.raiseFrom _) fun q => ?_))⟩⟩
  have h4 : a q ≤ pushRight a p q := le_pushRight a p q
  rw [raiseFrom, raiseFrom]
  split_ifs
  · exact h4
  · exact Nat.succ_le_succ h4

end Appendix

/-- **Lemma B.4.** Let `F` be a facet of `B(I) ∖ B(I - 1)` with `min F > 1` and let `G` be a facet
of `B(I)` that contains `X_B(F)`. If `min G < min F`, then `G ∈ B(I - 1)`. -/
theorem lemma_B_4 {I : Finset (Fin (t + 1) → ℕ)} {a b : Fin (t + 1) → ℕ}
    (ha : a ∈ ideal I \ ideal (sub I)) (h1 : 1 < a 0) (hb : b ∈ ideal I)
    (hX : XB (t + 1) I a ⊆ facet b) (h0 : b 0 < a 0) : b ∈ ideal (sub I) := by
  obtain ⟨ha, haL⟩ := mem_sdiff.1 ha
  rw [XB_eq ha, ballFace_succ_of_not fun h => h1.ne' h.2] at hX
  rw [ideal_sub] at haL ⊢
  exact mem_lowered_of_upperFace_subset (isInitialSet_ideal I) ha haL
    ((isInitialSet_ideal I).isAdmissible b hb) hX h0

/-! ### The two conditions for a restriction face -/

variable {tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop}

private theorem exists_facet_eq_GB {I J : Finset (Fin t → ℕ)} (hJI : Prec J I)
    (h : IsCompatible t tot (ideal I)) {a : Fin t → ℕ} (ha : a ∈ ideal I \ ideal J) {x : ℕ}
    (hx : x ∈ XB t I a) :
    ∃ b ∈ ideal I \ ideal J, facet b = GB t I a x ∧ (facet a).erase x ⊆ facet b ∧
      ballLT t tot I b a := by
  induction t generalizing tot x with
  | zero => exact absurd hx (notMem_empty x)
  | succ t ih =>
    obtain ⟨ha, haJ⟩ := mem_sdiff.1 ha
    have hI := isInitialSet_ideal I
    have hs : ∀ c ∈ ideal I, IsSpaced c := fun c hc => (hI.isAdmissible c hc).isSpaced
    have hadm := hI.isAdmissible a ha
    by_cases hcase : a ∉ ideal (sub I) ∧ a 0 = 1
    · obtain ⟨haL, ha0⟩ := hcase
      rw [XB_case_one ⟨haL, ha0⟩] at hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have h1 := shiftTail_mem_next (mem_sdiff.2 ⟨ha, haL⟩)
      rw [ha0] at h1
      obtain ⟨c, hc, h2, h3, h4⟩ := ih (tot := fun l => tot (1 :: l)) (prec_next 1 I)
        (by rw [ideal_next]; exact h.2 1) h1 hy
      obtain ⟨hc, hcL⟩ := mem_sdiff.1 hc
      rw [ideal_next, mem_slice_iff hs] at hc
      have hcL : consShift 1 c ∉ ideal (sub I) := fun h => hcL (by
        rwa [ideal_next, mem_slice_iff fun a ha =>
          ((isInitialSet_ideal _).isAdmissible a ha).isSpaced])
      refine ⟨consShift 1 c, mem_sdiff.2 ⟨hc, fun h => hcL (hJI h)⟩, ?_, ?_, ?_⟩
      · rw [GB, ite_eq_left ⟨haL, ha0⟩, facet_consShift, h2, Nat.add_sub_cancel]
      · have h5 := facet_consShift (a 0) (shiftTail a)
        rw [consShift_shiftTail hadm.isSpaced, ha0] at h5
        rw [h5, facet_consShift]
        intro v hv
        obtain ⟨hv1, hv⟩ := mem_erase.1 hv
        rcases mem_union.1 hv with hv | hv
        · exact mem_union_left _ hv
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
          exact mem_union_right _ (mem_image_of_mem _ (h3 (mem_erase.2
            ⟨fun e => hv1 (e ▸ rfl), hw⟩)))
      · refine .inr (.inr (.inr ⟨hcL, haL, ha0.symm, ?_⟩))
        rw [shiftTail_consShift, ha0]
        exact h4
    · have hcase' : ¬ (a ∉ ideal (sub I) ∧ 1 ∈ facet a) := fun ⟨h1, h2⟩ => hcase ⟨h1, by
        obtain ⟨i, hi⟩ := mem_facet.1 h2
        have h3 := hadm.isSpaced.add_le (Fin.zero_le i)
        have h4 := hadm.one_le 0
        have h5 := hadm.one_le i
        omega⟩
      rw [XB, ite_eq_right hcase, mem_union, mem_image, mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp := (mem_filter.1 hp).2
        have h1 : raiseFrom (p + 1) a ∉ ideal I := fun h => not_le.2 hp ((mIndex_le_iff ha).2 h)
        have h2 : a p ≠ 2 * p + 1 := ne_two_mul_add_one (s := t + 1) (j := 0) ha hcase' hp
        obtain ⟨h3, h4⟩ := pushLeft_ballLT (tot := tot) hI ha h1 h2
        refine ⟨pushLeft a p, mem_sdiff.2 ⟨(hI.pushLeft_mem_iff ha p).2 h2, fun h =>
          h3 (hJI.subset_lowered h)⟩, ?_, erase_subset_facet_pushLeft hadm.isSpaced hadm.one_le p,
            ballLT_iff.2 h4⟩
        rw [GB_case_2a hcase' hp, setL_facet hadm]
      · have hp := (mem_filter.1 hp).2
        obtain ⟨h3, h4⟩ := pushRight_ballLT hI h ha ((mIndex_le_iff ha).1 (Nat.lt_succ_iff.1 hp))
        refine ⟨pushRight a p, mem_sdiff.2 ⟨h3, fun h => haJ ((isInitialSet_ideal J).mem_of_le _ h a
          hadm (le_pushRight a p))⟩, ?_, erase_subset_facet_pushRight hadm.isSpaced p,
            ballLT_iff.2 h4⟩
        rw [GB_case_2b ha hcase' hp, setR_facet hadm.isSpaced]

section Conditions

variable {I J : Finset (Fin t → ℕ)} {a b : Fin t → ℕ}

/-- **Proposition 4.13.** Let `F` be a facet of `B = B(I) ∖ B(J)` and `x ∈ X_B(F)`. Then
`G = G_B(F, x)` is a facet of `B`, `F ∖ {x} ⊆ G`, and `G <_B F`. -/
theorem proposition_4_13 (hI : I ⊆ family n t) (hJI : Prec J I)
    (h : IsTotalOrderFamily n t tot) (ha : a ∈ ideal I \ ideal J) {x : ℕ} (hx : x ∈ XB t I a) :
    ∃ b ∈ ideal I \ ideal J, facet b = GB t I a x ∧ (facet a).erase x ⊆ facet b ∧
      ballLT t tot I b a :=
  exists_facet_eq_GB hJI (isCompatible_of_isTotalOrderFamily h (isInitialSet_ideal I)
    (ideal_subset_family hI)) ha hx

/-- **Proposition 4.14.** Let `F` be a facet of `B = B(I) ∖ B(J)`. Then `X_B(F)` is not contained in
any facet `G` of `B` with `G <_B F`. -/
theorem proposition_4_14 (hI : I ⊆ family n t) (h : IsTotalOrderFamily n t tot)
    (ha : a ∈ ideal I \ ideal J) (hb : b ∈ ideal I \ ideal J) (hlt : ballLT t tot I b a) :
    ¬ XB t I a ⊆ facet b := by
  rw [XB_eq (mem_sdiff.1 ha).1]
  exact not_ballFace_subset_of_ballLT (isInitialSet_ideal I)
    (isCompatible_of_isTotalOrderFamily h (isInitialSet_ideal I) (ideal_subset_family hI))
    (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1 (ballLT_iff.1 hlt)

/-- The set `X_B(F)` is a subset of `F`. -/
theorem XB_subset_facet (ha : a ∈ ideal I) : XB t I a ⊆ facet a :=
  XB_eq ha ▸ ballFace_subset_facet (isInitialSet_ideal I) ha

end Conditions

end SqueezedShellings
