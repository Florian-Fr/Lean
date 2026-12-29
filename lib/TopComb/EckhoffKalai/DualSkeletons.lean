module

public import TopComb.EckhoffKalai.ComplementaryCascades
public import TopComb.FaceNumbers.MSequences
public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.ExtremalFamilies
public import TopComb.Leray.VertexSequence
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# The large faces of Leray complexes

Let `S` be a complex on `n` vertices that is `d`-Leray over a field and is not the full simplex. The
faces of its Alexander dual with at most `n - d - 1` elements form a Cohen–Macaulay complex
(`TopComb.EckhoffKalai.isCohenMacaulay_dualSkeleton`); they correspond to the sets with more than
`d` elements that are not faces of `S`. So its h-vector is an M-sequence, and the complementary
numbers describe the faces of `S` with more than `d` elements.

* `TopComb.EckhoffKalai.exists_sequence_of_isLeray`: there are numbers `b s` with
  `b (s + 1) + ∂_d (b (s + 1)) ≤ b s` such that `S` has `∑ s, C(s, r) b s` faces with `d + 1 + r`
  elements.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part I: Necessity
  of Eckhoff's conditions*, Israel J. Math. 48 (1984), 175–195.
* J. A. Eagon, V. Reiner, *Resolutions of Stanley–Reisner rings and Alexander duality*, J. Pure
  Appl. Algebra 130 (1998), 265–275.
-/

@[expose] public section

open Finset TopComb.SetChain TopComb.Leray TopComb.AlgebraicShifting TopComb.SimplicialPolytopes
open TopComb.GTheorem TopComb.FaceNumbers PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb.EckhoffKalai

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- The vanishing of the homology in one degree depends only on the faces with two numbers of
vertices. -/
theorem acyc_iff_of_faces_eq {R : Type*} [CommRing R] {S T : Set (Finset ι)} {j : ℕ}
    (h : ∀ s : Finset ι, #s ≤ j + 1 → (s ∈ S ↔ s ∈ T)) : Acyc R S j ↔ Acyc R T j := by
  have h1 : ∀ n ≤ j + 1, faces S n = faces T n := fun n hn => by
    ext s
    exact and_congr_left fun hs => h s (hs.le.trans hn)
  simp only [Acyc, supp, h1 j (by omega), h1 (j + 1) le_rfl]

/-- The complex of the nonempty sets with at most `e` elements whose complement is not a face of
`S`. -/
def dualSkeleton (S : Set (Finset ι)) (hS : IsLowerSet S) (e : ℕ) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ sᶜ ∉ S ∧ #s ≤ e}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2.1 (hS (compl_subset_compl.2 hts) h), (card_le_card hts).trans hs.2.2⟩⟩

variable {S : Set (Finset ι)} {hS : IsLowerSet S} {e d : ℕ}

theorem mem_dualSkeleton {s : Finset ι} :
    s ∈ dualSkeleton S hS e ↔ s.Nonempty ∧ sᶜ ∉ S ∧ #s ≤ e := Iff.rfl

theorem mem_augFaces_dualSkeleton (huniv : univ ∉ S) {s : Finset ι} :
    s ∈ augFaces (dualSkeleton S hS e) ↔ sᶜ ∉ S ∧ #s ≤ e := by
  rw [mem_augFaces, mem_dualSkeleton]
  constructor
  · rintro (rfl | h)
    · exact ⟨by rwa [compl_empty], by simp⟩
    · exact h.2
  · intro h
    exact s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩

/-- **The links in the dual.** If `S` is `d`-Leray over `k`, then the homology of the link of `σ` in
the dual skeleton vanishes in low degrees. -/
theorem acyc_link_dualSkeleton {k : Type*} [Field k] (huniv : univ ∉ S) (h : IsLeray k d S)
    (he : e + d + 1 = Fintype.card ι) {σ : Finset ι} (hσ : σ ∈ augFaces (dualSkeleton S hS e))
    {j : ℕ} (hj : j + #σ < e) : Acyc k (augFaces (link (dualSkeleton S hS e) σ)) j := by
  have h1 : ∀ s : Finset ι, #s ≤ j + 1 → (s ∈ augFaces (link (dualSkeleton S hS e) σ) ↔
      s ∈ dualOn σᶜ (induced S σᶜ)) := fun s hs => by
    rw [mem_augFaces_link hσ, mem_augFaces_dualSkeleton huniv, mem_dualOn, mem_induced,
      subset_compl_iff_disjoint_right, compl_union]
    refine and_congr_right fun hd => ?_
    rw [card_union_of_disjoint hd, and_iff_left (by omega), and_iff_left sdiff_subset,
      sdiff_eq_inter_compl, inter_comm]
  rw [acyc_iff_of_faces_eq h1]
  have h2 : #σᶜ = Fintype.card ι - #σ := card_compl σ
  have h3 := card_le_univ σ
  have h4 : j + (#σᶜ - j - 1) + 1 = #σᶜ := by omega
  have h5 : ∀ s ∈ induced S σᶜ, s ⊆ σᶜ := fun s hs => hs.2
  exact (acyc_dualOn_iff k h5 h4).2 (h.acyc σᶜ (by omega))

/-- Every face of the dual skeleton is contained in a face with `e` elements. -/
theorem exists_mem_dualSkeleton_card_eq {k : Type*} [Field k] (huniv : univ ∉ S)
    (h : IsLeray k d S) (he : e + d + 1 = Fintype.card ι) {σ : Finset ι}
    (hσ : σ ∈ augFaces (dualSkeleton S hS e)) :
    ∃ τ ∈ augFaces (dualSkeleton S hS e), σ ⊆ τ ∧ #τ = e := by
  have hσe := ((mem_augFaces_dualSkeleton huniv).1 hσ).2
  induction hm : e - #σ generalizing σ with
  | zero => exact ⟨σ, hσ, Subset.refl σ, by omega⟩
  | succ m ih =>
    have h1 := acyc_link_dualSkeleton (j := 0) huniv h he hσ (by omega)
    obtain ⟨v, hv⟩ : ∃ v, {v} ∈ augFaces (link (dualSkeleton S hS e) σ) := by
      by_contra! hno
      have hempty : faces (augFaces (link (dualSkeleton S hS e) σ)) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => by
          obtain ⟨v, rfl⟩ := card_eq_one.1 hs.2
          exact hno v hs.1
      obtain ⟨y, hy, hyz⟩ := h1 (Finsupp.single ∅ 1)
        (Finsupp.single_mem_supported _ _ ⟨empty_mem_augFaces, card_empty⟩) (by
          rw [bd_single, bdFace, sum_empty, smul_zero])
      rw [supp, zero_add, hempty, Finsupp.supported_empty, Submodule.mem_bot] at hy
      rw [hy, map_zero] at hyz
      exact one_ne_zero (Finsupp.single_eq_zero.1 hyz.symm)
    obtain ⟨hd, hv⟩ := (mem_augFaces_link hσ).1 hv
    have hc : #({v} ∪ σ) = #σ + 1 := by rw [card_union_of_disjoint hd, card_singleton, add_comm]
    obtain ⟨τ, hτ, h2, h3⟩ := ih hv (by omega) (by omega)
    exact ⟨τ, hτ, subset_union_right.trans h2, h3⟩

/-- **The dual skeleton of a Leray complex is Cohen–Macaulay.** Let `S` be a `d`-Leray complex over
`k` on `e + d + 1` vertices that is not the full simplex. The sets with at most `e` elements whose
complement is not a face of `S` form a Cohen–Macaulay complex over `k`. -/
theorem isCohenMacaulay_dualSkeleton {k : Type*} [Field k] (huniv : univ ∉ S) (h : IsLeray k d S)
    (he : e + d + 1 = Fintype.card ι) : IsCohenMacaulay k (dualSkeleton S hS e) := by
  intro σ hσ τ hτ
  rw [isAcyclicBelow_iff]
  intro j hj
  have h1 := (mem_augFaces_link hσ).1 (.inr hτ)
  have h2 := ((mem_augFaces_dualSkeleton huniv).1 h1.2).2
  rw [card_union_of_disjoint h1.1] at h2
  exact acyc_link_dualSkeleton huniv h he hσ (by omega)

/-- The faces of the dual skeleton and the faces of `S`. -/
theorem augFaceCount_dualSkeleton (huniv : univ ∉ S) {m : ℕ} (hm : m ≤ e)
    (hmn : m ≤ Fintype.card ι) :
    (dualSkeleton S hS e).augFaceCount m + (faces S (Fintype.card ι - m)).ncard =
      (Fintype.card ι).choose m := by
  classical
  have h1 : (dualSkeleton S hS e).augFaceCount m =
      {s : Finset ι | sᶜ ∉ S ∧ #s = m}.ncard := by
    rcases m with _ | m
    · rw [augFaceCount_zero, eq_comm, Set.ncard_eq_one]
      refine ⟨∅, Set.eq_singleton_iff_unique_mem.2 ⟨⟨by rwa [compl_empty], card_empty⟩,
        fun s hs => card_eq_zero.1 hs.2⟩⟩
    · rw [augFaceCount_succ, faceCount_def]
      congr 1
      ext s
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_dualSkeleton]
      refine ⟨fun hs => ⟨hs.1.2.1, hs.2⟩, fun hs => ⟨⟨card_pos.1 ?_, hs.1, ?_⟩, hs.2⟩⟩ <;>
        · have := hs.2
          omega
  have h2 : (faces S (Fintype.card ι - m)).ncard = {s : Finset ι | sᶜ ∈ S ∧ #s = m}.ncard := by
    rw [← Set.ncard_image_of_injective _ (compl_injective (α := Finset ι))]
    congr 1
    ext s
    constructor
    · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
      exact ⟨by rwa [compl_compl], by rw [card_compl, hc]; omega⟩
    · rintro ⟨hs, hc⟩
      exact ⟨sᶜ, ⟨hs, by rw [card_compl, hc]⟩, compl_compl s⟩
  have hdisj : Disjoint {s : Finset ι | sᶜ ∉ S ∧ #s = m} {s : Finset ι | sᶜ ∈ S ∧ #s = m} :=
    Set.disjoint_left.2 fun s (hs : _ ∧ _) (hs' : _ ∧ _) => hs.1 hs'.1
  rw [h1, h2, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ← card_univ (α := ι), ← card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [mem_coe, mem_powersetCard]
  constructor
  · rintro (hs | hs) <;> exact ⟨subset_univ s, hs.2⟩
  · intro hs
    by_cases h : sᶜ ∈ S
    · exact .inr ⟨h, hs.2⟩
    · exact .inl ⟨h, hs.2⟩

/-- **The large faces of a Leray complex.** Let `S` be a complex on finitely many vertices that is
`d`-Leray over a field and is not the full simplex. There are numbers `b s`, almost all zero, with
`b (s + 1) + ∂_d (b (s + 1)) ≤ b s` such that `S` has `∑ s, C(s, r) b s` faces with `d + 1 + r`
elements. -/
theorem exists_sequence_of_isLeray {k : Type*} [Field k] (hS : IsLowerSet S) (huniv : univ ∉ S)
    (h : IsLeray k d S) : ∃ (b : ℕ → ℕ) (M : ℕ), (∀ s, M ≤ s → b s = 0) ∧
      (∀ s, b (s + 1) + lowerShadowBound d (b (s + 1)) ≤ b s) ∧
        ∀ r, (faces S (d + 1 + r)).ncard = ∑ s ∈ range M, s.choose r * b s := by
  classical
  have hlarge : ∀ m, Fintype.card ι ≤ m → faces S m = ∅ := fun m hm =>
    Set.eq_empty_of_forall_notMem fun s hs => huniv <| by
      rw [← (card_eq_iff_eq_univ s).1 (le_antisymm (card_le_univ s) (hm.trans hs.2.ge))]
      exact hs.1
  rcases Nat.lt_or_ge (d + 1) (Fintype.card ι) with hn | hn
  swap
  · refine ⟨fun _ => 0, 0, fun _ _ => rfl, fun s => by simp, fun r => ?_⟩
    rw [hlarge _ (by omega), Set.ncard_empty, range_zero, sum_empty]
  obtain ⟨p, hp⟩ : ∃ p, p + 1 + d + 1 = Fintype.card ι := ⟨Fintype.card ι - d - 2, by omega⟩
  set Γ := dualSkeleton S hS (p + 1)
  have hCM : IsCohenMacaulay k Γ := isCohenMacaulay_dualSkeleton huniv h hp
  have hfacet : ∀ σ ∈ augFaces Γ, ∃ τ ∈ Γ, σ ⊆ τ ∧ #τ = p + 1 := fun σ hσ => by
    obtain ⟨τ, hτ, h1, h2⟩ := exists_mem_dualSkeleton_card_eq huniv h hp hσ
    exact ⟨τ, (mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 hτ, h1, h2⟩
  have hpure : Γ.IsPure p := isPure_iff.2 fun σ hσ => hfacet σ (.inr hσ)
  have hne : Γ ≠ ⊥ := by
    obtain ⟨τ, hτ, -⟩ := hfacet ∅ empty_mem_augFaces
    rintro h0
    rw [h0] at hτ
    exact notMem_bot hτ
  obtain ⟨g, hg, hgh⟩ :=
    exists_isMSequence_hNumber_of_isCohenMacaulay hCM (Set.toFinite _) hpure hne
  obtain ⟨hg0, hgs⟩ := isMSequence_iff.1 hg
  -- the bound for the numbers of the h-vector
  have hgle : ∀ i, g i ≤ (d + i).choose d := by
    intro i
    have h1 : g 1 ≤ d + 1 := by
      have h2 := hgh 1
      rw [hNumber_one (by omega)] at h2
      have h3 := augFaceCount_dualSkeleton (hS := hS) huniv (show 1 ≤ p + 1 by omega) (by omega)
      rw [augFaceCount_succ, Nat.choose_one_right] at h3
      change Γ.faceCount 0 + _ = _ at h3
      push_cast at h2
      omega
    refine (le_choose_of_le_pseudopower hg0 hgs i).trans ?_
    rw [Nat.choose_symm_add]
    exact Nat.choose_le_choose i (by omega)
  let b : ℕ → ℕ := fun s => if s < p + 2 then (d + (p + 1 - s)).choose d - g (p + 1 - s) else 0
  have hb : ∀ s, s < p + 2 → b s = (d + (p + 1 - s)).choose d - g (p + 1 - s) :=
    fun s hs => ite_eq_left hs
  have hb0 : ∀ s, p + 1 ≤ s → b s = 0 := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hb _ (by omega), Nat.sub_self, hg0, Nat.add_zero, Nat.choose_self]
    · exact ite_eq_right (by omega)
  refine ⟨b, p + 2, fun s hs => hb0 s (by omega), fun s => ?_, fun r => ?_⟩
  · -- the inequalities
    rcases Nat.lt_or_ge s p with hs | hs
    · obtain ⟨m, hm⟩ : ∃ m, p + 1 - (s + 1) = m + 1 := ⟨p - s - 1, by omega⟩
      rw [hb s (by omega), hb (s + 1) (by omega), show p + 1 - s = m + 1 + 1 by omega, hm]
      have h1 := pseudopower_choose_sub_add_le d (m + 1)
        (Nat.sub_le ((d + (m + 1)).choose d) (g (m + 1)))
      rw [Nat.sub_sub_self (hgle (m + 1))] at h1
      have h2 := hgs (m + 1) (by omega)
      rw [show d + (m + 1 + 1) = d + (m + 1) + 1 by omega]
      omega
    · rw [hb0 (s + 1) (by omega), lowerShadowBound_zero_right]
      exact Nat.zero_le _
  · -- the numbers of faces
    rcases Nat.lt_or_ge (p + 1) r with hr | hr
    · rw [hlarge _ (by omega), Set.ncard_empty, eq_comm]
      refine sum_eq_zero fun s hs => ?_
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hs; omega), zero_mul]
    have h1 := augFaceCount_dualSkeleton (hS := hS) huniv (show p + 1 - r ≤ p + 1 by omega)
      (by omega)
    rw [show Fintype.card ι - (p + 1 - r) = d + 1 + r by omega,
      ← Nat.choose_symm (show p + 1 - r ≤ Fintype.card ι by omega),
      show Fintype.card ι - (p + 1 - r) = d + 1 + r by omega] at h1
    -- all sets with `d + 1 + r` elements
    have h2 : (Fintype.card ι).choose (d + 1 + r) =
        ∑ s ∈ range (p + 2), s.choose r * (d + (p + 1 - s)).choose d := by
      have h3 := sum_choose_mul_choose_eq d r (Fintype.card ι) 0
      rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos d)) fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), mul_zero], Nat.choose_zero_right,
        mul_one, Nat.sub_zero, ← sum_subset (range_mono (show p + 2 ≤ Fintype.card ι by omega))
          fun j hj hj' => ?_] at h3
      · rw [← h3]
        refine sum_congr rfl fun s hs => ?_
        have := mem_range.1 hs
        rw [show Fintype.card ι + 0 - 1 - s = d + (p + 1 - s) by omega]
      · rw [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (show Fintype.card ι + 0 - 1 - j < d by omega), mul_zero]
    -- the sets that are not faces
    have h4 : Γ.augFaceCount (p + 1 - r) = ∑ s ∈ range (p + 2), s.choose r * g (p + 1 - s) := by
      have h5 := augFaceCount_eq_sum_hNumber (K := Γ) (show p + 1 - r ≤ p + 1 by omega)
      simp only [hgh] at h5
      rw [← sum_range_reflect, ← sum_subset (range_mono (show p + 1 - r + 1 ≤ p + 2 by omega))
        fun j hj hj' => ?_]
      · have h6 : Γ.augFaceCount (p + 1 - r) =
            ∑ j ∈ range (p + 1 - r + 1), (p + 1 - j).choose (p + 1 - r - j) * g j := by
          exact_mod_cast h5
        rw [h6]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [show p + 2 - 1 - j = p + 1 - j by omega, show p + 1 - (p + 1 - j) = j by omega,
          ← Nat.choose_symm (show r ≤ p + 1 - j by omega),
          show p + 1 - j - r = p + 1 - r - j by omega]
      · rw [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    change Γ.augFaceCount (p + 1 - r) + _ = _ at h1
    have h7 : ∑ s ∈ range (p + 2), s.choose r * (d + (p + 1 - s)).choose d =
        ∑ s ∈ range (p + 2), s.choose r * g (p + 1 - s) +
          ∑ s ∈ range (p + 2), s.choose r * b s := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      rw [hb s (mem_range.1 hs), ← mul_add, Nat.add_sub_cancel' (hgle _)]
    omega

end TopComb.EckhoffKalai
