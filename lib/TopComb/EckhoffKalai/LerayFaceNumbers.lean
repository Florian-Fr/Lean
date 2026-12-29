module

public import TopComb.AlgebraicShifting.CompressedComplexes
public import TopComb.EckhoffKalai.DualSkeletons
public import TopComb.EckhoffKalai.EckhoffNumbers
public import TopComb.Leray.Join

/-!
# Eckhoff's conditions for Leray complexes

The numbers of faces of a finite complex that is `d`-Leray over a field satisfy the conditions of
Eckhoff (`TopComb.EckhoffKalai.isEckhoffVector_of_isLeray`). The numbers of the faces with more than
`d` elements are treated in `TopComb.EckhoffKalai.exists_sequence_of_isLeray`. Its application to
the cone over the complex includes the faces with `d` elements.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part I: Necessity
  of Eckhoff's conditions*, Israel J. Math. 48 (1984), 175–195.
-/

@[expose] public section

open Finset TopComb.SetChain TopComb.Leray TopComb.AlgebraicShifting
open scoped FinsetFamily

namespace TopComb.EckhoffKalai

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {S : Set (Finset ι)} {d : ℕ}

/-- The complex with the vertex `0` on the set `{0, 1}`. -/
def pointComplex : Set (Finset (Fin 2)) := {s | 1 ∉ s}

theorem isLeray_pointComplex (k : Type*) [Field k] : IsLeray k 0 pointComplex := by
  rw [isLeray_iff_acyc]
  intro W n hn
  have h1 : induced pointComplex W = {s | s ⊆ W.erase 1} := by
    ext s
    exact and_comm.trans subset_erase.symm
  rw [h1]
  rcases (W.erase 1).eq_empty_or_nonempty with h | h
  · refine acyc_of_card_ne fun s hs => ?_
    rw [h, Set.mem_ofPred_eq, subset_empty] at hs
    rw [hs, card_empty]
    exact hn.ne
  · exact acyc_subsets k h n

/-- The numbers of faces of the cone over a complex. -/
theorem ncard_faces_join_pointComplex (S : Set (Finset ι)) (m : ℕ) :
    (faces (join S pointComplex) (m + 1)).ncard = (faces S (m + 1)).ncard + (faces S m).ncard := by
  classical
  have hinl := inlLex_injective (α := ι) (β := Fin 2)
  have hnot : ∀ s : Finset ι, (inrLex 0 : ι ⊕ₗ Fin 2) ∉ s.image inlLex := fun s h => by
    obtain ⟨a, -, h⟩ := mem_image.1 h
    exact inlLex_ne_inrLex a 0 h
  have hset : faces (join S pointComplex) (m + 1) = Finset.image inlLex '' faces S (m + 1) ∪
      (fun s => insert (inrLex 0) (s.image inlLex)) '' faces S m := by
    ext u
    constructor
    · rintro ⟨hu, hc⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := hu
      have ht' : t = ∅ ∨ t = {0} := by
        rw [← subset_singleton_iff]
        intro x hx
        have h1 : x ≠ 1 := fun h => ht (h ▸ hx)
        rw [mem_singleton]
        omega
      rcases ht' with rfl | rfl
      · rw [image_empty, union_empty] at hc ⊢
        exact .inl ⟨s, ⟨hs, by rwa [card_image_of_injective _ hinl] at hc⟩, rfl⟩
      · rw [image_singleton, union_comm, ← insert_eq] at hc ⊢
        rw [card_insert_of_notMem (hnot s), card_image_of_injective _ hinl] at hc
        exact .inr ⟨s, ⟨hs, by omega⟩, rfl⟩
    · rintro (⟨s, ⟨hs, hc⟩, rfl⟩ | ⟨s, ⟨hs, hc⟩, rfl⟩)
      · refine ⟨⟨s, hs, ∅, notMem_empty _, by rw [image_empty, union_empty]⟩, ?_⟩
        rw [card_image_of_injective _ hinl, hc]
      · refine ⟨⟨s, hs, {0}, by simp [pointComplex], ?_⟩, ?_⟩
        · rw [image_singleton, union_comm, ← insert_eq]
        · rw [card_insert_of_notMem (hnot s), card_image_of_injective _ hinl, hc]
  rw [hset, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (image_injective hinl), Set.ncard_image_of_injective]
  · intro s t hst
    refine image_injective hinl ?_
    rw [← erase_insert (hnot s), ← erase_insert (hnot t)]
    exact congrArg (·.erase (inrLex 0)) hst
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, -, rfl⟩ ⟨t, -, h⟩
    exact hnot s (h ▸ mem_insert_self _ _)

/-- **The inequalities for the large faces of a Leray complex.** -/
theorem exists_isLevelSequence_of_isLeray {k : Type*} [Field k] (hS : IsLowerSet S)
    (h : IsLeray k d S) : ∃ a, IsLevelSequence d (fun m => (faces S m).ncard) a := by
  classical
  have hY : IsLowerSet pointComplex := fun _ _ hba ha h => ha (hba h)
  have huniv : univ ∉ join S pointComplex := fun h => by
    have h1 := (mem_join.1 h).2
    exact h1 (mem_rightPart.2 (mem_univ _))
  obtain ⟨b, M, hM, hb, hF⟩ := exists_sequence_of_isLeray (isLowerSet_join hS hY) huniv
    (h.join (K := k) hS hY (isLeray_pointComplex k))
  rw [Nat.add_zero] at hF
  simp only [Nat.add_zero] at hb
  -- sums over the sequence do not depend on the range
  have hrange : ∀ M', (∀ s, M' ≤ s → b s = 0) → ∀ r,
      (faces S (d + 1 + r)).ncard + (faces S (d + r)).ncard =
        ∑ s ∈ range (M' + 1), s.choose r * b s := fun M' hM' r => by
    have h1 := hF r
    rw [show d + 1 + r = d + r + 1 by omega, ncard_faces_join_pointComplex] at h1
    rw [show d + 1 + r = d + r + 1 by omega, h1]
    refine sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_) fun _ _ _ => rfl
    · rw [hM' s (by rw [mem_range] at hs; omega), mul_zero]
    · rw [hM s (by rw [mem_range] at hs; omega), mul_zero]
  have hlarge : ∀ m, Fintype.card ι < m → (faces S m).ncard = 0 := fun m hm => by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    have := card_le_univ s
    have := hs.2
    omega
  have key : ∀ M', (∀ s, M' ≤ s → b s = 0) → ∀ r,
      (faces S (d + 1 + r)).ncard = ∑ s ∈ range M', s.choose r * b (s + 1) := by
    intro M' hM'
    have h1 : ∀ m r, Fintype.card ι + M' ≤ r + m →
        (faces S (d + 1 + r)).ncard = ∑ s ∈ range M', s.choose r * b (s + 1) := by
      intro m
      induction m with
      | zero =>
        intro r hr
        rw [hlarge _ (by omega), eq_comm]
        refine sum_eq_zero fun s hs => ?_
        rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hs; omega), zero_mul]
      | succ m ih =>
        intro r hr
        have h2 := hrange M' hM' (r + 1)
        rw [sum_range_succ', Nat.choose_zero_succ, zero_mul, add_zero, ih (r + 1) (by omega),
          show d + (r + 1) = d + 1 + r by omega] at h2
        simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib] at h2
        omega
    exact fun r => h1 (Fintype.card ι + M') r (by omega)
  refine ⟨b, ?_, ⟨M, hM⟩, hb, key⟩
  have h2 := hrange M hM 0
  rw [sum_range_succ'] at h2
  simp only [Nat.choose_zero_right, one_mul] at h2
  have h3 := key M hM 0
  simp only [Nat.choose_zero_right, one_mul] at h3
  rw [Nat.add_zero d] at h2
  change b 0 = (faces S d).ncard
  omega

/-- The inequalities of Kruskal and Katona for a finite complex. -/
theorem lowerShadowBound_ncard_faces_le (hS : IsLowerSet S) (m : ℕ) :
    lowerShadowBound (m + 1) (faces S (m + 1)).ncard ≤ (faces S m).ncard := by
  classical
  have h1 := lowerShadowBound_card_le_card_shadow (r := m + 1)
    (𝒜 := (Set.toFinite (faces S (m + 1))).toFinset) fun s hs =>
      ((Set.Finite.mem_toFinset _).1 hs).2
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h1
  refine h1.trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
  obtain ⟨t, ht, a, ha, rfl⟩ := mem_shadow_iff.1 (mem_coe.1 hs)
  obtain ⟨ht, hc⟩ := (Set.Finite.mem_toFinset _).1 ht
  exact ⟨hS (erase_subset a t) ht, by rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]⟩

/-- **The necessity of Eckhoff's conditions.** The numbers `F m` of faces with `m` elements of a
nonempty complex on finitely many vertices that is `d`-Leray over a field satisfy the conditions of
Eckhoff. -/
theorem isEckhoffVector_of_isLeray {k : Type*} [Field k] (hS : IsLowerSet S) (hne : S.Nonempty)
    (h : IsLeray k d S) {N : ℕ} (hN : ∀ m, N ≤ m → (faces S m).ncard = 0) :
    IsEckhoffVector N d fun m => (faces S m).ncard := by
  refine (isEckhoffVector_iff_exists_isLevelSequence hN).2
    ⟨?_, fun m _ => lowerShadowBound_ncard_faces_le hS m, exists_isLevelSequence_of_isLeray hS h⟩
  obtain ⟨s, hs⟩ := hne
  rw [Set.ncard_eq_one]
  exact ⟨∅, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hS (empty_subset s) hs, card_empty⟩,
    fun t ht => card_eq_zero.1 ht.2⟩⟩

end TopComb.EckhoffKalai
