module

public import TopComb.AlgebraicShifting.CompressedComplexes
public import TopComb.EckhoffKalai.SlabFamilies

/-!
# Level systems of initial segments

Let `F k` and `a j` be numbers with `F 0 = 1`, `∂_{k+1} (F (k + 1)) ≤ F k` for `k < d`, `a 0 = F d`
and `a (j + 1) + ∂_d (a (j + 1)) ≤ a j`. The first `F k` sets with `k` elements in the
colexicographic order, for `k ≤ d`, and the first `a (s + 1)` of the `d`-sets of numbers larger than
`s` form a level system (`TopComb.EckhoffKalai.isLevelSystem_colex`).

* `TopComb.EckhoffKalai.image_succ_colexSegment_subset`: the first `m` of the `d`-sets of positive
  numbers belong to the first `m + ∂_d m` of all `d`-sets.
* `TopComb.EckhoffKalai.ncard_isLevelFace_of_le`, `TopComb.EckhoffKalai.ncard_isLevelFace_of_lt`:
  the complex of a level system `D`, `A` has `#(D k)` faces with `k` elements for `k ≤ d`, and
  `∑ s, C(s, r) #(A s)` faces with `d + 1 + r` elements.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part II: Sufficiency
  of Eckhoff's conditions*, J. Combin. Theory Ser. A 41 (1986), 167–188.
-/

@[expose] public section

open Finset Finset.Colex TopComb.AlgebraicShifting
open scoped FinsetFamily

namespace TopComb.EckhoffKalai

/-! ### Initial segments -/

/-- A set of the same size outside of an initial segment follows all its members. -/
theorem lt_of_notMem_initSeg {𝒜 : Finset (Finset ℕ)} {r : ℕ} (h : IsInitSeg 𝒜 r) {W U : Finset ℕ}
    (hW : W ∈ 𝒜) (hU : #U = r) (hU' : U ∉ 𝒜) : toColex W < toColex U := by
  rcases lt_trichotomy (toColex W) (toColex U) with h1 | h1 | h1
  · exact h1
  · exact absurd (toColex_inj.1 h1 ▸ hW) hU'
  · exact absurd (h.2 hW ⟨h1, hU⟩) hU'

/-- If `{0} ∪ (R + 1)` precedes `T + 1` in the colexicographic order, where `T` is a set with one
element more than `R`, then `R` belongs to the shadow of every initial segment that contains `T`. -/
theorem mem_shadow_of_insert_lt {𝒜 : Finset (Finset ℕ)} {r : ℕ} (h : IsInitSeg 𝒜 (r + 1))
    {R T : Finset ℕ} (hT : T ∈ 𝒜) (hR : #R = r)
    (hlt : toColex (insert 0 (R.image Nat.succ)) < toColex (T.image Nat.succ)) : R ∈ ∂ 𝒜 := by
  have hTr := h.1 hT
  -- it suffices to find an element `x` such that `R ∪ {x}` does not follow `T`
  have key : ∀ x ∉ R, toColex (insert x R) ≤ toColex T → R ∈ ∂ 𝒜 := fun x hx hle => by
    refine mem_shadow_iff_insert_mem.2 ⟨x, hx, ?_⟩
    rcases hle.eq_or_lt with h1 | h1
    · exact toColex_inj.1 h1 ▸ hT
    · exact h.2 hT ⟨h1, by rw [card_insert_of_notMem hx, hR]⟩
  obtain ⟨p, hpT, hpR, hp⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 hlt
  obtain ⟨q, hqT, rfl⟩ := mem_image.1 hpT
  have hqR : q ∉ R := fun h1 => hpR (mem_insert_of_mem (mem_image_of_mem _ h1))
  have hq : ∀ b ∈ R, b ∉ T → b < q := fun b hb hbT => by
    refine Nat.succ_lt_succ_iff.1 (hp _ (mem_insert_of_mem (mem_image_of_mem _ hb)) fun h1 => ?_)
    obtain ⟨c, hc, hcb⟩ := mem_image.1 h1
    exact hbT (Nat.succ_injective hcb ▸ hc)
  by_cases h1 : ∃ c ∈ T, q < c ∧ c ∉ R
  · -- `T` has a larger element that does not belong to `R`
    obtain ⟨c, hcT, hqc, hcR⟩ := h1
    refine key q hqR (toColex_lt_toColex_iff_exists_forall_lt.2 ⟨c, hcT, ?_, ?_⟩).le
    · rw [mem_insert, not_or]
      exact ⟨hqc.ne', hcR⟩
    · intro b hb hbT
      rcases mem_insert.1 hb with rfl | hb
      · exact hqc
      · exact (hq b hb hbT).trans hqc
  · push Not at h1
    by_cases h2 : ∃ x < q, x ∉ R
    · obtain ⟨x, hxq, hxR⟩ := h2
      refine key x hxR (toColex_lt_toColex_iff_exists_forall_lt.2 ⟨q, hqT, ?_, ?_⟩).le
      · rw [mem_insert, not_or]
        exact ⟨hxq.ne', hqR⟩
      · intro b hb hbT
        rcases mem_insert.1 hb with rfl | hb
        · exact hxq
        · exact hq b hb hbT
    · push Not at h2
      -- then `T = R ∪ {q}`
      have h3 : T ⊆ insert q R := fun c hc => by
        rcases lt_trichotomy c q with h4 | rfl | h4
        · exact mem_insert_of_mem (h2 c h4)
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (h1 c hc h4)
      have h4 := eq_of_subset_of_card_le h3 (by rw [card_insert_of_notMem hqR, hR, hTr])
      exact key q hqR (h4 ▸ le_rfl)

/-- **Shifted initial segments.** The first `m` of the `d`-sets of positive numbers belong to the
first `n` of all `d`-sets if `m + ∂_d m ≤ n`. -/
theorem image_succ_colexSegment_subset {d m n : ℕ} (h : m + lowerShadowBound d m ≤ n)
    (h0 : d = 0 → n ≤ 1) :
    (colexSegment d m).image (Finset.image Nat.succ) ⊆ colexSegment d n := by
  rcases d with _ | r
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [colexSegment_zero_left hm, colexSegment_zero_left (by omega)]
      simp
  intro T' hT'
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hT'
  by_contra hTn
  have hinit := isInitSeg_colexSegment (r + 1) m
  have hinitn := isInitSeg_colexSegment (r + 1) n
  have hcard : #(T.image Nat.succ) = r + 1 := by
    rw [card_image_of_injective _ Nat.succ_injective, hinit.1 hT]
  have hlt : ∀ W ∈ colexSegment (r + 1) n, toColex W < toColex (T.image Nat.succ) :=
    fun W hW => lt_of_notMem_initSeg hinitn hW hcard hTn
  -- the members without `0` are shifted members of the first segment, the others are determined by
  -- a set in the shadow
  have hsub : colexSegment (r + 1) n ⊆
      ((colexSegment (r + 1) m).erase T).image (Finset.image Nat.succ) ∪
        (∂ (colexSegment (r + 1) m)).image fun R => insert 0 (R.image Nat.succ) := by
    intro W hW
    have hWr := hinitn.1 hW
    have hpred : ∀ V : Finset ℕ, 0 ∉ V → (V.image Nat.pred).image Nat.succ = V := fun V hV => by
      rw [image_image]
      refine (image_congr fun x hx => ?_).trans image_id
      exact Nat.succ_pred_eq_of_ne_zero fun hx0 => hV (hx0 ▸ hx)
    by_cases h0W : 0 ∈ W
    · refine mem_union_right _ (mem_image.2 ⟨(W.erase 0).image Nat.pred, ?_, ?_⟩)
      · have h1 := hpred _ (notMem_erase 0 W)
        refine mem_shadow_of_insert_lt hinit hT ?_ ?_
        · rw [← card_image_of_injective _ Nat.succ_injective, h1, card_erase_of_mem h0W, hWr,
            Nat.add_sub_cancel]
        · rw [h1, insert_erase h0W]
          exact hlt W hW
      · rw [hpred _ (notMem_erase 0 W), insert_erase h0W]
    · refine mem_union_left _ (mem_image.2 ⟨W.image Nat.pred, ?_, hpred W h0W⟩)
      have h1 : toColex (W.image Nat.pred) < toColex T := by
        have h2 := hlt W hW
        rw [← hpred W h0W] at h2
        exact (toColex_image_lt_toColex_image Order.succ_strictMono).1 h2
      refine mem_erase.2 ⟨fun h2 => h1.ne (congrArg toColex h2), hinit.2 hT ⟨h1, ?_⟩⟩
      rw [← card_image_of_injective _ Nat.succ_injective, hpred W h0W, hWr]
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add card_image_le card_image_le)
  have h3 := card_pos.2 ⟨T, hT⟩
  rw [card_erase_of_mem hT, card_shadow_colexSegment, card_colexSegment (by omega)] at h2
  rw [card_colexSegment (by omega)] at h2 h3
  omega

/-! ### The level system -/

/-- The first `a (s + 1)` of the `d`-sets of numbers larger than `s`. -/
def colexLevel (d : ℕ) (a : ℕ → ℕ) (s : ℕ) : Finset (Finset ℕ) :=
  (colexSegment d (a (s + 1))).image (Finset.image (· + (s + 1)))

theorem mem_colexLevel {d : ℕ} {a : ℕ → ℕ} {s : ℕ} {T : Finset ℕ} : T ∈ colexLevel d a s ↔
    ∃ S ∈ colexSegment d (a (s + 1)), S.image (· + (s + 1)) = T := mem_image

variable {d : ℕ} {F a : ℕ → ℕ}

theorem card_colexLevel (h0 : d = 0 → ∀ j, a j ≤ 1) (s : ℕ) : #(colexLevel d a s) = a (s + 1) := by
  rw [colexLevel, card_image_of_injective _ (image_injective (add_left_injective _)),
    card_colexSegment fun h => h0 h _]

/-- **The level system of initial segments.** -/
theorem isLevelSystem_colex (hF0 : F 0 = 1)
    (hF : ∀ k < d, lowerShadowBound (k + 1) (F (k + 1)) ≤ F k) (ha0 : a 0 = F d)
    (ha : ∀ j, a (j + 1) + lowerShadowBound d (a (j + 1)) ≤ a j) :
    IsLevelSystem d (fun k => colexSegment k (F k)) (colexLevel d a) := by
  have hanti : Antitone a := antitone_nat_of_succ_le fun j => by
    have := ha j
    omega
  have h0 : d = 0 → ∀ j, a j ≤ 1 := by
    rintro rfl j
    exact (hanti (Nat.zero_le j)).trans (by rw [ha0, hF0])
  have hshift : ∀ (S : Finset ℕ) (m : ℕ),
      (S.image Nat.succ).image (· + m) = S.image (· + (m + 1)) := fun S m => by
      rw [image_image]
      exact image_congr fun x _ => by simp only [Function.comp_apply]; omega
  have hmem : ∀ k ≤ d, ∀ S ∈ colexSegment k (F k), ∀ U ⊆ S, U ∈ colexSegment #U (F #U) := by
    intro k hk S hS U hU
    have hSk := card_eq_of_mem_colexSegment hS
    have h1 : S ∈ colexSegments d F := mem_colexSegments.2 ⟨by omega, by rw [hSk]; exact hS⟩
    exact (mem_colexSegments.1 (mem_colexSegments_of_subset hF h1 hU)).2
  refine ⟨?_, fun k S hS => card_eq_of_mem_colexSegment hS, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hF0, colexSegment_zero_left]
  · intro j hj W hW U hUj hU
    have hWj := card_eq_of_mem_colexSegment hW
    rcases lt_trichotomy (toColex W) (toColex U) with h1 | h1 | h1
    · exact h1
    · exact absurd (hmem j hj W hW U (toColex_inj.1 h1 ▸ Subset.refl _)) hU
    · exfalso
      obtain ⟨p, hpW, hpU, hp⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 h1
      obtain ⟨b, hbU, hbW⟩ : ∃ b ∈ U, b ∉ W := by
        by_contra! h2
        exact hU (hmem j hj W hW U h2)
      have h2 : insert p {x ∈ U | p < x} ⊆ W := insert_subset hpW fun x hx => by
        by_contra hxW
        have := hp x (mem_filter.1 hx).1 hxW
        have := (mem_filter.1 hx).2
        omega
      have h3 : #(insert p {x ∈ U | p < x}) ≤ #U := by
        rw [card_insert_of_notMem fun h => (mem_filter.1 h).2.false, Nat.succ_le_iff]
        refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
        have := (mem_filter.1 (h hbU)).2
        have := hp b hbU hbW
        omega
      obtain ⟨V, hV1, hVW, hV⟩ := exists_subsuperset_card_eq h2 h3 (by omega)
      have hVD := hmem j hj W hW V hVW
      rw [hV] at hVD
      refine hU ((isInitSeg_colexSegment #U (F #U)).2 hVD
        ⟨toColex_lt_toColex_iff_exists_forall_lt.2 ⟨p, hV1 (mem_insert_self _ _), hpU, ?_⟩, rfl⟩)
      intro x hxU hxV
      by_contra hxp
      rcases eq_or_lt_of_le (not_lt.1 hxp) with rfl | h4
      · exact hpU hxU
      · exact hxV (hV1 (mem_insert_of_mem (mem_filter.2 ⟨hxU, h4⟩)))
  · intro s
    induction s with
    | zero =>
      intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_colexLevel.1 hT
      rw [← ha0]
      exact image_succ_colexSegment_subset (ha 0) (fun h => h0 h 0) (mem_image_of_mem _ hS)
    | succ s ih =>
      refine Subset.trans (fun T hT => ?_) ih
      obtain ⟨S, hS, rfl⟩ := mem_colexLevel.1 hT
      exact mem_colexLevel.2 ⟨S.image Nat.succ, image_succ_colexSegment_subset (ha (s + 1))
        (fun h => h0 h _) (mem_image_of_mem _ hS), hshift S (s + 1)⟩
  · intro s T hT t ht
    obtain ⟨S, -, rfl⟩ := mem_colexLevel.1 hT
    obtain ⟨x, -, rfl⟩ := mem_image.1 ht
    omega
  · refine antitone_nat_of_succ_le fun s T hT => ?_
    obtain ⟨S, hS, rfl⟩ := mem_colexLevel.1 hT
    exact mem_colexLevel.2 ⟨S.image Nat.succ, image_succ_colexSegment_subset (ha (s + 1))
      (fun h => h0 h _) (mem_image_of_mem _ hS), hshift S (s + 1)⟩
  · intro s W hW T hT hlt hTA
    obtain ⟨S, hS, rfl⟩ := mem_colexLevel.1 hW
    have h1 : (T.image (· - (s + 1))).image (· + (s + 1)) = T := by
      rw [image_image]
      refine (image_congr fun x hx => ?_).trans image_id
      have := hlt x hx
      simp only [Function.comp_apply, id]
      omega
    rw [← h1]
    refine (toColex_image_lt_toColex_image fun x y hxy => Nat.add_lt_add_right hxy _).2
      (lt_of_notMem_initSeg (isInitSeg_colexSegment d (a (s + 1))) hS ?_ fun h2 =>
        hTA (mem_colexLevel.2 ⟨_, h2, h1⟩))
    rw [← card_image_of_injective _ (add_left_injective (s + 1)), h1, hT]

/-! ### The numbers of faces -/

/-- The faces with more than `d` elements are the sets `V ∪ {s} ∪ T` with `T ∈ A s` and `V ⊆ {0, …,
s - 1}`. -/
theorem ncard_isLevelFace_of_lt {D A : ℕ → Finset (Finset ℕ)} (h : IsLevelSystem d D A) {M : ℕ}
    (hM : ∀ s, M ≤ s → A s = ∅) (r : ℕ) :
    {U : Finset ℕ | IsLevelFace d D A U ∧ #U = d + 1 + r}.ncard =
      ∑ s ∈ range M, s.choose r * #(A s) := by
  let P : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
    (range M).sigma fun s => powersetCard r (range s) ×ˢ A s
  let f : (Σ _ : ℕ, Finset ℕ × Finset ℕ) → Finset ℕ := fun p => insert p.1 p.2.1 ∪ p.2.2
  have hP : ∀ p ∈ P, p.1 < M ∧ (p.2.1 ⊆ range p.1 ∧ #p.2.1 = r) ∧ p.2.2 ∈ A p.1 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h2
    exact ⟨mem_range.1 h1, mem_powersetCard.1 h3, h4⟩
  have hcard : ∀ p ∈ P, #(insert p.1 p.2.1) = r + 1 := fun p hp => by
    rw [card_insert_of_notMem fun h1 => by simpa using (hP p hp).2.1.1 h1, (hP p hp).2.1.2]
  have hle : ∀ p ∈ P, ∀ x ∈ insert p.1 p.2.1, x ≤ p.1 := fun p hp x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · exact (mem_range.1 ((hP p hp).2.1.1 hx)).le
  have hdisj : ∀ p ∈ P, Disjoint (insert p.1 p.2.1) p.2.2 := fun p hp =>
    disjoint_left.2 fun x hx hx' => by
      have := hle p hp x hx
      have := h.lt_of_mem_level _ _ (hP p hp).2.2 x hx'
      omega
  have hT : ∀ p ∈ P, {x ∈ f p | p.1 < x} = p.2.2 := fun p hp => by
    ext x
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · have := hle p hp x h1
        omega
      · exact h1
    · exact fun h1 => ⟨.inr h1, h.lt_of_mem_level _ _ (hP p hp).2.2 x h1⟩
  have hTd : ∀ p ∈ P, #p.2.2 = d := fun p hp =>
    h.card_eq d _ (h.level_subset _ (hP p hp).2.2)
  have hinj : Set.InjOn f P := by
    have h1 : ∀ p ∈ P, ∀ q ∈ P, f p = f q → ¬ p.1 < q.1 := fun p hp q hq hpq hlt => by
      have h2 : insert q.1 q.2.2 ⊆ p.2.2 := fun x hx => by
        rw [← hT p hp, hpq, mem_filter]
        rcases mem_insert.1 hx with rfl | hx
        · exact ⟨mem_union_left _ (mem_insert_self _ _), hlt⟩
        · exact ⟨mem_union_right _ hx,
            hlt.trans (h.lt_of_mem_level _ _ (hP q hq).2.2 x hx)⟩
      have h3 := card_le_card h2
      rw [card_insert_of_notMem fun h4 => (h.lt_of_mem_level _ _ (hP q hq).2.2 _ h4).false,
        hTd p hp, hTd q hq] at h3
      omega
    rintro p hp q hq hpq
    have h2 : p.1 = q.1 := le_antisymm (not_lt.1 (h1 q hq p hp hpq.symm))
      (not_lt.1 (h1 p hp q hq hpq))
    have h3 : p.2.2 = q.2.2 := by rw [← hT p hp, ← hT q hq, hpq, h2]
    have h4 : insert p.1 p.2.1 = insert q.1 q.2.1 := by
      rw [← union_sdiff_cancel_right (hdisj p hp), ← union_sdiff_cancel_right (hdisj q hq)]
      exact congrArg₂ (· \ ·) hpq h3
    have herase : ∀ p ∈ P, (insert p.1 p.2.1).erase p.1 = p.2.1 := fun p hp =>
      erase_insert fun h1 => by simpa using (hP p hp).2.1.1 h1
    have h5 : p.2.1 = q.2.1 := by rw [← herase p hp, ← herase q hq, h4, h2]
    exact Sigma.ext h2 (heq_of_eq (Prod.ext h5 h3))
  have hset : {U : Finset ℕ | IsLevelFace d D A U ∧ #U = d + 1 + r} = (P.image f : Finset _) := by
    ext U
    rw [Set.mem_ofPred_eq, mem_coe, mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩ | ⟨-, T, hTU, hTc, hTA⟩, hUr⟩
      · omega
      have hcU : #(U \ T) = r + 1 := by
        rw [card_sdiff_of_subset hTU]
        omega
      have hne : (U \ T).Nonempty := card_pos.1 (by omega)
      have hm := max'_mem _ hne
      have hmA := hTA _ hm
      refine ⟨⟨(U \ T).max' hne, (U \ T).erase ((U \ T).max' hne), T⟩, mem_sigma.2 ⟨?_,
        mem_product.2 ⟨mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩, hmA⟩⟩, ?_⟩
      · refine mem_range.2 (not_le.1 fun h1 => ?_)
        rw [hM _ h1] at hmA
        exact notMem_empty _ hmA
      · exact mem_range.2 (lt_of_le_of_ne (le_max' _ x (mem_erase.1 hx).2) (mem_erase.1 hx).1)
      · rw [card_erase_of_mem hm, hcU, Nat.add_sub_cancel]
      · change insert _ ((U \ T).erase _) ∪ T = U
        rw [insert_erase hm, sdiff_union_of_subset hTU]
    · rintro ⟨p, hp, rfl⟩
      have h1 : #(f p) = d + 1 + r := by
        rw [card_union_of_disjoint (hdisj p hp), hcard p hp, hTd p hp]
        omega
      refine ⟨.inr ⟨by omega, p.2.2, subset_union_right, hTd p hp, fun i hi => ?_⟩, h1⟩
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hi
      exact h.antitone (hle p hp i ((mem_union.1 h2).resolve_right h3)) (hP p hp).2.2
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn hinj, card_sigma]
  refine sum_congr rfl fun s _ => ?_
  rw [card_product, card_powersetCard, card_range]

/-- The faces with `k ≤ d` elements are the members of `D k`. -/
theorem ncard_isLevelFace_of_le {D A : ℕ → Finset (Finset ℕ)} (h : IsLevelSystem d D A) {k : ℕ}
    (hk : k ≤ d) : {U : Finset ℕ | IsLevelFace d D A U ∧ #U = k}.ncard = #(D k) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext U
  rw [Set.mem_ofPred_eq, mem_coe]
  constructor
  · rintro ⟨⟨-, h1⟩ | ⟨h1, -⟩, rfl⟩
    · exact h1
    · omega
  · intro hU
    have h1 := h.card_eq k U hU
    exact ⟨.inl ⟨by omega, by rw [h1]; exact hU⟩, h1⟩

end TopComb.EckhoffKalai
