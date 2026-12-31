module

public import TopComb.NumberTheory.ThreePrimeWindows.RestrictedSumset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.IntervalCases

/-!
# Reduction of a restricted sumset modulo `ℓ`

Lemmas for the proof of Shao–Xu, Proposition 2.2: subsets `A`, `B` of `{0, …, ℓ}` are reduced
modulo `ℓ`, and the restricted sumset `A +_Γ B` is compared with its image in `ℤ/ℓℤ`.

* `card_image_intCast_add_one`: if `0, ℓ ∈ A ⊆ {0, …, ℓ}`, then `|A mod ℓ| = |A| - 1`;
* `restrictedSum_image`: reduction commutes with restricted sums;
* `isRegular_image_intCast`: if `A +_Γ B` is `(K, s)`-regular and `K ≥ 2`, then its reduction is
  `(2K, s)`-regular;
* `card_restrictedSum_image_add_le`: `|A +_Γ B| ≥ |Ã +_Γ̃ B̃| + |B| - 2 s` (the display before
  Case 1 in the source);
* `card_le_card_filter_restrictedSum_mem_image`, `card_le_card_filter_add_mem`: the counts of
  Cases 1 and 3 of the source.

## References

* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060, Section 4.
-/

@[expose] public section

open Finset Pointwise

namespace TopComb.NumberTheory.ThreePrimeWindows

section Hom

variable {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]

/-- The image of a restricted sumset under a homomorphism is the restricted sumset of the image
of the set of pairs. -/
theorem restrictedSum_image (f : G →+ H) (Γ : Finset (G × G)) :
    restrictedSum (Γ.image (Prod.map f f)) = (restrictedSum Γ).image f := by
  simp only [restrictedSum, image_image]
  congr 1
  funext p
  simp

omit [AddCommGroup G] [DecidableEq G] [AddCommGroup H] in
/-- Every element of a subset of the image of a finite set `S` has a preimage: the number of
elements of `S` mapped into `T` is at least `|T|`. -/
theorem card_le_card_filter_map_mem {S : Finset G} {T : Finset H} (f : G → H)
    (hT : T ⊆ S.image f) : #T ≤ #{x ∈ S | f x ∈ T} := by
  refine card_le_card_of_surjOn f fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hT hy)
  exact ⟨x, mem_coe.2 (mem_filter.2 ⟨hx, mem_coe.1 hy⟩), rfl⟩

end Hom

variable {ℓ : ℕ}

theorem intCast_injOn_Ico : Set.InjOn (Int.cast : ℤ → ZMod ℓ) (Set.Ico 0 ℓ) := by
  intro x hx y hy hxy
  rw [ZMod.intCast_eq_intCast_iff'] at hxy
  rwa [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at hxy

theorem card_le_card_image_intCast_add_one {A : Finset ℤ} (hA : A ⊆ Icc 0 (ℓ : ℤ)) :
    #A ≤ #(A.image (Int.cast : ℤ → ZMod ℓ)) + 1 := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod ℓ) (A.erase (ℓ : ℤ) : Set ℤ) := by
    refine intCast_injOn_Ico.mono fun x hx => ?_
    have hx' := mem_erase.1 hx
    have := mem_Icc.1 (hA hx'.2)
    exact ⟨this.1, lt_of_le_of_ne this.2 hx'.1⟩
  have h1 := card_image_of_injOn hinj
  have h2 := card_le_card (image_subset_image (f := (Int.cast : ℤ → ZMod ℓ)) (erase_subset
    (ℓ : ℤ) A))
  have h3 := pred_card_le_card_erase (s := A) (a := (ℓ : ℤ))
  omega

/-- If `0, ℓ ∈ A ⊆ {0, …, ℓ}`, then the reduction of `A` modulo `ℓ` has `|A| - 1` elements. -/
theorem card_image_intCast_add_one {A : Finset ℤ} (hA : A ⊆ Icc 0 (ℓ : ℤ)) (h0 : 0 ∈ A)
    (hℓ : (ℓ : ℤ) ∈ A) (hpos : 0 < ℓ) : #(A.image (Int.cast : ℤ → ZMod ℓ)) + 1 = #A := by
  have heq : A.image (Int.cast : ℤ → ZMod ℓ) = (A.erase (ℓ : ℤ)).image Int.cast := by
    refine Subset.antisymm (fun y hy => ?_) (image_subset_image (erase_subset _ _))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    by_cases hxℓ : x = ℓ
    · refine mem_image.2 ⟨0, mem_erase.2 ⟨by omega, h0⟩, ?_⟩
      rw [hxℓ, Int.cast_natCast, ZMod.natCast_self, Int.cast_zero]
    · exact mem_image.2 ⟨x, mem_erase.2 ⟨hxℓ, hx⟩, rfl⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod ℓ) (A.erase (ℓ : ℤ) : Set ℤ) := by
    refine intCast_injOn_Ico.mono fun x hx => ?_
    have hx' := mem_erase.1 hx
    have := mem_Icc.1 (hA hx'.2)
    exact ⟨this.1, lt_of_le_of_ne this.2 hx'.1⟩
  rw [heq, card_image_of_injOn hinj, card_erase_of_mem hℓ]
  have := card_pos.2 ⟨_, h0⟩
  omega

section Reduction

variable {A B : Finset ℤ} {Γ : Finset (ℤ × ℤ)} {K s : ℝ}

/-- Reduction of the pairs modulo `ℓ`. -/
abbrev reducePairs (ℓ : ℕ) (Γ : Finset (ℤ × ℤ)) : Finset (ZMod ℓ × ZMod ℓ) :=
  Γ.image (Prod.map (Int.castAddHom (ZMod ℓ)) (Int.castAddHom (ZMod ℓ)))

/-- A sum `y` of two elements of `{0, …, ℓ}` in the class of `y₀ ∈ [0, ℓ)` is one of `y₀`,
`y₀ + ℓ`, `y₀ + 2ℓ`. -/
theorem eq_of_intCast_eq {y y₀ : ℤ} (hy : 0 ≤ y ∧ y ≤ 2 * ℓ) (hy₀ : 0 ≤ y₀ ∧ y₀ < ℓ)
    (h : (y : ZMod ℓ) = y₀) : y = y₀ ∨ y = y₀ + ℓ ∨ y = y₀ + 2 * ℓ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y₀ y ℓ).1 h.symm
  have hℓ : (0 : ℤ) < ℓ := by omega
  have hk0 : 0 ≤ k := by
    by_contra hk0; push Not at hk0
    have : (ℓ : ℤ) * k ≤ -ℓ := by nlinarith
    omega
  have hk2 : k ≤ 2 := by
    by_contra hk2; push Not at hk2
    have : (ℓ : ℤ) * 3 ≤ ℓ * k := by nlinarith
    omega
  interval_cases k <;> omega

theorem repCount_le_one_of_subset_Icc (hA : A ⊆ Icc 0 (ℓ : ℤ)) (hB : B ⊆ Icc 0 (ℓ : ℤ))
    {y : ℤ} (hy : y = 0 ∨ y = 2 * ℓ) : repCount A B y ≤ 1 := by
  refine card_le_one.2 fun p hp q hq => ?_
  simp only [mem_filter, mem_product] at hp hq
  have h1 := mem_Icc.1 (hA hp.1.1)
  have h2 := mem_Icc.1 (hB hp.1.2)
  have h3 := mem_Icc.1 (hA hq.1.1)
  have h4 := mem_Icc.1 (hB hq.1.2)
  refine Prod.ext ?_ ?_ <;> omega

theorem repCount_eq_zero_of_subset_Icc (hA : A ⊆ Icc 0 (ℓ : ℤ)) (hB : B ⊆ Icc 0 (ℓ : ℤ))
    {y : ℤ} (hy : 2 * (ℓ : ℤ) < y) : repCount A B y = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h => ?_)
  have h1 := mem_Icc.1 (hA (mem_product.1 hp).1)
  have h2 := mem_Icc.1 (hB (mem_product.1 hp).2)
  omega

/-- **Reduction preserves regularity** (Shao–Xu, proof of Proposition 2.2): if `A +_Γ B` is
`(K, s)`-regular with `A, B ⊆ {0, …, ℓ}` and `K ≥ 2`, then its reduction modulo `ℓ` is
`(2K, s)`-regular. -/
theorem isRegular_image_intCast (hpos : 0 < ℓ) (hA : A ⊆ Icc 0 (ℓ : ℤ))
    (hB : B ⊆ Icc 0 (ℓ : ℤ)) (h : IsRegular A B Γ K s) (hK : 2 ≤ K) :
    IsRegular (A.image (Int.cast : ℤ → ZMod ℓ)) (B.image Int.cast) (reducePairs ℓ Γ)
      (2 * K) s := by
  have : NeZero ℓ := ⟨hpos.ne'⟩
  refine ⟨fun p hp => ?_, fun a ha => ?_, fun b hb => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := mem_product.1 (h.subset hq)
    exact mem_product.2 ⟨mem_image_of_mem _ this.1, mem_image_of_mem _ this.2⟩
  · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    refine le_trans (Nat.cast_le.2 ?_) (h.left a' ha')
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := (Int.cast : ℤ → ZMod ℓ)))
    simp only [mem_filter, mem_image] at hy ⊢
    obtain ⟨⟨b', hb', rfl⟩, hnot⟩ := hy
    exact ⟨b', ⟨hb', fun hΓ => hnot ⟨(a', b'), hΓ, rfl⟩⟩, rfl⟩
  · obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    refine le_trans (Nat.cast_le.2 ?_) (h.right b' hb')
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := (Int.cast : ℤ → ZMod ℓ)))
    simp only [mem_filter, mem_image] at hy ⊢
    obtain ⟨⟨a', ha', rfl⟩, hnot⟩ := hy
    exact ⟨a', ⟨ha', fun hΓ => hnot ⟨(a', b'), hΓ, rfl⟩⟩, rfl⟩
  · by_contra hxS
    -- Every representation in `ℤ` of a class outside the reduced sumset is unpopular.
    have hsmall : ∀ y : ℤ, (y : ZMod ℓ) = x → (repCount A B y : ℝ) < K := by
      intro y hy
      by_contra hK'
      refine hxS ?_
      rw [reducePairs, restrictedSum_image, ← hy]
      exact mem_image_of_mem _ (h.popular y (not_lt.1 hK'))
    set y₀ : ℤ := ((x.val : ℕ) : ℤ) with hy₀
    have hy₀x : (y₀ : ZMod ℓ) = x := by rw [hy₀, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hy₀b : 0 ≤ y₀ ∧ y₀ < ℓ := ⟨by omega, by rw [hy₀]; exact_mod_cast ZMod.val_lt x⟩
    -- Lift the representations of `x` to representations in `ℤ`.
    have hlift : repCount (A.image (Int.cast : ℤ → ZMod ℓ)) (B.image Int.cast) x ≤
        #{q ∈ A ×ˢ B | ((q.1 + q.2 : ℤ) : ZMod ℓ) = x} := by
      refine card_le_card_of_surjOn (Prod.map Int.cast Int.cast) fun p hp => ?_
      simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨a', ha', h1⟩, ⟨b', hb', h2⟩⟩, h3⟩ := hp
      exact ⟨(a', b'), by simp [ha', hb', h1, h2, h3], by simp [h1, h2]⟩
    have hsplit : #{q ∈ A ×ˢ B | ((q.1 + q.2 : ℤ) : ZMod ℓ) = x} ≤
        repCount A B y₀ + repCount A B (y₀ + ℓ) + repCount A B (y₀ + 2 * ℓ) := by
      refine (card_le_card fun q hq => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [mem_filter, mem_product] at hq
      have h1 := mem_Icc.1 (hA hq.1.1)
      have h2 := mem_Icc.1 (hB hq.1.2)
      have hq' : ((q.1 + q.2 : ℤ) : ZMod ℓ) = y₀ := by rw [hq.2, hy₀x]
      rcases eq_of_intCast_eq ⟨by omega, by omega⟩ hy₀b hq' with h | h | h <;>
        simp [hq.1, h]
    have hc1 := hsmall y₀ hy₀x
    have hc2 := hsmall (y₀ + ℓ) (by simp [hy₀x])
    have hc3 := hsmall (y₀ + 2 * ℓ) (by simp [hy₀x])
    have htot : (repCount (A.image (Int.cast : ℤ → ZMod ℓ)) (B.image Int.cast) x : ℝ) ≤
        repCount A B y₀ + repCount A B (y₀ + ℓ) + repCount A B (y₀ + 2 * ℓ) := by
      exact_mod_cast hlift.trans hsplit
    rcases eq_or_lt_of_le hy₀b.1 with h0 | h0
    · have e1 := repCount_le_one_of_subset_Icc hA hB (y := y₀) (Or.inl h0.symm)
      have e3 := repCount_le_one_of_subset_Icc hA hB (y := y₀ + 2 * ℓ) (Or.inr (by omega))
      have : (repCount A B y₀ : ℝ) ≤ 1 := by exact_mod_cast e1
      have : (repCount A B (y₀ + 2 * ℓ) : ℝ) ≤ 1 := by exact_mod_cast e3
      linarith
    · have e3 := repCount_eq_zero_of_subset_Icc hA hB (y := y₀ + 2 * ℓ) (by omega)
      rw [e3, Nat.cast_zero] at htot
      linarith

/-- The display before Case 1 in Shao–Xu, proof of Proposition 2.2: if `0, ℓ ∈ A`, then
`|A +_Γ B| ≥ |Ã +_Γ̃ B̃| + |B| - 2 s`. -/
theorem card_restrictedSum_image_add_le (hpos : 0 < ℓ) (h0 : 0 ∈ A)
    (hℓ : (ℓ : ℤ) ∈ A) (h : IsRegular A B Γ K s) :
    (#(restrictedSum (reducePairs ℓ Γ)) : ℝ) + #B - 2 * s ≤ #(restrictedSum Γ) := by
  set S := restrictedSum Γ
  set G₀ := B.filter fun b => (0, b) ∈ Γ ∧ ((ℓ : ℤ), b) ∈ Γ
  set T := G₀.image (· + (ℓ : ℤ))
  have hG₀ : (#B : ℝ) - 2 * s ≤ #G₀ := by
    have hcompl : B.filter (fun b => ¬((0, b) ∈ Γ ∧ ((ℓ : ℤ), b) ∈ Γ)) ⊆
        B.filter (fun b => (0, b) ∉ Γ) ∪ B.filter (fun b => ((ℓ : ℤ), b) ∉ Γ) := by
      intro b hb
      simp only [mem_filter, mem_union, not_and_or] at hb ⊢
      tauto
    have h1 := (card_le_card hcompl).trans (card_union_le _ _)
    have h2 := card_filter_add_card_filter_not (s := B)
      (fun b => (0, b) ∈ Γ ∧ ((ℓ : ℤ), b) ∈ Γ)
    have h3 := h.left 0 h0
    have h4 := h.left ℓ hℓ
    have : (#G₀ : ℝ) + #(B.filter fun b => ¬((0, b) ∈ Γ ∧ ((ℓ : ℤ), b) ∈ Γ)) = #B := by
      exact_mod_cast h2
    have : (#(B.filter fun b => ¬((0, b) ∈ Γ ∧ ((ℓ : ℤ), b) ∈ Γ)) : ℝ) ≤
        #(B.filter fun b => (0, b) ∉ Γ) + #(B.filter fun b => ((ℓ : ℤ), b) ∉ Γ) := by
      exact_mod_cast h1
    linarith
  have hTS : T ⊆ S := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    have := (mem_filter.1 hb).2.2
    rw [add_comm]; exact add_mem_restrictedSum this
  have hT : #T = #G₀ := card_image_of_injective _ (add_left_injective _)
  -- The least element of each fiber of `S` is outside `T`.
  have hsurj : restrictedSum (reducePairs ℓ Γ) ⊆ (S \ T).image Int.cast := by
    intro y hy
    rw [reducePairs, restrictedSum_image] at hy
    have hne : (S.filter fun x : ℤ => (x : ZMod ℓ) = y).Nonempty := by
      obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
      exact ⟨x, mem_filter.2 ⟨hx, hxy⟩⟩
    set x := (S.filter fun x : ℤ => (x : ZMod ℓ) = y).min' hne
    have hx := min'_mem _ hne
    refine mem_image.2 ⟨x, mem_sdiff.2 ⟨(mem_filter.1 hx).1, fun hxT => ?_⟩, (mem_filter.1 hx).2⟩
    obtain ⟨b, hb, hbx⟩ := mem_image.1 hxT
    have hbS : b ∈ S := by
      have := (mem_filter.1 hb).2.1
      simpa using add_mem_restrictedSum this
    have hbmem : b ∈ S.filter fun x : ℤ => (x : ZMod ℓ) = y := by
      refine mem_filter.2 ⟨hbS, ?_⟩
      rw [← (mem_filter.1 hx).2]
      change ((b : ℤ) : ZMod ℓ) = ((x : ℤ) : ZMod ℓ)
      rw [← hbx]
      simp
    have h1 : x ≤ b := min'_le _ _ hbmem
    omega
  have h1 := (card_le_card hsurj).trans card_image_le
  rw [card_sdiff_of_subset hTS, hT] at h1
  have h2 := card_le_card hTS
  rw [hT] at h2
  have : (#(restrictedSum (reducePairs ℓ Γ)) : ℝ) + #G₀ ≤ #S := by
    exact_mod_cast (by omega : #(restrictedSum (reducePairs ℓ Γ)) + #G₀ ≤ #S)
  linarith

/-- Case 1 of Shao–Xu, proof of Proposition 2.2: if `0, ℓ ∈ A` and `B ⊆ {0, …, ℓ}`, at least
`2|B| - 2s - 1` elements of `A +_Γ B` reduce into `B̃`. -/
theorem card_filter_restrictedSum_mem_image (hB : B ⊆ Icc 0 (ℓ : ℤ)) (h0 : 0 ∈ A)
    (hℓ : (ℓ : ℤ) ∈ A) (h : IsRegular A B Γ K s) :
    (2 * #B : ℝ) - 2 * s - 1 ≤
      #((restrictedSum Γ).filter fun x : ℤ => (x : ZMod ℓ) ∈ B.image (Int.cast : ℤ → ZMod ℓ)) := by
  set G₀ := B.filter fun b => (0, b) ∈ Γ
  set Gℓ := B.filter fun b => ((ℓ : ℤ), b) ∈ Γ
  set U := G₀ ∪ Gℓ.image (· + (ℓ : ℤ))
  have hU : U ⊆ (restrictedSum Γ).filter fun x : ℤ => (x : ZMod ℓ) ∈ B.image
      (Int.cast : ℤ → ZMod ℓ) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := mem_filter.1 hx
      refine mem_filter.2 ⟨by simpa using add_mem_restrictedSum this.2, mem_image_of_mem _
        this.1⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      have := mem_filter.1 hb
      refine mem_filter.2 ⟨by rw [add_comm]; exact add_mem_restrictedSum this.2, ?_⟩
      exact mem_image.2 ⟨b, this.1, by simp⟩
  have hinter : #(G₀ ∩ Gℓ.image (· + (ℓ : ℤ))) ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_inter.1 hx).2
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_inter.1 hy).2
    have h1 := mem_Icc.1 (hB (mem_filter.1 (mem_inter.1 hx).1).1)
    have h2 := mem_Icc.1 (hB (mem_filter.1 (mem_inter.1 hy).1).1)
    have h3 := mem_Icc.1 (hB (mem_filter.1 hb).1)
    have h4 := mem_Icc.1 (hB (mem_filter.1 hc).1)
    omega
  have hcard := card_union_add_card_inter G₀ (Gℓ.image (· + (ℓ : ℤ)))
  rw [card_image_of_injective _ (add_left_injective _)] at hcard
  have hG₀ : (#B : ℝ) - s ≤ #G₀ := by
    have h1 := card_filter_add_card_filter_not (s := B) (fun b => (0, b) ∈ Γ)
    have h2 := h.left 0 h0
    have : (#G₀ : ℝ) + #{b ∈ B | (0, b) ∉ Γ} = #B := by exact_mod_cast h1
    linarith
  have hGℓ : (#B : ℝ) - s ≤ #Gℓ := by
    have h1 := card_filter_add_card_filter_not (s := B) (fun b => ((ℓ : ℤ), b) ∈ Γ)
    have h2 := h.left ℓ hℓ
    have : (#Gℓ : ℝ) + #{b ∈ B | ((ℓ : ℤ), b) ∉ Γ} = #B := by exact_mod_cast h1
    linarith
  have h1 : (#G₀ : ℝ) + #Gℓ ≤ #(G₀ ∪ Gℓ.image (· + (ℓ : ℤ))) + 1 := by
    exact_mod_cast (by omega : #G₀ + #Gℓ ≤ #(G₀ ∪ Gℓ.image (· + (ℓ : ℤ))) + 1)
  have h2 : (#(G₀ ∪ Gℓ.image (· + (ℓ : ℤ))) : ℝ) ≤ #((restrictedSum Γ).filter
      fun x : ℤ => (x : ZMod ℓ) ∈ B.image (Int.cast : ℤ → ZMod ℓ)) := by
    exact_mod_cast card_le_card hU
  linarith

end Reduction

section Staircase

variable {A B A' B' : Finset ℤ} {Γ : Finset (ℤ × ℤ)} {K s : ℝ}

/-- The count (4.6) of Shao–Xu, proof of Proposition 2.2: for nonempty `A' ⊆ A`, `B' ⊆ B` and
a `(K, s)`-regular `A +_Γ B`, the sums of `A' +_Γ B'` with a property `P` that holds for all of
`A' + B'` number at least `|A'| + |B'| - 2 s - 1`. -/
theorem card_le_card_filter_add_mem (h : IsRegular A B Γ K s) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ a ∈ A', ∀ b ∈ B', P (a + b)) :
    (#A' : ℝ) + #B' - 2 * s - 1 ≤ #{x ∈ restrictedSum Γ | P x} := by
  set x₁ := A'.min' hA'ne
  set y₁ := B'.max' hB'ne
  have hx₁ : x₁ ∈ A' := min'_mem _ _
  have hy₁ : y₁ ∈ B' := max'_mem _ _
  set U₁ := (B'.filter fun b => (x₁, b) ∈ Γ).image (x₁ + ·)
  set U₂ := (A'.filter fun a => (a, y₁) ∈ Γ).image (· + y₁)
  have hU : U₁ ∪ U₂ ⊆ {x ∈ restrictedSum Γ | P x} := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      have := mem_filter.1 hb
      exact mem_filter.2 ⟨add_mem_restrictedSum this.2, hP _ hx₁ _ this.1⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      have := mem_filter.1 ha
      exact mem_filter.2 ⟨add_mem_restrictedSum this.2, hP _ this.1 _ hy₁⟩
  have hinter : #(U₁ ∩ U₂) ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_inter.1 hx).1
    obtain ⟨a, ha, hab⟩ := mem_image.1 (mem_inter.1 hx).2
    obtain ⟨b', hb', rfl⟩ := mem_image.1 (mem_inter.1 hy).1
    obtain ⟨a', ha', hab'⟩ := mem_image.1 (mem_inter.1 hy).2
    have e1 := min'_le A' a (mem_filter.1 ha).1
    have e2 := min'_le A' a' (mem_filter.1 ha').1
    have e3 := le_max' B' b (mem_filter.1 hb).1
    have e4 := le_max' B' b' (mem_filter.1 hb').1
    omega
  have hcard := card_union_add_card_inter U₁ U₂
  have hU₁ : #U₁ = #(B'.filter fun b => (x₁, b) ∈ Γ) :=
    card_image_of_injective _ (add_right_injective _)
  have hU₂ : #U₂ = #(A'.filter fun a => (a, y₁) ∈ Γ) :=
    card_image_of_injective _ (add_left_injective _)
  have hc1 : (#B' : ℝ) - s ≤ #(B'.filter fun b => (x₁, b) ∈ Γ) := by
    have h1 := card_filter_add_card_filter_not (s := B') (fun b => (x₁, b) ∈ Γ)
    have h2 := h.left x₁ (hA' hx₁)
    have h3 : #{b ∈ B' | (x₁, b) ∉ Γ} ≤ #{b ∈ B | (x₁, b) ∉ Γ} :=
      card_le_card (filter_subset_filter _ hB')
    have : (#(B'.filter fun b => (x₁, b) ∈ Γ) : ℝ) + #{b ∈ B' | (x₁, b) ∉ Γ} = #B' := by
      exact_mod_cast h1
    have : (#{b ∈ B' | (x₁, b) ∉ Γ} : ℝ) ≤ #{b ∈ B | (x₁, b) ∉ Γ} := by exact_mod_cast h3
    linarith
  have hc2 : (#A' : ℝ) - s ≤ #(A'.filter fun a => (a, y₁) ∈ Γ) := by
    have h1 := card_filter_add_card_filter_not (s := A') (fun a => (a, y₁) ∈ Γ)
    have h2 := h.right y₁ (hB' hy₁)
    have h3 : #{a ∈ A' | (a, y₁) ∉ Γ} ≤ #{a ∈ A | (a, y₁) ∉ Γ} :=
      card_le_card (filter_subset_filter _ hA')
    have : (#(A'.filter fun a => (a, y₁) ∈ Γ) : ℝ) + #{a ∈ A' | (a, y₁) ∉ Γ} = #A' := by
      exact_mod_cast h1
    have : (#{a ∈ A' | (a, y₁) ∉ Γ} : ℝ) ≤ #{a ∈ A | (a, y₁) ∉ Γ} := by exact_mod_cast h3
    linarith
  have h1 : (#(B'.filter fun b => (x₁, b) ∈ Γ) : ℝ) + #(A'.filter fun a => (a, y₁) ∈ Γ) ≤
      #(U₁ ∪ U₂) + 1 := by exact_mod_cast (by omega)
  have h2 : (#(U₁ ∪ U₂) : ℝ) ≤ #{x ∈ restrictedSum Γ | P x} := by
    exact_mod_cast card_le_card hU
  linarith

end Staircase

end TopComb.NumberTheory.ThreePrimeWindows

end
