module

public import TopComb.ConvexPosition.HortonSets
public import TopComb.ConvexPosition.HortonSetsInSpace

/-!
# Horton sets in the plane as a special case of Horton sets in `ℝ^d`

For `d = 2` the prime number in the definition of Horton sets in `ℝ^d` is `2`. The two residue
classes consist of the points `x 1, x 3, …` and of the points `x 2, x 4, …`, and there is only one
set of two residues. Therefore a finite set in general position in the plane without common
coordinates is a Horton set in `ℝ^2` if and only if it is a planar Horton set.

## Main results

* `TopComb.ConvexPosition.liesHighAbove_iff_highAbove`: the two descriptions of the relation "high
  above" in the plane.
* `TopComb.ConvexPosition.isHortonOfDim_one_iff`: Horton sets in `ℝ^2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace TopComb.ConvexPosition

open TopComb.Incidences TopComb.Transversal

private theorem mul_signedArea {p q x u : Pt 2} {c : ℝ} (hp : ⟪u, p⟫ = c) (hq : ⟪u, q⟫ = c) :
    u 1 * signedArea p q x = (q 0 - p 0) * (⟪u, x⟫ - c) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hp hq ⊢
  unfold signedArea
  linear_combination (x 0 - p 0) * (hp - hq) - (q 0 - p 0) * hp

/-- A line through two points. -/
private theorem exists_line {p q : Pt 2} (h : p 0 < q 0) :
    ∃ (u : Pt 2) (c : ℝ), 0 < u 1 ∧ ⟪u, p⟫ = c ∧ ⟪u, q⟫ = c := by
  refine ⟨!₂[p 1 - q 1, q 0 - p 0], (p 1 - q 1) * p 0 + (q 0 - p 0) * p 1, by simpa using h, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp
    ring

/-- The relation "high above" in the plane, in terms of lines and in terms of signed areas. -/
theorem liesHighAbove_iff_highAbove {A B : Finset (Pt 2)}
    (h : Set.InjOn (fun p : Pt 2 => p 0) (A ∪ B : Set (Pt 2))) :
    LiesHighAbove A B ↔ HighAbove A B := by
  classical
  have hpair : ∀ {L : Finset (Pt 2)}, (L : Set (Pt 2)) ⊆ A ∪ B → ∀ T ⊆ L, #T = 1 + 1 →
      ∃ p ∈ T, ∃ q ∈ T, p 0 < q 0 := fun {L} hL T hT hTd => by
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by omega : 1 < #T)
    rcases lt_trichotomy (p 0) (q 0) with h1 | h1 | h1
    · exact ⟨p, hp, q, hq, h1⟩
    · exact absurd (h (hL (hT hp)) (hL (hT hq)) h1) hpq
    · exact ⟨q, hq, p, hp, h1⟩
  have hc : ∀ {p q : Pt 2}, p 0 < q 0 → #({p, q} : Finset (Pt 2)) = 1 + 1 := fun hpq =>
    card_pair fun h => hpq.ne (congrArg (fun z : Pt 2 => z 0) h)
  constructor
  · intro hAB
    refine ⟨h, fun p hp q hq hpq y hy => ?_, fun p hp q hq hpq y hy => ?_⟩
    · obtain ⟨u, c, hu, h1, h2⟩ := exists_line hpq
      have h3 := hAB.above {p, q} (insert_subset hp (singleton_subset_iff.2 hq)) (hc hpq) u c hu
        (by simp [h1, h2]) y hy
      have h4 := mul_signedArea (x := y) h1 h2
      by_contra! h5
      nlinarith [mul_nonneg hu.le h5, mul_pos (sub_pos.2 hpq) (sub_pos.2 h3)]
    · obtain ⟨u, c, hu, h1, h2⟩ := exists_line hpq
      have h3 := hAB.below {p, q} (insert_subset hp (singleton_subset_iff.2 hq)) (hc hpq) u c hu
        (by simp [h1, h2]) y hy
      have h4 := mul_signedArea (x := y) h1 h2
      by_contra! h5
      nlinarith [mul_nonneg hu.le (neg_nonneg.2 h5), mul_pos (sub_pos.2 hpq) (sub_pos.2 h3)]
  · intro hAB
    refine ⟨fun T hT hTd u c hu huc b hb => ?_, fun T hT hTd u c hu huc a ha => ?_⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := hpair Set.subset_union_left T hT hTd
      have h3 := hAB.signedArea_neg p (hT hp) q (hT hq) hpq b hb
      have h4 := mul_signedArea (x := b) (huc p hp) (huc q hq)
      have hu' : 0 < u 1 := hu
      by_contra! h5
      nlinarith [mul_pos hu' (neg_pos.2 h3), mul_nonneg (sub_pos.2 hpq).le (sub_nonneg.2 h5)]
    · obtain ⟨p, hp, q, hq, hpq⟩ := hpair Set.subset_union_right T hT hTd
      have h3 := hAB.signedArea_pos p (hT hp) q (hT hq) hpq a ha
      have h4 := mul_signedArea (x := a) (huc p hp) (huc q hq)
      have hu' : 0 < u 1 := hu
      by_contra! h5
      nlinarith [mul_pos hu' h3, mul_nonneg (sub_pos.2 hpq).le (sub_nonneg.2 h5)]

private theorem residueClass_zero (H : Finset (Pt 2)) : residueClass 2 0 H = oddPoints H := by
  ext x
  rw [residueClass, mem_filter, mem_oddPoints, Nat.even_iff]
  rfl

private theorem residueClass_one (H : Finset (Pt 2)) : residueClass 2 1 H = evenPoints H := by
  ext x
  rw [residueClass, mem_filter, mem_evenPoints, Nat.odd_iff]
  rfl

/-- The step of the recursion in the plane. -/
private theorem isHortonOfDim_one_step {H : Finset (Pt 2)} (h : InStrongPosition H) :
    IsHortonOfDim 1 H ↔ #H ≤ 1 ∨ IsHortonOfDim 1 (evenPoints H) ∧ IsHortonOfDim 1 (oddPoints H) ∧
      (HighAbove (oddPoints H) (evenPoints H) ∨ HighAbove (evenPoints H) (oddPoints H)) := by
  classical
  have hinj : ∀ {A B : Finset (Pt 2)}, A ⊆ H → B ⊆ H →
      Set.InjOn (fun p : Pt 2 => p 0) (A ∪ B : Set (Pt 2)) := fun hA hB =>
    (h.2 0).mono (Set.union_subset (coe_subset.2 hA) (coe_subset.2 hB))
  have ho : oddPoints H ⊆ H := filter_subset _ _
  have he : evenPoints H ⊆ H := filter_subset _ _
  rw [isHortonOfDim_succ_iff, Nat.nth_prime_zero_eq_two]
  simp only [h, true_and, show IsHortonOfDim 0 (H.image (BorsukUlam.dropLast (0 + 1))) from trivial]
  refine or_congr_right ⟨fun ⟨h1, h2⟩ => ?_,
    fun ⟨h1, h2, h3⟩ => ⟨fun r hr => ?_, fun I hI hIc => ?_⟩⟩
  · refine ⟨residueClass_one H ▸ h1 1 (by omega), residueClass_zero H ▸ h1 0 (by omega), ?_⟩
    obtain ⟨J, K, hJK, hdis, ⟨j, hj⟩, ⟨k, hk⟩, hab⟩ := h2 (range 2) Subset.rfl (by simp)
    have hjk : j ≠ k := fun h => disjoint_left.1 hdis hj (h ▸ hk)
    have hj2 : j < 2 := mem_range.1 (hJK ▸ mem_union_left K hj)
    have hk2 : k < 2 := mem_range.1 (hJK ▸ mem_union_right J hk)
    have h3 := hab.mono (subset_biUnion_of_mem (fun r => residueClass 2 r H) hj)
      (subset_biUnion_of_mem (fun r => residueClass 2 r H) hk)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 := by omega
    · rw [residueClass_zero, residueClass_one] at h3
      exact Or.inl ((liesHighAbove_iff_highAbove (hinj ho he)).1 h3)
    · rw [residueClass_zero, residueClass_one] at h3
      exact Or.inr ((liesHighAbove_iff_highAbove (hinj he ho)).1 h3)
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rwa [residueClass_zero]
    · rwa [residueClass_one]
  · obtain rfl : I = range 2 := eq_of_subset_of_card_le hI (by simpa using hIc)
    rcases h3 with h3 | h3
    · refine ⟨{0}, {1}, by decide, by decide, by decide, by decide, ?_⟩
      rw [singleton_biUnion, singleton_biUnion, residueClass_zero, residueClass_one]
      exact (liesHighAbove_iff_highAbove (hinj ho he)).2 h3
    · refine ⟨{1}, {0}, by decide, by decide, by decide, by decide, ?_⟩
      rw [singleton_biUnion, singleton_biUnion, residueClass_zero, residueClass_one]
      exact (liesHighAbove_iff_highAbove (hinj he ho)).2 h3

/-- **Horton sets in `ℝ^2`.** For a finite set in general position in the plane whose points have
distinct coordinates, the definition of Horton sets in `ℝ^d` with `d = 2` is the definition of
planar Horton sets. J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2. -/
theorem isHortonOfDim_one_iff {H : Finset (Pt 2)} (h : InStrongPosition H) :
    IsHortonOfDim 1 H ↔ IsHorton H := by
  constructor
  · suffices key : ∀ {H : Finset (Pt 2)}, HortonRecursion 2 (IsHortonOfDim 0) H → IsHorton H by
      intro h1
      rw [IsHortonOfDim, Nat.nth_prime_zero_eq_two] at h1
      exact key h1
    intro H h1
    induction h1 with
    | small H _ _ hc => exact .of_card_le_one hc
    | step H h hQ hr hI ih =>
      by_cases hc : #H ≤ 1
      · exact .of_card_le_one hc
      · have h1 : IsHortonOfDim 1 H := by
          rw [IsHortonOfDim, Nat.nth_prime_zero_eq_two]
          exact .step H h hQ hr hI
        obtain ⟨-, -, h4⟩ := ((isHortonOfDim_one_step h).1 h1).resolve_left hc
        exact .of_parts (not_le.1 hc) (residueClass_one H ▸ ih 1 (by omega))
          (residueClass_zero H ▸ ih 0 (by omega)) h4
  · intro h1
    induction h1 with
    | of_card_le_one hc => exact (isHortonOfDim_one_step h).2 (Or.inl hc)
    | of_parts _ _ _ h2 ih0 ih1 =>
      exact (isHortonOfDim_one_step h).2 (Or.inr ⟨ih0 (h.mono (filter_subset _ _)),
        ih1 (h.mono (filter_subset _ _)), h2⟩)

end TopComb.ConvexPosition
