module

public import TopComb.ConvexPosition.Holes
public import TopComb.ConvexPosition.HortonSets
import TopComb.KSets.Planar

/-!
# Horton sets have no holes with seven points

A finite set in the plane is `r`-closed from above if for every cup of `r` of its points there is a
point of the set above the lower boundary of the convex hull of the cup
(`TopComb.ConvexPosition.IsClosedFromAbove`); `r`-closed from below is the corresponding notion for
caps. Horton sets are `4`-closed from above and from below. It follows that they have no holes with
seven or more points.

The proofs use the two parts of a Horton set, the points with odd and with even numbers. A cup of
four points that meets the lower part has at most two points in the upper part, so it contains two
points of the lower part; between them there is a point of the upper part, which lies above the
segment. If a hole meets both parts and has at least four points in the lower part, then these form
a cup. The point of the lower part that lies above this cup belongs to the triangle that is formed
by two points of the cup and a point of the hole in the upper part.

## Main results

* `TopComb.ConvexPosition.IsHorton.isClosedFromAbove`,
  `TopComb.ConvexPosition.IsHorton.isClosedFromBelow`: Horton sets are `4`-closed.
* `TopComb.ConvexPosition.IsHorton.not_isHole`: **Horton sets have no `7`-holes**, and more
  generally no holes with at least seven points.
* `TopComb.ConvexPosition.exists_card_eq_forall_not_isHole`: for every `n` there are `n` points in
  the plane, no three on a line, without a hole with seven or more points.

## References

* J. D. Horton, *Sets with no empty convex 7-gons*, Canad. Math. Bull. 26 (1983), 482–484.
* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {H Y : Finset ℝ²} {s : ℝ}

/-- The set `X` is `r`-**closed from above**: for every cup `C` of `r` points of `X` there is a
point `q ∈ X` above the lower boundary of the convex hull of `C`, that is, above some point `w` of
the convex hull with the same first coordinate. -/
def IsClosedFromAbove (r : ℕ) (X : Finset ℝ²) : Prop :=
  ∀ C ⊆ X, #C = r → IsCup C → ∃ q ∈ X, ∃ w ∈ convexHull ℝ (C : Set ℝ²), w 0 = q 0 ∧ w 1 < q 1

/-- The set `X` is `r`-**closed from below**: for every cap `C` of `r` points of `X` there is a
point `q ∈ X` below the upper boundary of the convex hull of `C`, that is, below some point `w` of
the convex hull with the same first coordinate. -/
def IsClosedFromBelow (r : ℕ) (X : Finset ℝ²) : Prop :=
  ∀ C ⊆ X, #C = r → IsCap C → ∃ q ∈ X, ∃ w ∈ convexHull ℝ (C : Set ℝ²), w 0 = q 0 ∧ q 1 < w 1

/-! ### Both signs at once -/

/-- For `s = 1` the set `A` lies deep below `B`, for `s = -1` high above. -/
private structure Separated (s : ℝ) (A B : Finset ℝ²) : Prop where
  pos : ∀ p ∈ A, ∀ q ∈ A, p 0 < q 0 → ∀ x ∈ B, 0 < s * signedArea p q x
  neg : ∀ p ∈ B, ∀ q ∈ B, p 0 < q 0 → ∀ x ∈ A, s * signedArea p q x < 0

/-- Between two points of one part there is a point of the other. -/
private def Alternating (A B : Finset ℝ²) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a 0 < b 0 → ∃ e ∈ B, a 0 < e 0 ∧ e 0 < b 0

/-- For `s = 1` a cup, for `s = -1` a cap. -/
private def IsTurning (s : ℝ) (C : Finset ℝ²) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, p 0 < q 0 → q 0 < r 0 → 0 < s * signedArea p q r

private theorem isTurning_one {C : Finset ℝ²} : IsTurning 1 C ↔ IsCup C := by
  simp only [IsTurning, IsCup, one_mul, liesBelow_iff_signedArea]

private theorem isTurning_neg_one {C : Finset ℝ²} : IsTurning (-1) C ↔ IsCap C := by
  simp only [IsTurning, IsCap, neg_one_mul, liesAbove_iff_signedArea, Left.neg_pos_iff]

/-- Induction on Horton sets: for a given sign the two parts can be named such that the first one
lies deep below the second (sign `1`) or high above it (sign `-1`). -/
private theorem IsHorton.sign_induction (hs : s = 1 ∨ s = -1) {motive : Finset ℝ² → Prop}
    (h1 : ∀ H, #H ≤ 1 → motive H)
    (h2 : ∀ A B H, (∀ p, p ∈ H ↔ p ∈ A ∨ p ∈ B) → IsHorton H → IsHorton A → IsHorton B →
      Separated s A B → Alternating A B → motive A → motive B → motive H) (h : IsHorton H) :
    motive H := by
  classical
  induction h with
  | of_card_le_one h => exact h1 _ h
  | @of_parts H h he ho h3 h4 h5 =>
    have hH := IsHorton.of_parts h he ho h3
    have hmem (p) : p ∈ H ↔ p ∈ evenPoints H ∨ p ∈ oddPoints H := by
      rw [← mem_union, evenPoints_union_oddPoints]
    have hinj := hH.isGeneric.injOn
    have a1 : Alternating (evenPoints H) (oddPoints H) := fun a ha b hb hab => by
      rw [mem_evenPoints, ← Nat.not_even_iff_odd] at ha hb
      obtain ⟨e, he, h6, h7, h8⟩ := exists_between_of_parity hinj ha.1 hb.1 hab
        (iff_of_false ha.2 hb.2)
      exact ⟨e, mem_oddPoints.2 ⟨he, h8.2 ha.2⟩, h6, h7⟩
    have a2 : Alternating (oddPoints H) (evenPoints H) := fun a ha b hb hab => by
      rw [mem_oddPoints] at ha hb
      obtain ⟨e, he, h6, h7, h8⟩ := exists_between_of_parity hinj ha.1 hb.1 hab
        (iff_of_true ha.2 hb.2)
      exact ⟨e, mem_evenPoints.2 ⟨he, Nat.not_even_iff_odd.1 fun h => h8.1 h ha.2⟩, h6, h7⟩
    have key {U L : Finset ℝ²} (hUL : HighAbove U L) : Separated 1 L U ∧ Separated (-1) U L := by
      refine ⟨⟨fun p hp q hq hpq x hx => ?_, fun p hp q hq hpq x hx => ?_⟩,
        ⟨fun p hp q hq hpq x hx => ?_, fun p hp q hq hpq x hx => ?_⟩⟩
      · linarith [hUL.signedArea_pos p hp q hq hpq x hx]
      · linarith [hUL.signedArea_neg p hp q hq hpq x hx]
      · linarith [hUL.signedArea_neg p hp q hq hpq x hx]
      · linarith [hUL.signedArea_pos p hp q hq hpq x hx]
    rcases h3 with h3 | h3 <;> rcases hs with rfl | rfl
    · exact h2 _ _ H hmem hH he ho (key h3).1 a1 h4 h5
    · exact h2 _ _ H (fun p => (hmem p).trans or_comm) hH ho he (key h3).2 a2 h5 h4
    · exact h2 _ _ H (fun p => (hmem p).trans or_comm) hH ho he (key h3).1 a2 h5 h4
    · exact h2 _ _ H hmem hH he ho (key h3).2 a1 h4 h5

/-- Two points in the order of their first coordinates. -/
private theorem exists_lt_of_two_le {C : Finset ℝ²} (hC : Set.InjOn (fun p : ℝ² => p 0) C)
    (h : 2 ≤ #C) : ∃ a ∈ C, ∃ b ∈ C, a 0 < b 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
  have h0 : a 0 ≠ b 0 := fun h => hab (hC ha hb h)
  rcases h0.lt_or_gt with h1 | h1
  exacts [⟨a, ha, b, hb, h1⟩, ⟨b, hb, a, ha, h1⟩]

/-- Three points in the order of their first coordinates. -/
private theorem exists_lt_lt_of_three_le {C : Finset ℝ²} (hC : Set.InjOn (fun p : ℝ² => p 0) C)
    (h : 3 ≤ #C) : ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a 0 < b 0 ∧ b 0 < c 0 := by
  classical
  have hne : C.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, hmin⟩ := C.exists_min_image (fun p => p 0) hne
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun p => p 0) hne
  obtain ⟨b, hb⟩ : ((C.erase a).erase c).Nonempty := card_pos.1 (by
    have h1 := pred_card_le_card_erase (s := C.erase a) (a := c)
    rw [card_erase_of_mem ha] at h1
    omega)
  obtain ⟨hbc, hb⟩ := mem_erase.1 hb
  obtain ⟨hba, hb⟩ := mem_erase.1 hb
  exact ⟨a, ha, b, hb, c, hc, lt_of_le_of_ne (hmin b hb) fun h => hba (hC ha hb h).symm,
    lt_of_le_of_ne (hmax b hb) fun h => hbc (hC hb hc h)⟩

/-- Horton sets are `4`-closed, for both signs. -/
private theorem IsHorton.exists_closing (h : IsHorton H) (hs : s = 1 ∨ s = -1) :
    ∀ C ⊆ H, #C = 4 → IsTurning s C →
      ∃ q ∈ H, ∃ a ∈ C, ∃ b ∈ C, a 0 < q 0 ∧ q 0 < b 0 ∧ s * signedArea a q b < 0 := by
  classical
  refine h.sign_induction (motive := fun H => ∀ C ⊆ H, #C = 4 → IsTurning s C →
      ∃ q ∈ H, ∃ a ∈ C, ∃ b ∈ C, a 0 < q 0 ∧ q 0 < b 0 ∧ s * signedArea a q b < 0) hs
    (fun H hH C hC hC4 => ?_)
    fun A B H hmem hH _ _ hAB halt hA hB C hC hC4 ht => ?_
  · have := card_le_card hC
    omega
  have hinj : Set.InjOn (fun p : ℝ² => p 0) C := hH.isGeneric.injOn.mono (coe_subset.2 hC)
  rcases (C ∩ A).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · obtain ⟨q, hq, h1⟩ := hB C (fun p hp => ((hmem p).1 (hC hp)).resolve_left fun hpA =>
      notMem_empty p (h0 ▸ mem_inter.2 ⟨hp, hpA⟩)) hC4 ht
    exact ⟨q, (hmem q).2 (Or.inr hq), h1⟩
  obtain ⟨hxC, hxA⟩ := mem_inter.1 hx
  -- at most two points of the second part
  have h1 : #(C ∩ B) ≤ 2 := by
    by_contra! h1
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := exists_lt_lt_of_three_le
      (hinj.mono (coe_subset.2 inter_subset_left)) h1
    obtain ⟨haC, haB⟩ := mem_inter.1 ha
    obtain ⟨hbC, hbB⟩ := mem_inter.1 hb
    obtain ⟨hcC, hcB⟩ := mem_inter.1 hc
    have e1 := hAB.neg a haB b hbB hab x hxA
    have e2 := hAB.neg b hbB c hcB hbc x hxA
    rcases lt_trichotomy (x 0) (b 0) with h2 | h2 | h2
    · have := ht x hxC b hbC c hcC h2 hbc
      rw [← signedArea_rotate] at this
      exact this.not_gt e2
    · obtain rfl : x = b := hinj hxC hbC h2
      simp at e1
    · exact (ht a haC b hbC x hxC hab h2).not_gt e1
  have h2 : C = C ∩ A ∪ C ∩ B := by
    ext p
    simp only [mem_union, mem_inter, ← and_or_left]
    exact ⟨fun hp => ⟨hp, (hmem p).1 (hC hp)⟩, fun hp => hp.1⟩
  have h3 := card_union_le (C ∩ A) (C ∩ B)
  rw [← h2, hC4] at h3
  obtain ⟨a, ha, b, hb, hab⟩ := exists_lt_of_two_le
    (hinj.mono (coe_subset.2 inter_subset_left)) (by omega : 2 ≤ #(C ∩ A))
  obtain ⟨haC, haA⟩ := mem_inter.1 ha
  obtain ⟨hbC, hbA⟩ := mem_inter.1 hb
  obtain ⟨e, he, hae, heb⟩ := halt a haA b hbA hab
  refine ⟨e, (hmem e).2 (Or.inr he), a, haC, b, hbC, hae, heb, ?_⟩
  have := hAB.pos a haA b hbA hab e he
  rw [signedArea_swap_right]
  linarith

/-- The point of the segment from `a` to `b` over the first coordinate of `q`. -/
private theorem exists_mem_segment {a b q : ℝ²} (haq : a 0 < q 0) (hqb : q 0 < b 0) :
    ∃ w ∈ segment ℝ a b, w 0 = q 0 ∧
      (b 0 - a 0) * (w 1 - q 1) = signedArea a q b := by
  have hab : 0 < b 0 - a 0 := by linarith
  refine ⟨(1 - (q 0 - a 0) / (b 0 - a 0)) • a + ((q 0 - a 0) / (b 0 - a 0)) • b,
    ⟨_, _, ?_, div_nonneg (by linarith) hab.le, by ring, rfl⟩, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hab]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, signedArea]
    field_simp
    ring

/-- **Horton sets are `4`-closed from above.** J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 3.2.4. -/
theorem IsHorton.isClosedFromAbove (h : IsHorton H) : IsClosedFromAbove 4 H := by
  intro C hC hC4 hc
  obtain ⟨q, hq, a, ha, b, hb, haq, hqb, h1⟩ :=
    h.exists_closing (Or.inl rfl) C hC hC4 (isTurning_one.2 hc)
  obtain ⟨w, hw, hw0, hw1⟩ := exists_mem_segment haq hqb
  refine ⟨q, hq, w, segment_subset_convexHull ha hb hw, hw0, ?_⟩
  rw [one_mul, ← hw1] at h1
  have := (pos_iff_neg_of_mul_neg h1).1 (by linarith)
  linarith

/-- **Horton sets are `4`-closed from below.** J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 3.2.4. -/
theorem IsHorton.isClosedFromBelow (h : IsHorton H) : IsClosedFromBelow 4 H := by
  intro C hC hC4 hc
  obtain ⟨q, hq, a, ha, b, hb, haq, hqb, h1⟩ :=
    h.exists_closing (Or.inr rfl) C hC hC4 (isTurning_neg_one.2 hc)
  obtain ⟨w, hw, hw0, hw1⟩ := exists_mem_segment haq hqb
  refine ⟨q, hq, w, segment_subset_convexHull ha hb hw, hw0, ?_⟩
  rw [neg_one_mul, neg_lt_zero, ← hw1] at h1
  have := (mul_pos_iff_of_pos_left (by linarith)).1 h1
  linarith

/-! ### Holes -/

/-- A point of a triangle, for both orientations. -/
private theorem mem_convexHull_of_mul (hs : s = 1 ∨ s = -1) {a b c x : ℝ²}
    (h : 0 < s * signedArea a b c) (h1 : 0 < s * signedArea a b x) (h2 : 0 < s * signedArea b c x)
    (h3 : 0 < s * signedArea c a x) : x ∈ convexHull ℝ {a, b, c} := by
  rcases hs with rfl | rfl
  · rw [one_mul] at h h1 h2 h3
    exact mem_convexHull_of_signedArea h h1.le h2.le h3.le
  · rw [neg_one_mul, ← KSets.signedArea_swap] at h h1 h2 h3
    rw [Set.insert_comm]
    exact mem_convexHull_of_signedArea h h1.le h3.le h2.le

/-- A hole with seven points that meets both parts of a Horton set has at most three points in the
first part. -/
private theorem card_inter_le_three [DecidableEq ℝ²] {A B : Finset ℝ²} (hs : s = 1 ∨ s = -1)
    (hmem : ∀ p, p ∈ H ↔ p ∈ A ∨ p ∈ B) (hH : IsGeneric H) (hA : IsHorton A)
    (hAB : Separated s A B) (hY : IsHole (H : Set ℝ²) Y) (hYB : (Y ∩ B).Nonempty) :
    #(Y ∩ A) ≤ 3 := by
  obtain ⟨u, hu⟩ := hYB
  obtain ⟨huY, huB⟩ := mem_inter.1 hu
  -- the points in the first part form a cup or a cap
  have ht : IsTurning s (Y ∩ A) := by
    intro a ha b hb c hc hab hbc
    obtain ⟨haY, haA⟩ := mem_inter.1 ha
    obtain ⟨hbY, hbA⟩ := mem_inter.1 hb
    obtain ⟨hcY, hcA⟩ := mem_inter.1 hc
    by_contra! h0
    have h1 : 0 < s * signedArea a c b := by
      rw [signedArea_swap_right]
      have h2 : s * signedArea a b c ≠ 0 := by
        refine mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) fun h2 => ?_
        rcases hH.below_or_above a ((hmem a).2 (Or.inl haA)) b ((hmem b).2 (Or.inl hbA)) c
          ((hmem c).2 (Or.inl hcA)) hab hbc with h3 | h3
        · exact (liesBelow_iff_signedArea.1 h3).ne' h2
        · exact (liesAbove_iff_signedArea.1 h3).ne h2
      have := lt_of_le_of_ne h0 h2
      linarith
    have h3 := hAB.pos a haA b hbA hab u huB
    have h4 := hAB.pos b hbA c hcA hbc u huB
    have h5 := hAB.pos a haA c hcA (hab.trans hbc) u huB
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hY.convexIndependent b hbY
      (convexHull_mono ?_ (mem_convexHull_of_mul hs h5 h1 ?_ ?_))
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨⟨haY, fun h => hab.ne (by rw [Set.mem_singleton_iff.1 h])⟩,
        ⟨hcY, fun h => hbc.ne' (by rw [Set.mem_singleton_iff.1 h])⟩, ⟨huY, fun h => ?_⟩⟩
      rw [Set.mem_singleton_iff.1 h] at h3
      simp at h3
    · rwa [signedArea_rotate]
    · rwa [← signedArea_rotate]
  by_contra! h1
  obtain ⟨C, hC, hC4⟩ := exists_subset_card_eq (show 4 ≤ #(Y ∩ A) from h1)
  obtain ⟨q, hq, a, ha, b, hb, haq, hqb, h2⟩ := hA.exists_closing hs C (hC.trans inter_subset_right)
    hC4 fun p hp q hq r hr => ht p (hC hp) q (hC hq) r (hC hr)
  obtain ⟨haY, haA⟩ := mem_inter.1 (hC ha)
  obtain ⟨hbY, hbA⟩ := mem_inter.1 (hC hb)
  have h3 := hAB.pos a haA b hbA (haq.trans hqb) u huB
  have h4 := hAB.pos a haA q hq haq u huB
  have h5 := hAB.pos q hq b hbA hqb u huB
  have hqY : q ∈ Y := by
    refine hY.convexHull_inter.subset ⟨convexHull_mono ?_ (mem_convexHull_of_mul hs h3 ?_ ?_ ?_),
      (hmem q).2 (Or.inl hq)⟩
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨haY, hbY, huY⟩
    · rw [signedArea_swap_right]
      linarith
    · rwa [signedArea_rotate]
    · rwa [← signedArea_rotate]
  exact (ht a (hC ha) q (mem_inter.2 ⟨hqY, hq⟩) b (hC hb) haq hqb).not_gt h2

/-- **Horton sets have no holes with seven or more points.** J. Matoušek, *Lectures on Discrete
Geometry*, Proposition 3.2.5. -/
theorem IsHorton.not_isHole (h : IsHorton H) (hY : 7 ≤ #Y) : ¬ IsHole (H : Set ℝ²) Y := by
  classical
  intro hole
  obtain ⟨Z, hZY, hZ⟩ := exists_subset_card_eq hY
  have hole := hole.mono (coe_subset.2 hZY)
  clear hZY hY
  revert Z
  refine h.sign_induction (s := 1) (motive := fun H => ∀ Z : Finset ℝ², #Z = 7 →
    ¬ IsHole (H : Set ℝ²) Z) (Or.inl rfl) (fun H hH Z hZ hole => ?_)
    fun A B H hmem hH hA hB hAB _ ihA ihB Z hZ hole => ?_
  · have := card_le_card (coe_subset.1 hole.subset)
    omega
  have hAB' : Separated (-1) B A :=
    ⟨fun p hp q hq hpq x hx => by linarith [hAB.neg p hp q hq hpq x hx],
      fun p hp q hq hpq x hx => by linarith [hAB.pos p hp q hq hpq x hx]⟩
  have hsub : ∀ p ∈ Z, p ∈ A ∨ p ∈ B := fun p hp => (hmem p).1 (hole.subset hp)
  rcases (Z ∩ A).eq_empty_or_nonempty with h0 | h0
  · refine ihB Z hZ (hole.of_subset (fun p hp => (hmem p).2 (Or.inr hp)) fun p hp =>
      (hsub p hp).resolve_left fun h => notMem_empty p (h0 ▸ mem_inter.2 ⟨hp, h⟩))
  rcases (Z ∩ B).eq_empty_or_nonempty with h1 | h1
  · refine ihA Z hZ (hole.of_subset (fun p hp => (hmem p).2 (Or.inl hp)) fun p hp =>
      (hsub p hp).resolve_right fun h => notMem_empty p (h1 ▸ mem_inter.2 ⟨hp, h⟩))
  have h2 := card_inter_le_three (Or.inl rfl) hmem hH.isGeneric hA hAB hole h1
  have h3 := card_inter_le_three (Or.inr rfl) (fun p => (hmem p).trans or_comm) hH.isGeneric hB
    hAB' hole h0
  have h4 : Z = Z ∩ A ∪ Z ∩ B := by
    ext p
    simp only [mem_union, mem_inter, ← and_or_left]
    exact ⟨fun hp => ⟨hp, hsub p hp⟩, fun hp => hp.1⟩
  have h5 := card_union_le (Z ∩ A) (Z ∩ B)
  rw [← h4] at h5
  omega

/-- **The seven-hole theorem** (J. D. Horton, *Sets with no empty convex 7-gons*, 1983). For every
`n` there are `n` points in the plane, with different first coordinates and no three on a line,
that have no hole with seven or more points. J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 3.2.2. -/
theorem exists_card_eq_forall_not_isHole (n : ℕ) : ∃ X : Finset ℝ², #X = n ∧
    Set.InjOn (fun p : ℝ² => p 0) X ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
        ∀ Y : Finset ℝ², 7 ≤ #Y → ¬ IsHole (X : Set ℝ²) Y := by
  obtain ⟨X, hX, h⟩ := exists_isHorton_card_eq n
  exact ⟨X, hX, h.isGeneric.injOn, fun x hx y hy z hz => h.isGeneric.not_collinear hx hy hz,
    fun Y hY => h.not_isHole hY⟩

end TopComb.ConvexPosition
