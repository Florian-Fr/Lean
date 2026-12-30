module

public import TopComb.PosetSorting.CrossProductPositions

/-!
# Support of the two-gap distribution

For three points on a chain, the possible pairs of gaps satisfy six inequalities.
The lower bounds come from the three closed intervals. The upper bounds come from
the sizes of principal ideals and filters at their endpoints. For arbitrary points
and positive gaps, one can first add two comparisons to the order.

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the number of linear
  extensions*, arXiv:2306.09240, Theorem 4.2 and Corollary 4.3.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X} {k l : ℤ}

/-- The lower and upper bounds on the gap from `x` to `y` in Theorem 4.2. -/
def GapBounds (r : X → X → Prop) (x y : X) (k : ℤ) : Prop :=
  (intervalSize r x y : ℤ) ≤ k + 1 ∧
    k + position r x + position (swap r) y ≤ (Fintype.card X : ℤ) + 1

theorem gapBounds_of_extension {s : X → X → Prop} (hs : s ∈ linearExtensions r)
    (h : r x y) : GapBounds r x y ((position s y : ℤ) - position s x) := by
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have hi := intervalSize_mono hsub x y
  have hi' := intervalSize_linear (hsub x y h)
  have hx := position_mono_rel hsub x
  have hy := position_mono_rel (r := swap r) (s := swap s) (fun _ _ h => hsub _ _ h) y
  have hsum := position_add_swap s y
  unfold GapBounds
  omega

variable [IsPartialOrder X r]

namespace GapBounds

private theorem three_marks (hxy : r x y) (hyz : r y z) (hne : x ≠ y) (hne' : y ≠ z)
    (a b c : ℕ)
    (ha : position r x ≤ a ∧ a + position (swap r) x ≤ Fintype.card X + 1)
    (hb : position r y ≤ b ∧ b + position (swap r) y ≤ Fintype.card X + 1)
    (hc : position r z ≤ c ∧ c + position (swap r) z ≤ Fintype.card X + 1)
    (hab : intervalSize r x y + a ≤ b + 1)
    (hbc : intervalSize r y z + b ≤ c + 1)
    (hac : intervalSize r x z + a ≤ c + 1) :
    ∃ s ∈ linearExtensions r, position s x = a ∧ position s y = b ∧ position s z = c := by
  classical
  have hxz := trans_of r hxy hyz
  have hyx : ¬ r y x := fun h => hne (antisymm_of r hxy h)
  have hzy : ¬ r z y := fun h => hne' (antisymm_of r hyz h)
  have hzx : ¬ r z x := fun h => hyx (trans_of r hyz h)
  have hne'' : x ≠ z := by rintro rfl; exact hyx hyz
  let M : Finset X := {x, y, z}
  let f (v : X) := if v = x then a else if v = y then b else c
  have fx : f x = a := by simp [f]
  have fy : f y = b := by simp [f, hne.symm]
  have fz : f z = c := by simp [f, hne''.symm, hne'.symm]
  have hchain : ∀ i ∈ M, ∀ j ∈ M, r i j ∨ r j i := by
    simp [M, hxy, hyz, hxz, refl_of r]
  have h : ∃ s ∈ linearExtensions r, ∀ v ∈ M, position s v = f v := by
    rw [exists_linearExtension_positions_iff r M hchain f]
    constructor
    · simp only [M, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, fx, fy, fz]
      exact ⟨ha, hb, hc⟩
    · simp [M, hxy, hyz, hxz, hyx, hzy, hzx, fx, fy, fz, intervalSize_self, hab, hbc, hac,
        add_comm 1]
  obtain ⟨s, hs, he⟩ := h
  exact ⟨s, hs, (he x (by simp [M])).trans fx, (he y (by simp [M])).trans fy,
    (he z (by simp [M])).trans fz⟩

private theorem anchor (h₁ : GapBounds r x y k) (h₂ : GapBounds r y z l)
    (h₃ : GapBounds r x z (k + l)) :
    ∃ a : ℤ, position r x ≤ a ∧ a + position (swap r) x ≤ (Fintype.card X : ℤ) + 1 ∧
      position r y ≤ a + k ∧ a + k + position (swap r) y ≤ (Fintype.card X : ℤ) + 1 ∧
      position r z ≤ a + k + l ∧ a + k + l + position (swap r) z ≤ (Fintype.card X : ℤ) + 1 := by
  have hx := position_add_swap_le r x
  have hy := position_add_swap_le r y
  have hz := position_add_swap_le r z
  have hxy := position_add_swap_le_interval r x y
  have hyz := position_add_swap_le_interval r y z
  have hxz := position_add_swap_le_interval r x z
  unfold GapBounds at *
  refine ⟨max (position r x : ℤ) (max (position r y - k) (position r z - k - l)), ?_⟩
  omega

end GapBounds

/-- Theorem 4.2. The support for a marked chain is cut out by the bounds on the two
individual gaps and on their sum. -/
theorem signedGapCount_pos_iff (hxy : r x y) (hyz : r y z) (hne : x ≠ y) (hne' : y ≠ z)
    (k l : ℤ) :
    0 < signedGapCount r x y z k l ↔
      GapBounds r x y k ∧ GapBounds r y z l ∧ GapBounds r x z (k + l) := by
  rw [signedGapCount, card_pos]
  constructor
  · rintro ⟨s, hs₀⟩
    obtain ⟨hs, rfl, rfl⟩ := mem_filter.1 hs₀
    refine ⟨gapBounds_of_extension hs hxy, gapBounds_of_extension hs hyz, ?_⟩
    rw [show (position s y : ℤ) - position s x + (position s z - position s y) =
      (position s z : ℤ) - position s x by omega]
    exact gapBounds_of_extension hs (trans_of r hxy hyz)
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨a, h⟩ := GapBounds.anchor h₁ h₂ h₃
    unfold GapBounds at h₁ h₂ h₃
    obtain ⟨s, hs, hx, hy, hz⟩ := GapBounds.three_marks hxy hyz hne hne' a.toNat
      (a + k).toNat (a + k + l).toNat (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact ⟨s, mem_filter.2 ⟨hs, by omega⟩⟩

/-- The order obtained by forcing the three marks to form a chain. -/
def chainOrder (r : X → X → Prop) (x y z : X) : X → X → Prop :=
  addPair (addPair r x y) y z

omit [Fintype X] in
theorem chainOrder_spec (ha : ¬ r y x ∧ ¬ r z y ∧ ¬ r z x) :
    IsPartialOrder X (chainOrder r x y z) ∧ chainOrder r x y z x y ∧
      chainOrder r x y z y z ∧ x ≠ y ∧ y ≠ z := by
  have := isPartialOrder_addPair ha.1
  have h : ¬ addPair r x y z y := by
    rintro (h | h)
    · exact ha.2.1 h
    · exact ha.2.2 h.1
  exact ⟨isPartialOrder_addPair h, .inl addPair_self, addPair_self,
    fun e => ha.1 (e ▸ refl_of r _), fun e => ha.2.1 (e ▸ refl_of r _)⟩

private theorem before_of_position {s : X → X → Prop} [IsLinearOrder X s]
    (h : position s x < position s y) : s x y ∧ ¬ s y x := by
  have hn : ¬ s y x := by
    intro hyx
    have hne : y ≠ x := by rintro rfl; exact lt_irrefl _ h
    have := position_add_one_le hyx hne
    omega
  exact ⟨(total_of s _ _).resolve_right hn, hn⟩

/-- Adding the two comparisons leaves the positive part of the gap table unchanged. -/
theorem signedGapCount_chainOrder (h : ¬ r y x) (z : X) (hk : 0 < k) (hl : 0 < l) :
    signedGapCount (chainOrder r x y z) x y z k l = signedGapCount r x y z k l := by
  classical
  have := isPartialOrder_addPair h
  unfold signedGapCount chainOrder
  rw [linearExtensions_addPair, linearExtensions_addPair]
  congr 1
  ext s
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1.1.1, h.2⟩
  · rintro ⟨hs, hg⟩
    have := (mem_linearExtensions.1 hs).1
    have hxy : position s x < position s y := by omega
    have hyz : position s y < position s z := by omega
    exact ⟨⟨⟨hs, (before_of_position hxy).1⟩, (before_of_position hyz).1⟩, hg⟩

/-- The support test for arbitrary triples. The three exclusions test that the two
comparisons can be imposed, before testing the six bounds in the resulting order. -/
theorem signedGapCount_pos_iff_unrestricted (r : X → X → Prop) [IsPartialOrder X r]
    (x y z : X) (hk : 0 < k) (hl : 0 < l) :
    0 < signedGapCount r x y z k l ↔ (¬ r y x ∧ ¬ r z y ∧ ¬ r z x) ∧
      GapBounds (chainOrder r x y z) x y k ∧ GapBounds (chainOrder r x y z) y z l ∧
      GapBounds (chainOrder r x y z) x z (k + l) := by
  by_cases h : ¬ r y x ∧ ¬ r z y ∧ ¬ r z x
  · obtain ⟨hpo, hxy, hyz, hne, hne'⟩ := chainOrder_spec h
    rw [← signedGapCount_chainOrder h.1 z hk hl, signedGapCount_pos_iff hxy hyz hne hne']
    exact (and_iff_right h).symm
  · rw [iff_false_intro h, false_and, iff_false]
    intro hpos
    obtain ⟨s, hs⟩ := card_pos.1 hpos
    obtain ⟨hs, hg⟩ := mem_filter.1 hs
    obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
    have hxy : position s x < position s y := by omega
    have hyz : position s y < position s z := by omega
    exact h ⟨fun h => (before_of_position hxy).2 (hsub _ _ h),
      fun h => (before_of_position hyz).2 (hsub _ _ h),
      fun h => (before_of_position (hxy.trans hyz)).2 (hsub _ _ h)⟩

/-- Corollary 4.3. A zero on the off-diagonal of an adjacent minor forces a zero
on its diagonal. -/
theorem signedGapCount_mul_eq_zero (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l)
    (h : signedGapCount r x y z (k + 1) l * signedGapCount r x y z k (l + 1) = 0) :
    signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1) = 0 := by
  by_contra hne
  rw [mul_eq_zero, not_or] at hne
  have hk' : 0 < k + 1 := by omega
  have hl' : 0 < l + 1 := by omega
  have h₁ := (signedGapCount_pos_iff_unrestricted r x y z hk hl).1 (Nat.pos_of_ne_zero hne.1)
  have h₂ := (signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 (Nat.pos_of_ne_zero hne.2)
  apply (Nat.ne_of_gt (Nat.mul_pos _ _)) h
  · rw [signedGapCount_pos_iff_unrestricted r x y z hk' hl]
    refine ⟨h₁.1, h₂.2.1, h₁.2.2.1, ?_⟩
    unfold GapBounds at *
    omega
  · rw [signedGapCount_pos_iff_unrestricted r x y z hk hl']
    refine ⟨h₁.1, h₁.2.1, h₂.2.2.1, ?_⟩
    unfold GapBounds at *
    omega

end TopComb.PosetSorting
