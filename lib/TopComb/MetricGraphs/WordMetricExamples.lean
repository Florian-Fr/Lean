module

public import Mathlib.Data.ZMod.ValMinAbs
public import TopComb.QuasiIsometries.Growth

/-!
# Word metrics of `ℤ`, `ℤ / m` and `ℤ²`

`wordLength_eq_of_forall` is a criterion for a formula for the word length: a function `N` with
`N 1 = 0` that grows at most by `1` for each generator, and that can be decreased by a generator at
each element different from `1`, is the word length.

* `ℤ` with the generator `1`: `wordLength_int`, the absolute value;
* `ℤ / m` with the generator `1`: `wordLength_zmod`, the minimum of `k` and `m - k`;
* `ℤ²` with the generators `(1, 0)`, `(0, 1)`: `wordLength_square`, the sum `|a| + |b|`;
* `ℤ²` with the generators `(1, 0)`, `(0, 1)`, `(1, 1)`: `wordLength_triangle`, the maximum of
  `|a|`, `|b|` and `|a - b|`.

The balls of radius `5` have `11`, `min m 11`, `61` and `91` elements (`wordGrowth_int_five`,
`wordGrowth_zmod_five`, `wordGrowth_square_five`, `wordGrowth_triangle_five`).

The groups are written multiplicatively as `Multiplicative ℤ` etc., as in the definition of the word
length.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.22.
-/

@[expose] public section

open Set Group Multiplicative TopComb.QuasiIsometries
open scoped Pointwise

namespace TopComb.MetricGraphs

/-! ### A criterion for the word length -/

section Criterion

variable {G : Type*} [Group G] {S : Set G} {N : G → ℕ}

private theorem mem_symmUnit_pow (h2 : ∀ g, g ≠ 1 → ∃ h, (h⁻¹ * g ∈ S ∨ g⁻¹ * h ∈ S) ∧ N h < N g)
    (g : G) : g ∈ symmUnit S ^ N g := by
  induction hn : N g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases hg : g = 1
    · subst hg
      exact one_mem_pow (one_mem_symmUnit S)
    · obtain ⟨h, hS, hlt⟩ := h2 g hg
      have h3 : g ∈ symmUnit S ^ (N h + 1) := by
        rw [pow_succ]
        refine ⟨h, ih _ (hn ▸ hlt) h rfl, h⁻¹ * g, ?_, by simp⟩
        exact mem_symmUnit_iff.2 (hS.imp_right fun hS => .inl (by simpa using hS))
      exact symmUnit_pow_mono (hn ▸ hlt) h3

/-- **A criterion for generators**: every element different from `1` can be changed by a generator
such that the value of `N` becomes smaller. -/
theorem closure_eq_top_of_forall (h2 : ∀ g, g ≠ 1 → ∃ h, (h⁻¹ * g ∈ S ∨ g⁻¹ * h ∈ S) ∧ N h < N g) :
    Subgroup.closure S = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have h3 : g ∈ Submonoid.closure (symmUnit S) :=
    let ⟨_, hw, _⟩ := Monoid.mem_pow_iff_exists_isWordOver.1 (mem_symmUnit_pow h2 g)
    hw.mem_closure
  rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure] at h3

/-- **A criterion for the word length**: `N` vanishes at `1`, it grows at most by `1` if an element
is multiplied by a generator or its inverse, and every element different from `1` can be changed by
a generator such that the value of `N` becomes smaller. -/
theorem wordLength_eq_of_forall (h0 : N 1 = 0)
    (h1 : ∀ g, ∀ s ∈ S, N (g * s) ≤ N g + 1 ∧ N (g * s⁻¹) ≤ N g + 1)
    (h2 : ∀ g, g ≠ 1 → ∃ h, (h⁻¹ * g ∈ S ∨ g⁻¹ * h ∈ S) ∧ N h < N g) (g : G) :
    wordLength S g = N g := by
  refine le_antisymm (wordLength_le_of_mem_symmUnit_pow (mem_symmUnit_pow h2 g)) ?_
  have key (n : ℕ) : ∀ g ∈ symmUnit S ^ n, N g ≤ n := by
    induction n with
    | zero =>
      intro g hg
      rw [pow_zero, Set.mem_one] at hg
      rw [hg, h0]
    | succ n ih =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨h, hh, s, hs, rfl⟩ := hg
      have h3 := ih h hh
      rcases mem_symmUnit_iff.1 hs with hs | hs | rfl
      · exact ((h1 h s hs).1).trans (Nat.succ_le_succ h3)
      · have h4 := (h1 h _ hs).2
        rw [inv_inv] at h4
        exact h4.trans (Nat.succ_le_succ h3)
      · simpa using h3.trans n.le_succ
  exact key _ g (mem_symmUnit_pow_wordLength (closure_eq_top_of_forall h2) g)

end Criterion

/-! ### The integers -/

private theorem exists_int (g : Multiplicative ℤ) (hg : g ≠ 1) :
    ∃ h : Multiplicative ℤ, (h⁻¹ * g ∈ ({ofAdd 1} : Set (Multiplicative ℤ)) ∨
      g⁻¹ * h ∈ ({ofAdd 1} : Set (Multiplicative ℤ))) ∧ h.toAdd.natAbs < g.toAdd.natAbs := by
  have hg' : g.toAdd ≠ 0 := fun h => hg (toAdd.injective h)
  rcases lt_or_gt_of_ne hg' with h | h
  · refine ⟨ofAdd (g.toAdd + 1), .inr (toAdd.injective ?_), ?_⟩
    · simp
    · rw [toAdd_ofAdd]
      omega
  · refine ⟨ofAdd (g.toAdd - 1), .inl (toAdd.injective ?_), ?_⟩
    · simp
    · rw [toAdd_ofAdd]
      omega

theorem closure_int : Subgroup.closure ({ofAdd 1} : Set (Multiplicative ℤ)) = ⊤ :=
  closure_eq_top_of_forall exists_int

/-- **The word length in `ℤ`** for the generator `1` is the absolute value. -/
theorem wordLength_int (g : Multiplicative ℤ) :
    wordLength {ofAdd (1 : ℤ)} g = g.toAdd.natAbs := by
  refine wordLength_eq_of_forall (N := fun g => g.toAdd.natAbs) rfl ?_ exists_int g
  rintro g _ rfl
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

/-- The ball of radius `5` in `ℤ` has `11` elements. -/
theorem wordGrowth_int_five : wordGrowth ({ofAdd 1} : Set (Multiplicative ℤ)) 5 = 11 := by
  have h : {g : Multiplicative ℤ | wordLength {ofAdd (1 : ℤ)} g ≤ 5} =
      ofAdd '' (Finset.Icc (-5 : ℤ) 5) := by
    ext g
    simp only [wordLength_int, mem_ofPred_eq, Finset.coe_Icc, mem_image, mem_Icc]
    constructor
    · intro h
      exact ⟨g.toAdd, by omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [toAdd_ofAdd]
      omega
  rw [wordGrowth, h, ncard_image_of_injective _ ofAdd.injective, ncard_coe_finset]
  rfl

/-! ### The finite cyclic groups -/

section ZMod

variable {m : ℕ} [NeZero m]

private theorem natAbs_valMinAbs_cast_le (z : ℤ) : (z : ZMod m).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two m _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem exists_zmod (g : Multiplicative (ZMod m)) (hg : g ≠ 1) :
    ∃ h : Multiplicative (ZMod m), (h⁻¹ * g ∈ ({ofAdd 1} : Set (Multiplicative (ZMod m))) ∨
      g⁻¹ * h ∈ ({ofAdd 1} : Set (Multiplicative (ZMod m)))) ∧
        h.toAdd.valMinAbs.natAbs < g.toAdd.valMinAbs.natAbs := by
  have hg' : g.toAdd.valMinAbs ≠ 0 := fun h =>
    hg (toAdd.injective ((ZMod.valMinAbs_eq_zero _).1 h))
  rcases lt_or_gt_of_ne hg' with h | h
  · refine ⟨ofAdd (g.toAdd + 1), .inr (toAdd.injective ?_), ?_⟩
    · simp
    · have h1 := natAbs_valMinAbs_cast_le (m := m) (g.toAdd.valMinAbs + 1)
      rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one] at h1
      exact h1.trans_lt (by omega)
  · refine ⟨ofAdd (g.toAdd - 1), .inl (toAdd.injective ?_), ?_⟩
    · simp
    · have h1 := natAbs_valMinAbs_cast_le (m := m) (g.toAdd.valMinAbs - 1)
      rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one] at h1
      exact h1.trans_lt (by omega)

theorem closure_zmod : Subgroup.closure ({ofAdd 1} : Set (Multiplicative (ZMod m))) = ⊤ :=
  closure_eq_top_of_forall exists_zmod

private theorem wordLength_zmod_eq (g : Multiplicative (ZMod m)) :
    wordLength {ofAdd (1 : ZMod m)} g = g.toAdd.valMinAbs.natAbs := by
  refine wordLength_eq_of_forall (N := fun g => g.toAdd.valMinAbs.natAbs) ?_ ?_ exists_zmod g
  · simp
  · rintro g _ rfl
    have h1 := natAbs_valMinAbs_cast_le (m := m) (g.toAdd.valMinAbs + 1)
    have h2 := natAbs_valMinAbs_cast_le (m := m) (g.toAdd.valMinAbs - 1)
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one] at h1
    rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one] at h2
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, ← sub_eq_add_neg]
    omega

/-- **The word length in `ℤ / m`** for the generator `1`: the class of `k`, `0 ≤ k < m`, has the
length `min k (m - k)`. -/
theorem wordLength_zmod (g : Multiplicative (ZMod m)) :
    wordLength {ofAdd (1 : ZMod m)} g = min g.toAdd.val (m - g.toAdd.val) := by
  rw [wordLength_zmod_eq, ZMod.valMinAbs_natAbs_eq_min]

/-- The ball of radius `5` in `ℤ / m` has `min m 11` elements. -/
theorem wordGrowth_zmod_five :
    wordGrowth ({ofAdd 1} : Set (Multiplicative (ZMod m))) 5 = min m 11 := by
  have hm : 0 < m := NeZero.pos m
  have h : {g : Multiplicative (ZMod m) | wordLength {ofAdd (1 : ZMod m)} g ≤ 5} =
      (fun k : ℕ => ofAdd (k : ZMod m)) ''
        ((Finset.range m).filter fun k => min k (m - k) ≤ 5) := by
    ext g
    simp only [wordLength_zmod, mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · intro h
      exact ⟨g.toAdd.val, ⟨ZMod.val_lt _, h⟩, by simp⟩
    · rintro ⟨k, ⟨hk, h⟩, rfl⟩
      rwa [toAdd_ofAdd, ZMod.val_cast_of_lt hk]
  rw [wordGrowth, h, InjOn.ncard_image, ncard_coe_finset]
  · rcases le_or_gt m 11 with h11 | h11
    · rw [min_eq_left h11, Finset.filter_true_of_mem, Finset.card_range]
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    · have h3 : (Finset.range m).filter (fun k => min k (m - k) ≤ 5) =
          Finset.range 6 ∪ Finset.Ico (m - 5) m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [h3, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro k hk
        simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢
        omega
  · intro k hk k' hk' hkk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
    have h4 := congrArg ZMod.val (ofAdd.injective hkk)
    rwa [ZMod.val_cast_of_lt hk.1, ZMod.val_cast_of_lt hk'.1] at h4

end ZMod

/-! ### The square grid -/

/-- The generators `(1, 0)` and `(0, 1)` of `ℤ²`. -/
def squareGenerators : Set (Multiplicative (ℤ × ℤ)) := {ofAdd (1, 0), ofAdd (0, 1)}

/-- The generators `(1, 0)`, `(0, 1)` and `(1, 1)` of `ℤ²`. -/
def triangleGenerators : Set (Multiplicative (ℤ × ℤ)) :=
  {ofAdd (1, 0), ofAdd (0, 1), ofAdd (1, 1)}

private theorem exists_of_vector {S : Set (Multiplicative (ℤ × ℤ))} (g : Multiplicative (ℤ × ℤ))
    (v : ℤ × ℤ) (hv : ofAdd v ∈ S ∨ ofAdd (-v) ∈ S) {P : Multiplicative (ℤ × ℤ) → Prop}
    (hP : P (ofAdd (g.toAdd - v))) : ∃ h, (h⁻¹ * g ∈ S ∨ g⁻¹ * h ∈ S) ∧ P h := by
  refine ⟨_, hv.imp (fun h => ?_) (fun h => ?_), hP⟩
  · convert h using 1
    refine toAdd.injective ?_
    simp
  · convert h using 1
    refine toAdd.injective ?_
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    abel

private theorem exists_square (g : Multiplicative (ℤ × ℤ)) (hg : g ≠ 1) :
    ∃ h, (h⁻¹ * g ∈ squareGenerators ∨ g⁻¹ * h ∈ squareGenerators) ∧
      h.toAdd.1.natAbs + h.toAdd.2.natAbs < g.toAdd.1.natAbs + g.toAdd.2.natAbs := by
  have hg' : ¬ (g.toAdd.1 = 0 ∧ g.toAdd.2 = 0) := fun h => hg (toAdd.injective (Prod.ext h.1 h.2))
  have key (v : ℤ × ℤ) := exists_of_vector (S := squareGenerators) g v
    (P := fun h => h.toAdd.1.natAbs + h.toAdd.2.natAbs < g.toAdd.1.natAbs + g.toAdd.2.natAbs)
  simp only [toAdd_ofAdd, Prod.fst_sub, Prod.snd_sub] at key
  rcases lt_trichotomy g.toAdd.1 0 with h | h | h
  · exact key (-1, 0) (.inr (by simp [squareGenerators])) (by omega)
  · rcases lt_or_gt_of_ne fun h' => hg' ⟨h, h'⟩ with h' | h'
    · exact key (0, -1) (.inr (by simp [squareGenerators])) (by omega)
    · exact key (0, 1) (.inl (by simp [squareGenerators])) (by omega)
  · exact key (1, 0) (.inl (by simp [squareGenerators])) (by omega)

theorem closure_squareGenerators : Subgroup.closure squareGenerators = ⊤ :=
  closure_eq_top_of_forall exists_square

/-- **The word length in `ℤ²`** for the generators `(1, 0)` and `(0, 1)` is `|a| + |b|`. -/
theorem wordLength_square (g : Multiplicative (ℤ × ℤ)) :
    wordLength squareGenerators g = g.toAdd.1.natAbs + g.toAdd.2.natAbs := by
  refine wordLength_eq_of_forall (N := fun g => g.toAdd.1.natAbs + g.toAdd.2.natAbs) rfl ?_
    exists_square g
  rintro g s (rfl | rfl) <;>
  · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    omega

private theorem ncard_eq (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ p, P p → p.1.natAbs ≤ 5 ∧ p.2.natAbs ≤ 5) :
    {g : Multiplicative (ℤ × ℤ) | P g.toAdd}.ncard =
      ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter P).card := by
  have h : {g : Multiplicative (ℤ × ℤ) | P g.toAdd} =
      ofAdd '' ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter P) := by
    ext g
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro h
      have := hP _ h
      exact ⟨g.toAdd, ⟨by omega, h⟩, rfl⟩
    · rintro ⟨p, ⟨-, h⟩, rfl⟩
      exact h
  rw [h, ncard_image_of_injective _ ofAdd.injective, ncard_coe_finset]

/-- The ball of radius `5` in `ℤ²` for the generators `(1, 0)`, `(0, 1)` has `61` elements. -/
theorem wordGrowth_square_five : wordGrowth squareGenerators 5 = 61 := by
  simp only [wordGrowth, wordLength_square]
  rw [ncard_eq (fun p => p.1.natAbs + p.2.natAbs ≤ 5) fun p hp => by omega]
  decide

/-! ### The triangular grid -/

private theorem exists_triangle_generator (g : Multiplicative (ℤ × ℤ)) (hg : g ≠ 1) :
    ∃ h, (h⁻¹ * g ∈ triangleGenerators ∨ g⁻¹ * h ∈ triangleGenerators) ∧
      max (max h.toAdd.1.natAbs h.toAdd.2.natAbs) (h.toAdd.1 - h.toAdd.2).natAbs <
        max (max g.toAdd.1.natAbs g.toAdd.2.natAbs) (g.toAdd.1 - g.toAdd.2).natAbs := by
  have hg' : ¬ (g.toAdd.1 = 0 ∧ g.toAdd.2 = 0) := fun h => hg (toAdd.injective (Prod.ext h.1 h.2))
  have key (v : ℤ × ℤ) := exists_of_vector (S := triangleGenerators) g v
    (P := fun h => max (max h.toAdd.1.natAbs h.toAdd.2.natAbs) (h.toAdd.1 - h.toAdd.2).natAbs <
      max (max g.toAdd.1.natAbs g.toAdd.2.natAbs) (g.toAdd.1 - g.toAdd.2).natAbs)
  simp only [toAdd_ofAdd, Prod.fst_sub, Prod.snd_sub] at key
  rcases lt_trichotomy g.toAdd.1 0 with h | h | h <;>
  rcases lt_trichotomy g.toAdd.2 0 with h' | h' | h'
  · exact key (-1, -1) (.inr (by simp [triangleGenerators])) (by omega)
  · exact key (-1, 0) (.inr (by simp [triangleGenerators])) (by omega)
  · exact key (-1, 0) (.inr (by simp [triangleGenerators])) (by omega)
  · exact key (0, -1) (.inr (by simp [triangleGenerators])) (by omega)
  · exact absurd ⟨h, h'⟩ hg'
  · exact key (0, 1) (.inl (by simp [triangleGenerators])) (by omega)
  · exact key (1, 0) (.inl (by simp [triangleGenerators])) (by omega)
  · exact key (1, 0) (.inl (by simp [triangleGenerators])) (by omega)
  · exact key (1, 1) (.inl (by simp [triangleGenerators])) (by omega)

theorem closure_triangleGenerators : Subgroup.closure triangleGenerators = ⊤ :=
  closure_eq_top_of_forall exists_triangle_generator

/-- **The word length in `ℤ²`** for the generators `(1, 0)`, `(0, 1)` and `(1, 1)` is the maximum of
`|a|`, `|b|` and `|a - b|`. -/
theorem wordLength_triangle (g : Multiplicative (ℤ × ℤ)) :
    wordLength triangleGenerators g =
      max (max g.toAdd.1.natAbs g.toAdd.2.natAbs) (g.toAdd.1 - g.toAdd.2).natAbs := by
  refine wordLength_eq_of_forall (N := fun g =>
    max (max g.toAdd.1.natAbs g.toAdd.2.natAbs) (g.toAdd.1 - g.toAdd.2).natAbs) rfl ?_
    exists_triangle_generator g
  rintro g s (rfl | rfl | rfl) <;>
  · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    omega

/-- The ball of radius `5` in `ℤ²` for the generators `(1, 0)`, `(0, 1)`, `(1, 1)` has `91`
elements. -/
theorem wordGrowth_triangle_five : wordGrowth triangleGenerators 5 = 91 := by
  simp only [wordGrowth, wordLength_triangle]
  rw [ncard_eq (fun p => max (max p.1.natAbs p.2.natAbs) (p.1 - p.2).natAbs ≤ 5) fun p hp => by
    omega]
  decide

end TopComb.MetricGraphs
