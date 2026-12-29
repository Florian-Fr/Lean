module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Well-connected sets of strings

Let `X i`, for `i` in a finite set `ι`, be finite sets with `d i` elements. The elements of the
product `∀ i, X i` are called strings. A set `W` of strings is well-connected if for every `x ∈ W`
and every coordinate `i` there is a string in `W` that differs from `x` in the coordinate `i` and in
no other one. Every set of more than `∏ i, d i - ∏ i, (d i - 1)` strings has a nonempty
well-connected subset, and this bound is optimal. The subset can be chosen such that for every
`x ∈ W` and every `i` the number of these strings is odd.

For the proof, functions on the set of strings with values in a field are considered whose sum over
every line (all strings that agree with a given one outside of a coordinate `i`) is zero. The
support of such a function is well-connected. Let `y` be a string. A nonempty well-connected set
contains a string that differs from `y` in all coordinates: a string in the set with the least
number of coordinates in common with `y` has this property. So a function with line sums zero is
determined by its values on the strings `z` that differ from `y` in all coordinates. These values
are arbitrary: the product of the functions `δ_{z i} - δ_{y i}` is `1` in `z` and `0` in the other
strings of this kind. Hence the space of these functions has dimension `∏ i, (d i - 1)`, and it
contains a nonzero function that vanishes outside of a set `T` with more than
`∏ i, d i - ∏ i, (d i - 1)` elements. Over the field with two elements the support of this function
has the parity property.

The statements hold for all finite types `X i`, also for empty types and types with one element, and
for an empty set of coordinates. The subtractions of natural numbers are not truncated unless some
`X i` is empty.

## Main definitions

* `TopComb.WellConnected.IsWellConnected W`: the set `W` of strings is well-connected.
* `TopComb.WellConnected.HasOddNeighbors W`: every string in `W` has an odd number of neighbours in
  `W` in every coordinate.
* `TopComb.WellConnected.lineSum X K`: the linear map that assigns to a function on the set of
  strings its sums over all lines.

## Main results

* `TopComb.WellConnected.exists_subset_isWellConnected`: **large sets of strings have nonempty
  well-connected subsets**.
* `TopComb.WellConnected.exists_card_eq_forall_not_isWellConnected`: the bound is optimal.
* `TopComb.WellConnected.exists_subset_hasOddNeighbors`: **large sets of strings have nonempty
  subsets with odd numbers of neighbours**.
* `TopComb.WellConnected.exists_card_eq_forall_not_hasOddNeighbors`: the bound is optimal.
* `TopComb.WellConnected.finrank_ker_lineSum`, `TopComb.WellConnected.finrank_range_lineSum`: the
  nullity and the rank of the map of line sums.

## References

* P. Frankl, J. Pach, *On well-connected sets of strings*, arXiv:2102.10704.
-/

@[expose] public section

open Finset Function

namespace TopComb.WellConnected

variable {ι : Type*} {X : ι → Type*}

/-- A set `W` of strings is *well-connected* if for every `x ∈ W` and every coordinate `i` there is
`x' ∈ W` that differs from `x` in the coordinate `i` and in no other coordinate. The empty set is
well-connected. -/
def IsWellConnected (W : Finset (∀ i, X i)) : Prop :=
  ∀ x ∈ W, ∀ i, ∃ x' ∈ W, ∀ j, x' j ≠ x j ↔ j = i

/-- For every `x ∈ W` and every coordinate `i` the number of the strings `x' ∈ W` that differ from
`x` in the coordinate `i` and in no other coordinate is odd. -/
def HasOddNeighbors [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)]
    (W : Finset (∀ i, X i)) : Prop :=
  ∀ x ∈ W, ∀ i, Odd #{x' ∈ W | ∀ j, x' j ≠ x j ↔ j = i}

/-- A set of strings with odd numbers of neighbours is well-connected. -/
theorem HasOddNeighbors.isWellConnected [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)]
    {W : Finset (∀ i, X i)} (hW : HasOddNeighbors W) : IsWellConnected W := by
  intro x hx i
  obtain ⟨x', hx'⟩ := card_pos.1 (hW x hx i).pos
  exact ⟨x', (mem_filter.1 hx').1, (mem_filter.1 hx').2⟩

/-- A nonempty well-connected set contains a string that differs from a given string `y` in all
coordinates. -/
theorem IsWellConnected.exists_forall_ne [Finite ι] {W : Finset (∀ i, X i)}
    (hW : IsWellConnected W) (hne : W.Nonempty) (y : ∀ i, X i) : ∃ x ∈ W, ∀ i, x i ≠ y i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, hx, hmin⟩ := W.exists_min_image (fun x ↦ #{i | x i = y i}) hne
  refine ⟨x, hx, fun k hk ↦ ?_⟩
  obtain ⟨x', hx', h⟩ := hW x hx k
  refine (hmin x' hx').not_gt (card_lt_card ?_)
  refine ssubset_iff_of_subset (fun j hj ↦ ?_) |>.2 ⟨k, by simpa using hk, ?_⟩
  · have hj' : x' j = y j := by simpa using hj
    by_cases hjk : j = k
    · simpa [hjk] using hk
    · have : x' j = x j := not_not.1 fun hne ↦ hjk ((h j).1 hne)
      simpa [← this] using hj'
  · simpa [← hk] using (h k).2 rfl

/-- Changing the coordinate `i` of a string gives a string that differs from it only in `i`. -/
theorem update_ne_iff_eq [DecidableEq ι] {x : ∀ i, X i} {i : ι} {a : X i} (ha : a ≠ x i) (j : ι) :
    update x i a j ≠ x j ↔ j = i := by
  by_cases hj : j = i
  · subst hj
    simpa using ha
  · simp [hj]

section LineSum

variable (K : Type*) [Field K] (X) [DecidableEq ι] [∀ i, Fintype (X i)]

/-- The linear map of line sums: the value at a function `f` on the set of strings, a coordinate `i`
and a string `x` is the sum of `f` over all strings that agree with `x` outside of `i`. -/
def lineSum : ((∀ i, X i) → K) →ₗ[K] ι → (∀ i, X i) → K where
  toFun f i x := ∑ a, f (update x i a)
  map_add' f g := by ext i x; simp [sum_add_distrib]
  map_smul' c f := by ext i x; simp [mul_sum]

variable {K X}

@[simp]
theorem lineSum_apply (f : (∀ i, X i) → K) (i : ι) (x : ∀ i, X i) :
    lineSum X K f i x = ∑ a, f (update x i a) := rfl

theorem mem_ker_lineSum {f : (∀ i, X i) → K} :
    f ∈ (lineSum X K).ker ↔ ∀ i x, ∑ a, f (update x i a) = 0 := by
  simp [LinearMap.mem_ker, funext_iff]

/-- A function with line sums zero whose value at `x` is not zero has another nonzero value on every
line through `x`. -/
theorem exists_ne_of_mem_ker_lineSum {f : (∀ i, X i) → K} (hf : f ∈ (lineSum X K).ker)
    {x : ∀ i, X i} (hx : f x ≠ 0) (i : ι) : ∃ a ≠ x i, f (update x i a) ≠ 0 := by
  by_contra! h
  refine hx ?_
  rw [← mem_ker_lineSum.1 hf i x, sum_eq_single (x i) (fun a _ ha ↦ h a ha) (by simp)]
  simp

variable [Fintype ι]

/-- A function with line sums zero that vanishes on all strings that differ from `y` in all
coordinates is zero. -/
theorem eq_zero_of_mem_ker_lineSum {f : (∀ i, X i) → K} (hf : f ∈ (lineSum X K).ker)
    (y : ∀ i, X i) (h : ∀ x, (∀ i, x i ≠ y i) → f x = 0) : f = 0 := by
  classical
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have hW : IsWellConnected ({x | f x ≠ 0} : Finset (∀ i, X i)) := fun x hx i ↦ by
    obtain ⟨a, ha, hfa⟩ := exists_ne_of_mem_ker_lineSum hf (mem_filter.1 hx).2 i
    exact ⟨update x i a, by simpa using hfa, update_ne_iff_eq ha⟩
  obtain ⟨x, hx, hxy⟩ := hW.exists_forall_ne ⟨x₀, by simpa using hx₀⟩ y
  exact (mem_filter.1 hx).2 (h x hxy)

/-- For strings `y` and `z` there is a function with line sums zero that agrees with the indicator
function of `z` on the set of the strings that differ from `y` in all coordinates. -/
theorem exists_mem_ker_lineSum_eq_ite [∀ i, DecidableEq (X i)] (y z : ∀ i, X i) :
    ∃ f ∈ (lineSum X K).ker, ∀ x, (∀ i, x i ≠ y i) → f x = if x = z then 1 else 0 := by
  refine ⟨fun x ↦ ∏ i, ((if x i = z i then 1 else 0) - if x i = y i then 1 else 0), ?_, ?_⟩
  · refine mem_ker_lineSum.2 fun i x ↦ ?_
    have h (a : X i) : (∏ j, ((if update x i a j = z j then 1 else 0) -
        if update x i a j = y j then 1 else 0) : K) =
        ((if a = z i then 1 else 0) - if a = y i then 1 else 0) *
          ∏ j ∈ univ.erase i, ((if x j = z j then 1 else 0) - if x j = y j then 1 else 0) := by
      rw [← mul_prod_erase univ _ (mem_univ i), update_self]
      congr 1
      exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    simp only [h, ← sum_mul, sum_sub_distrib]
    simp
  · intro x hx
    simp only [hx, ite_false, sub_zero, prod_boole, mem_univ, true_implies, funext_iff]

/-- The dimension of the space of functions with line sums zero is `∏ i, (d i - 1)`. This is
equivalent to Corollary 5 of arXiv:2102.10704, there for the field with two elements. -/
theorem finrank_ker_lineSum :
    Module.finrank K (lineSum X K).ker = ∏ i, (Fintype.card (X i) - 1) := by
  classical
  by_cases hX : ∀ i, Nonempty (X i)
  · obtain ⟨y⟩ := Classical.nonempty_pi.2 hX
    let e : (∀ i, {a : X i // a ≠ y i}) → ∀ i, X i := fun z i ↦ z i
    have he (z) (i) : e z i ≠ y i := (z i).2
    have hinj : Injective e := fun z z' h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
    let R := (LinearMap.funLeft K K e).comp (lineSum X K).ker.subtype
    have hR : Bijective R := by
      constructor
      · rw [injective_iff_map_eq_zero]
        refine fun f hf ↦ Subtype.ext (eq_zero_of_mem_ker_lineSum f.2 y fun x hx ↦ ?_)
        exact congrFun hf fun i ↦ ⟨x i, hx i⟩
      · rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun K _).span_eq,
          Submodule.span_le]
        rintro _ ⟨z, rfl⟩
        obtain ⟨f, hf, h⟩ := exists_mem_ker_lineSum_eq_ite (K := K) y (e z)
        refine ⟨⟨f, hf⟩, funext fun x ↦ ?_⟩
        change f (e x) = _
        rw [h _ (he x), Pi.basisFun_apply, Pi.single_apply]
        simp only [hinj.eq_iff]
    rw [(LinearEquiv.ofBijective R hR).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_pi]
    exact prod_congr rfl fun i _ ↦ by simp [Fintype.card_subtype_compl]
  · push Not at hX
    obtain ⟨i, hi⟩ := hX
    have : IsEmpty (∀ i, X i) := ⟨fun x ↦ hi.false (x i)⟩
    rw [prod_eq_zero (mem_univ i) (by simp)]
    exact Module.finrank_zero_of_subsingleton

/-- **The rank of the map of line sums** is `∏ i, d i - ∏ i, (d i - 1)`. This is Corollary 5 of
arXiv:2102.10704, there for the field with two elements. -/
theorem finrank_range_lineSum :
    Module.finrank K (lineSum X K).range =
      ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) := by
  classical
  have h := (lineSum X K).finrank_range_add_finrank_ker
  rw [finrank_ker_lineSum, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at h
  exact Nat.eq_sub_of_add_eq h

/-- A set of more than `∏ i, d i - ∏ i, (d i - 1)` strings carries a nonzero function with line sums
zero. -/
theorem exists_mem_ker_lineSum_ne_zero {T : Finset (∀ i, X i)}
    (hT : ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) < #T) :
    ∃ f ∈ (lineSum X K).ker, f ≠ 0 ∧ ∀ x ∉ T, f x = 0 := by
  classical
  let R := (LinearMap.funLeft K K ((↑) : {x // x ∉ T} → ∀ i, X i)).comp
    (lineSum X K).ker.subtype
  have hlt : Module.finrank K ({x // x ∉ T} → K) < Module.finrank K (lineSum X K).ker := by
    have h : Fintype.card {x // x ∉ T} = ∏ i, Fintype.card (X i) - #T := by
      rw [Fintype.card_subtype_compl, Fintype.card_pi, Fintype.card_coe]
    have hle : #T ≤ ∏ i, Fintype.card (X i) := by
      simpa only [Fintype.card_pi] using card_le_univ T
    rw [finrank_ker_lineSum, Module.finrank_fintype_fun_eq_card, h]
    lia
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := R) hlt)
  exact ⟨f, f.2, fun h ↦ hne (Subtype.ext h), fun x hx ↦ congrFun hf ⟨x, hx⟩⟩

end LineSum

section Main

variable [Fintype ι] [∀ i, Fintype (X i)]

/-- The support of a function with values in the field with two elements and line sums zero has odd
numbers of neighbours. -/
theorem hasOddNeighbors_of_mem_ker_lineSum [DecidableEq ι] [∀ i, DecidableEq (X i)]
    {f : (∀ i, X i) → ZMod 2} (hf : f ∈ (lineSum X (ZMod 2)).ker) :
    HasOddNeighbors ({x | f x ≠ 0} : Finset (∀ i, X i)) := by
  have h01 (b : ZMod 2) : b = if b ≠ 0 then 1 else 0 := by decide +revert
  intro x hx i
  have hx1 : f x = 1 := (h01 (f x)).trans (ite_eq_left (mem_filter.1 hx).2)
  have himage : ({x' ∈ ({x | f x ≠ 0} : Finset (∀ i, X i)) | ∀ j, x' j ≠ x j ↔ j = i}) =
      ({a ∈ univ.erase (x i) | f (update x i a) ≠ 0} : Finset (X i)).image (update x i) := by
    ext x'
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
    constructor
    · rintro ⟨hx', h⟩
      have hu : update x i (x' i) = x' := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · simpa [hj] using (not_not.1 fun hne ↦ hj ((h j).1 hne)).symm
      exact ⟨x' i, ⟨(h i).2 rfl, by rwa [hu]⟩, hu⟩
    · rintro ⟨a, ⟨ha, hfa⟩, rfl⟩
      exact ⟨hfa, update_ne_iff_eq ha⟩
  rw [himage, card_image_of_injective _ (update_injective x i), ← ZMod.natCast_eq_one_iff_odd,
    ← sum_boole, ← sum_congr rfl fun a _ ↦ h01 (f (update x i a))]
  have h := mem_ker_lineSum.1 hf i x
  rw [← add_sum_erase univ _ (mem_univ (x i)), update_eq_self, hx1] at h
  generalize ∑ a ∈ univ.erase (x i), f (update x i a) = s at h ⊢
  decide +revert

/-- **Large sets of strings have nonempty subsets with odd numbers of neighbours**: if `T` has more
than `∏ i, d i - ∏ i, (d i - 1)` elements, then there is a nonempty set `W ⊆ T` such that for every
`x ∈ W` and every coordinate `i` the number of strings in `W` that differ from `x` only in the
coordinate `i` is odd. The first part of Theorem 6 of arXiv:2102.10704, there for `d i > 1`. -/
theorem exists_subset_hasOddNeighbors [DecidableEq ι] [∀ i, DecidableEq (X i)]
    {T : Finset (∀ i, X i)}
    (hT : ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) < #T) :
    ∃ W ⊆ T, W.Nonempty ∧ HasOddNeighbors W := by
  obtain ⟨f, hf, hne, h0⟩ := exists_mem_ker_lineSum_ne_zero (K := ZMod 2) hT
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  refine ⟨({x | f x ≠ 0} : Finset (∀ i, X i)), fun x hx ↦ ?_, ⟨x, by simpa using hx⟩,
    hasOddNeighbors_of_mem_ker_lineSum hf⟩
  exact not_not.1 fun h ↦ (mem_filter.1 hx).2 (h0 x h)

/-- **Large sets of strings have nonempty well-connected subsets**: this holds for all sets of more
than `∏ i, d i - ∏ i, (d i - 1)` strings. The first part of Theorem 1 of arXiv:2102.10704, there for
`d i > 1`; conjectured by Y. Wu and Y. Xiong. -/
theorem exists_subset_isWellConnected {T : Finset (∀ i, X i)}
    (hT : ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) < #T) :
    ∃ W ⊆ T, W.Nonempty ∧ IsWellConnected W := by
  classical
  obtain ⟨W, hWT, hne, hW⟩ := exists_subset_hasOddNeighbors hT
  exact ⟨W, hWT, hne, hW.isWellConnected⟩

variable (X)

/-- **The bound for well-connected subsets is optimal**: there is a set of exactly
`∏ i, d i - ∏ i, (d i - 1)` strings without a nonempty well-connected subset, the set of the strings
that agree with a given string in at least one coordinate. The second part of Theorem 1 of
arXiv:2102.10704, there for `d i > 1`. -/
theorem exists_card_eq_forall_not_isWellConnected :
    ∃ T : Finset (∀ i, X i), #T = ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) ∧
      ∀ W ⊆ T, W.Nonempty → ¬ IsWellConnected W := by
  classical
  by_cases hX : ∀ i, Nonempty (X i)
  · obtain ⟨y⟩ := Classical.nonempty_pi.2 hX
    refine ⟨(Fintype.piFinset fun i ↦ univ.erase (y i))ᶜ, ?_, fun W hWT hne hW ↦ ?_⟩
    · simp [card_compl, Fintype.card_pi, Fintype.card_piFinset, card_erase_of_mem]
    · obtain ⟨x, hx, hxy⟩ := hW.exists_forall_ne hne y
      exact mem_compl.1 (hWT hx) (by simpa using hxy)
  · push Not at hX
    obtain ⟨i, hi⟩ := hX
    refine ⟨∅, ?_, fun W hW hne ↦ absurd (subset_empty.1 hW) hne.ne_empty⟩
    rw [prod_eq_zero (mem_univ i) (by simp)]
    simp

/-- **The bound for subsets with odd numbers of neighbours is optimal**: there is a set of exactly
`∏ i, d i - ∏ i, (d i - 1)` strings without a nonempty subset of this kind. The second part of
Theorem 6 of arXiv:2102.10704, there for `d i > 1`. -/
theorem exists_card_eq_forall_not_hasOddNeighbors [DecidableEq ι] [∀ i, DecidableEq (X i)] :
    ∃ T : Finset (∀ i, X i), #T = ∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1) ∧
      ∀ W ⊆ T, W.Nonempty → ¬ HasOddNeighbors W := by
  obtain ⟨T, hT, h⟩ := exists_card_eq_forall_not_isWellConnected X
  exact ⟨T, hT, fun W hWT hne hW ↦ h W hWT hne hW.isWellConnected⟩

end Main

end TopComb.WellConnected
