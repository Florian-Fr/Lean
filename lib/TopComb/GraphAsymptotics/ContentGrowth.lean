module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.GraphAsymptotics.Growth

/-!
# Growth of functions on finite sets of labels

The dimension of a space of configurations with labelled points is a function on the finite sets `c`
of labels. This file compares such functions with `k ^ d * k!`, where `k` is the number of elements
of `c`. The limit is taken along the filter `contentFilter`, for which a statement holds eventually
if it holds for all sets with sufficiently many elements.

The shift `contentShift φ c = ∑ l ∈ c, φ (c \ {l})` is the effect on dimensions of the splitting of
one labelled point. On functions of the number of elements it is the operator `pointShift`.

## Main definitions

* `TopComb.GraphAsymptotics.contentFilter`, `TopComb.GraphAsymptotics.contentScale`: the filter of
  the sets with many elements, and the function `c ↦ k ^ d * k!` for `k = card c`.
* `TopComb.GraphAsymptotics.contentShift`: the shift.
* `TopComb.GraphAsymptotics.contentShiftFactors`: the product of the operators
  `r w • contentShift - 1`.
* `TopComb.GraphAsymptotics.IsSmall`: the functions with values in the natural numbers that lie in
  `o(k ^ d * k!)`.

## Main results

* `TopComb.GraphAsymptotics.isLittleO_comp_card_iff`: for an infinite set of labels, a function of
  the number of elements lies in `o(k ^ d * k!)` if and only if the sequence does.
* `TopComb.GraphAsymptotics.isLittleO_contentShift`: the shift preserves `o(k ^ d * k!)`.
* `TopComb.GraphAsymptotics.IsSmall.add`, `TopComb.GraphAsymptotics.IsSmall.mono`,
  `TopComb.GraphAsymptotics.IsSmall.contentShift`, `TopComb.GraphAsymptotics.IsSmall.of_exact`: the
  small functions are closed under sums, smaller functions, shifts and extensions.
* `TopComb.GraphAsymptotics.isLittleO_finrank_sub`: a sequence that is exact up to small terms gives
  the dimension of the middle term up to a small function.
* `TopComb.GraphAsymptotics.isLittleO_sub_of_sub_contentShiftFactors`: the leading term of the
  product of the operators `r w • contentShift - 1`, applied to `mapWordCount`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 4.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset Module Polynomial

namespace TopComb.GraphAsymptotics

variable {I : Type*} {φ ψ : Finset I → ℝ} {d d' m n : ℕ}

/-! ### The scale -/

variable (I) in
/-- The filter of the finite sets with many elements. -/
def contentFilter : Filter (Finset I) := comap Finset.card atTop

/-- The function `c ↦ k ^ d * k!` on finite sets, where `k` is the number of elements of `c`. -/
def contentScale (d : ℕ) (c : Finset I) : ℝ := growthScale d c.card

theorem contentScale_nonneg (d : ℕ) (c : Finset I) : 0 ≤ contentScale d c := growthScale_nonneg _ _

theorem tendsto_card_contentFilter : Tendsto Finset.card (contentFilter I) atTop := tendsto_comap

theorem eventually_contentFilter {p : Finset I → Prop} :
    (∀ᶠ c in contentFilter I, p c) ↔ ∃ k, ∀ c, k ≤ c.card → p c := by
  rw [contentFilter, eventually_comap, eventually_atTop]
  exact exists_congr fun k => ⟨fun h c hc => h _ hc c rfl, fun h _ hj c hc => h c (hc ▸ hj)⟩

variable (I) in
theorem map_card_contentFilter [Infinite I] : map Finset.card (contentFilter I) = atTop :=
  map_comap_of_surjective (fun k => Infinite.exists_subset_card_eq I k) _

theorem isLittleO_comp_card {f : ℕ → ℝ} (h : f =o[atTop] growthScale d) :
    (fun c : Finset I => f c.card) =o[contentFilter I] contentScale d :=
  h.comp_tendsto tendsto_card_contentFilter

theorem isBigO_comp_card {f : ℕ → ℝ} (h : f =O[atTop] growthScale d) :
    (fun c : Finset I => f c.card) =O[contentFilter I] contentScale d :=
  h.comp_tendsto tendsto_card_contentFilter

/-- If there are infinitely many labels, then a function of the number of elements lies in
`o(k ^ d * k!)` if and only if the sequence does. -/
theorem isLittleO_comp_card_iff [Infinite I] {f : ℕ → ℝ} :
    (fun c : Finset I => f c.card) =o[contentFilter I] contentScale d ↔
      f =o[atTop] growthScale d := by
  rw [← map_card_contentFilter I, isLittleO_map]
  rfl

theorem isBigO_contentScale (h : d ≤ d') :
    (contentScale d : Finset I → ℝ) =O[contentFilter I] contentScale d' :=
  isBigO_comp_card (isBigO_growthScale h)

theorem isLittleO_contentScale (h : d < d') :
    (contentScale d : Finset I → ℝ) =o[contentFilter I] contentScale d' :=
  isLittleO_comp_card (isLittleO_growthScale h)

/-! ### The shift by one labelled point -/

section Shift

variable [DecidableEq I]

/-- **The shift.** If `φ c` is the dimension of a space attached to the set `c` of labels, then
`contentShift φ c` is the dimension of the sum of these spaces over all ways to remove one label
from `c`. It is the operator `σ̂` of Section 4 of arXiv:2510.00201 for functions on finite sets. -/
def contentShift : (Finset I → ℝ) →ₗ[ℝ] Finset I → ℝ where
  toFun φ c := ∑ l ∈ c, φ (c.erase l)
  map_add' φ ψ := by ext c; simp [sum_add_distrib]
  map_smul' r φ := by ext c; simp [mul_sum]

theorem contentShift_apply (φ : Finset I → ℝ) (c : Finset I) :
    contentShift φ c = ∑ l ∈ c, φ (c.erase l) := rfl

theorem contentShift_mono (h : ∀ c, φ c ≤ ψ c) (c : Finset I) :
    contentShift φ c ≤ contentShift ψ c := sum_le_sum fun _ _ => h _

/-- On functions of the number of elements, the shift is the operator `pointShift`. -/
theorem contentShift_comp_card (f : ℕ → ℝ) :
    contentShift (fun c : Finset I => f c.card) = fun c => pointShift f c.card := by
  ext c
  rw [contentShift_apply, pointShift_apply, sum_congr rfl fun l hl => by rw [card_erase_of_mem hl],
    sum_const, nsmul_eq_mul]

/-- If `φ` is bounded by a multiple of `k ^ d * k!` on all sets that arise from `c` by the removal
of one label, then `contentShift φ` has the same bound on `c`. -/
theorem norm_contentShift_le {C : ℝ} (hC : 0 ≤ C) {c : Finset I}
    (h : ∀ l ∈ c, ‖φ (c.erase l)‖ ≤ C * ‖(contentScale d (c.erase l) : ℝ)‖) :
    ‖contentShift φ c‖ ≤ C * ‖(contentScale d c : ℝ)‖ := by
  rw [Real.norm_of_nonneg (contentScale_nonneg _ _)]
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 := congrFun (contentShift_comp_card (I := I) (growthScale d)) c
  rw [contentShift_apply] at h1
  rw [sum_congr rfl fun l _ => Real.norm_of_nonneg (contentScale_nonneg d (c.erase l))]
  exact h1.trans_le (pointShift_growthScale_le _ _)

/-- **The shift preserves `o(k ^ d * k!)`.** This is Corollary 4.3 of arXiv:2510.00201, for
functions on finite sets. -/
theorem isLittleO_contentShift (h : φ =o[contentFilter I] contentScale d) :
    contentShift φ =o[contentFilter I] contentScale d := by
  refine isLittleO_iff.2 fun C hC => eventually_contentFilter.2 ?_
  obtain ⟨k, hk⟩ := eventually_contentFilter.1 (isLittleO_iff.1 h hC)
  refine ⟨k + 1, fun c hc => norm_contentShift_le hC.le fun l hl => hk _ ?_⟩
  rw [card_erase_of_mem hl]
  omega

/-- The shift preserves `O(k ^ d * k!)`. -/
theorem isBigO_contentShift (h : φ =O[contentFilter I] contentScale d) :
    contentShift φ =O[contentFilter I] contentScale d := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  obtain ⟨k, hk⟩ := eventually_contentFilter.1 (isBigOWith_iff.1 h)
  refine isBigO_iff.2 ⟨C, eventually_contentFilter.2 ⟨k + 1, fun c hc =>
    norm_contentShift_le hC.le fun l hl => hk _ ?_⟩⟩
  rw [card_erase_of_mem hl]
  omega

/-! ### Products of the operators `r w • contentShift - 1` -/

variable {W : Type*} (r : W → ℝ) (s : Finset W)

/-- The product of the commuting operators `r w • contentShift - 1` for `w ∈ s`, as a polynomial in
`contentShift`. -/
def contentShiftFactors : (Finset I → ℝ) →ₗ[ℝ] Finset I → ℝ :=
  aeval contentShift (∏ w ∈ s, (C (r w) * X - 1))

@[simp] theorem contentShiftFactors_empty (φ : Finset I → ℝ) :
    contentShiftFactors r ∅ φ = φ := by
  simp [contentShiftFactors]

/-- One more factor of the product. -/
theorem contentShiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s) (φ : Finset I → ℝ) :
    contentShiftFactors r (insert w s) φ =
      r w • contentShift (contentShiftFactors r s φ) - contentShiftFactors r s φ := by
  rw [contentShiftFactors, prod_insert hw, map_mul]
  simp [contentShiftFactors, Algebra.smul_def]

/-- On functions of the number of elements, the product is the operator `shiftFactors`. -/
theorem contentShiftFactors_comp_card (f : ℕ → ℝ) :
    contentShiftFactors r s (fun c : Finset I => f c.card) =
      fun c => shiftFactors r s f c.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [contentShiftFactors_insert r s hw, ih, contentShift_comp_card, shiftFactors_insert r s hw]
    rfl

theorem isLittleO_contentShiftFactors (h : φ =o[contentFilter I] contentScale d) :
    contentShiftFactors r s φ =o[contentFilter I] contentScale d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert w s hw ih =>
    rw [contentShiftFactors_insert r s hw]
    exact ((isLittleO_contentShift ih).const_smul_left _).sub ih

/-- The induction step for one more factor: if `ψ` agrees with the product over `s`, applied to `φ`,
up to `o(k ^ d * k!)`, and if `χ` agrees with `r w • contentShift ψ - ψ` up to `o(k ^ d * k!)`, then
`χ` agrees with the product over `insert w s`. -/
theorem isLittleO_sub_contentShiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s)
    {χ : Finset I → ℝ} (h : (ψ - contentShiftFactors r s φ) =o[contentFilter I] contentScale d)
    (h' : (χ - (r w • contentShift ψ - ψ)) =o[contentFilter I] contentScale d) :
    (χ - contentShiftFactors r (insert w s) φ) =o[contentFilter I] contentScale d := by
  have h1 := h'.add (((isLittleO_contentShift h).const_smul_left (r w)).sub h)
  refine h1.congr_left fun c => ?_
  rw [contentShiftFactors_insert r s hw, map_sub]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The leading term.** A function that agrees with a product of operators
`r w • contentShift - 1`, applied to the number `mapWordCount m n k` for `n ≥ 1`, up to
`o(k ^ (n - 1) * k!)`, has the leading term `∏ (r w - 1) * e ^ m / (n - 1)! * (k ^ (n - 1) * k!)`.
-/
theorem isLittleO_sub_of_sub_contentShiftFactors (hn : 1 ≤ n)
    (h : (ψ - contentShiftFactors r s fun c => (mapWordCount m n c.card : ℝ))
      =o[contentFilter I] contentScale (n - 1)) :
    (fun c => ψ c - (∏ w ∈ s, (r w - 1)) * (Real.exp m / ((n - 1).factorial : ℝ)) *
      contentScale (n - 1) c) =o[contentFilter I] contentScale (n - 1) := by
  have h1 := isLittleO_comp_card (I := I)
    (isLittleO_shiftFactors_sub_growthScale r s (isLittleO_mapWordCount_sub m hn))
  refine (h.add h1).congr_left fun c => ?_
  rw [contentShiftFactors_comp_card r s fun k => (mapWordCount m n k : ℝ), Pi.sub_apply,
    sub_add_sub_cancel]
  rfl

end Shift

/-! ### Small functions -/

/-- **The small functions**: the functions with values in the natural numbers that lie in
`o(k ^ d * k!)`, where `k` is the number of labels. -/
def IsSmall (d : ℕ) (a : Finset I → ℕ) : Prop :=
  (fun c => (a c : ℝ)) =o[contentFilter I] contentScale d

namespace IsSmall

variable {a b : Finset I → ℕ}

theorem mono (hb : IsSmall d b) (h : ∀ c, a c ≤ b c) : IsSmall d a :=
  (isBigO_of_le _ fun c => by simpa using h c).trans_isLittleO hb

theorem of_le (ha : IsSmall d a) (h : d ≤ d') : IsSmall d' a :=
  ha.trans_isBigO (isBigO_contentScale h)

theorem zero : IsSmall d (fun _ : Finset I => 0) := by
  simp [IsSmall]

theorem add (ha : IsSmall d a) (hb : IsSmall d b) : IsSmall d fun c => a c + b c :=
  (IsLittleO.add ha hb).congr_left fun c => by simp

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Finset I → ℕ} (h : ∀ i ∈ s, IsSmall d (a i)) :
    IsSmall d fun c => ∑ i ∈ s, a i c :=
  (IsLittleO.sum h).congr_left fun c => by simp

theorem const_mul (r : ℕ) (ha : IsSmall d a) : IsSmall d fun c => r * a c :=
  (IsLittleO.const_mul_left ha (r : ℝ)).congr_left fun c => by simp

/-- The shift of a small function is small. -/
theorem contentShift [DecidableEq I] (ha : IsSmall d a) :
    IsSmall d fun c => ∑ l ∈ c, a (c.erase l) :=
  (isLittleO_contentShift ha).congr_left fun c => by simp [contentShift_apply]

/-- A function in `O(k ^ d * k!)` is small for each larger exponent. -/
theorem of_isBigO (h : (fun c => (a c : ℝ)) =O[contentFilter I] contentScale d) (hd : d < d') :
    IsSmall d' a :=
  h.trans_isLittleO (isLittleO_contentScale hd)

/-- The number `mapWordCount m n k` is small for all exponents `d ≥ n`. -/
theorem mapWordCount (m : ℕ) (h : n ≤ d) :
    IsSmall d fun c : Finset I => GraphAsymptotics.mapWordCount m n c.card :=
  of_le (isLittleO_comp_card (isLittleO_mapWordCount m n)) h

/-- The difference of two functions is small if the distance of the values is. -/
theorem isLittleO_sub {e : Finset I → ℕ} (he : IsSmall d e) (h1 : ∀ c, a c ≤ b c + e c)
    (h2 : ∀ c, b c ≤ a c + e c) :
    (fun c => (a c : ℝ) - b c) =o[contentFilter I] contentScale d := by
  refine (isBigO_of_le _ fun c => ?_).trans_isLittleO he
  have h3 : (a c : ℝ) ≤ b c + e c := by exact_mod_cast h1 c
  have h4 : (b c : ℝ) ≤ a c + e c := by exact_mod_cast h2 c
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end IsSmall

/-! ### Exact sequences -/

section Exact

variable {F : Type*} [Field F]

section

variable {A B B' C C' : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup B'] [Module F B'] [AddCommGroup C'] [Module F C']

/-- In an exact sequence `A → B → C` of vector spaces, the dimension of `B` is at most the sum of
the dimensions of `A` and `C`. -/
theorem finrank_le_add_of_exact [Module.Finite F A] [Module.Finite F C] {f : A →ₗ[F] B}
    {g : B →ₗ[F] C} (h : Function.Exact f g) : finrank F B ≤ finrank F A + finrank F C := by
  by_cases hB : Module.Finite F B
  · rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, add_comm]
    exact add_le_add f.finrank_range_le (Submodule.finrank_le _)
  · rw [finrank_of_not_finite hB]
    exact Nat.zero_le _

/-- In an exact sequence `A' → A → B → C → C'` of vector spaces, the dimension of `B` is the sum of
the dimensions of `A` and `C`, minus the ranks of the first and of the last map. -/
theorem finrank_add_finrank_range_of_exact [Module.Finite F A] [Module.Finite F B]
    [Module.Finite F C] {u : B' →ₗ[F] A} {f : A →ₗ[F] B} {g : B →ₗ[F] C} {v : C →ₗ[F] C'}
    (h1 : Function.Exact u f) (h2 : Function.Exact f g) (h3 : Function.Exact g v) :
    finrank F B + (finrank F (LinearMap.range u) + finrank F (LinearMap.range v)) =
      finrank F A + finrank F C := by
  have h4 := f.finrank_range_add_finrank_ker
  have h5 := g.finrank_range_add_finrank_ker
  have h6 := v.finrank_range_add_finrank_ker
  rw [h1.linearMap_ker_eq] at h4
  rw [h2.linearMap_ker_eq] at h5
  rw [h3.linearMap_ker_eq] at h6
  omega

end

variable {A B B' C C' : Finset I → Type*} [∀ c, AddCommGroup (A c)] [∀ c, Module F (A c)]
  [∀ c, AddCommGroup (B c)] [∀ c, Module F (B c)] [∀ c, AddCommGroup (C c)] [∀ c, Module F (C c)]
  [∀ c, AddCommGroup (B' c)] [∀ c, Module F (B' c)] [∀ c, AddCommGroup (C' c)]
  [∀ c, Module F (C' c)]

/-- **The small functions are closed under extensions**: if the sequences `A c → B c → C c` are
exact and the dimensions of the outer terms are small, then so is the dimension of the middle term.
-/
theorem IsSmall.of_exact [∀ c, Module.Finite F (A c)] [∀ c, Module.Finite F (C c)]
    (f : ∀ c, A c →ₗ[F] B c) (g : ∀ c, B c →ₗ[F] C c) (h : ∀ c, Function.Exact (f c) (g c))
    (hA : IsSmall d fun c => finrank F (A c)) (hC : IsSmall d fun c => finrank F (C c)) :
    IsSmall d fun c => finrank F (B c) :=
  (hA.add hC).mono fun c => finrank_le_add_of_exact (h c)

theorem IsSmall.of_injective [∀ c, Module.Finite F (B c)] (f : ∀ c, A c →ₗ[F] B c)
    (hf : ∀ c, Function.Injective (f c)) (hB : IsSmall d fun c => finrank F (B c)) :
    IsSmall d fun c => finrank F (A c) :=
  hB.mono fun c => LinearMap.finrank_le_finrank_of_injective (hf c)

theorem IsSmall.of_surjective [∀ c, Module.Finite F (A c)] (f : ∀ c, A c →ₗ[F] B c)
    (hf : ∀ c, Function.Surjective (f c)) (hA : IsSmall d fun c => finrank F (A c)) :
    IsSmall d fun c => finrank F (B c) :=
  hA.mono fun c => LinearMap.finrank_le_finrank_of_surjective (hf c)

/-- **Exactness up to small terms**: in exact sequences `B' c → A c → B c → C c → C' c` with small
outer terms, the dimension of `B c` is the sum of the dimensions of `A c` and `C c`, up to a small
function. -/
theorem isLittleO_finrank_sub [∀ c, Module.Finite F (A c)] [∀ c, Module.Finite F (B c)]
    [∀ c, Module.Finite F (C c)] [∀ c, Module.Finite F (B' c)] [∀ c, Module.Finite F (C' c)]
    (u : ∀ c, B' c →ₗ[F] A c) (f : ∀ c, A c →ₗ[F] B c) (g : ∀ c, B c →ₗ[F] C c)
    (v : ∀ c, C c →ₗ[F] C' c) (h1 : ∀ c, Function.Exact (u c) (f c))
    (h2 : ∀ c, Function.Exact (f c) (g c)) (h3 : ∀ c, Function.Exact (g c) (v c))
    (hB : IsSmall d fun c => finrank F (B' c)) (hC : IsSmall d fun c => finrank F (C' c)) :
    (fun c => (finrank F (B c) : ℝ) - (finrank F (A c) + finrank F (C c) : ℕ))
      =o[contentFilter I] contentScale d := by
  refine (hB.add hC).isLittleO_sub (fun c => ?_) fun c => ?_
  · exact (finrank_le_add_of_exact (h2 c)).trans (Nat.le_add_right _ _)
  · rw [← finrank_add_finrank_range_of_exact (h1 c) (h2 c) (h3 c)]
    exact Nat.add_le_add_left (add_le_add (u c).finrank_range_le (Submodule.finrank_le _)) _

end Exact

end TopComb.GraphAsymptotics
