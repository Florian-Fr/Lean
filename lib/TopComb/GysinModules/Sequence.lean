module

public import TopComb.ClassifyingSpaces.OrbitDimension.PowerRanks

/-!
# Gysin sequences of degree `d`: ranks and totally nonhomologous fibres

A **Gysin sequence of degree** `d` (`GysinModules.IsGysinSequence`) consists of graded modules `H`
and `F` over a commutative ring and of maps `t : Hⁱ → Hᵈ⁺ⁱ`, `π : Hⁿ → Fⁿ` and
`δ : Fⁿ → Hⁿ⁺¹⁻ᵈ` with an exact sequence

`⋯ → Hⁿ⁻ᵈ --t--> Hⁿ --π--> Fⁿ --δ--> Hⁿ⁺¹⁻ᵈ --t--> Hⁿ⁺¹ → ⋯`,

in which the groups `H` of negative degree are zero: `π` is bijective below degree `d − 1` and
injective in degree `d − 1`. The equivariant cohomology `H` of a space or pair with an action of the
circle (`d = 2`) or of the unit quaternions (`d = 4`), its cohomology `F` and the Euler class `t`
are of this form. The file `CircleFixedSpheres/GysinRanks.lean` treats the degree `d = 2` for
finite dimensional spaces.

* `IsGysinSequence.surjective_iff_injective`: `π` is onto in degree `n` if and only if `t` is
  injective on `Hⁿ⁺¹⁻ᵈ`.
* `IsGysinSequence.bijective_t`: `t` is bijective on `Hⁱ` if `F` vanishes in the degrees `d + i − 1`
  and `d + i`.
* `residueSum d f n`: the sum of the `f i` over `i ≤ n`, `i ≡ n` modulo `d`;
  `sum_residueSum`: the sum over `d` consecutive degrees.
* `IsGysinSequence.rankENat_le`: over a field, `dim Hⁿ ≤ ∑ dim Fⁱ`, the sum over `i ≤ n`, `i ≡ n`
  modulo `d`, and `IsGysinSequence.rankENat_eq_iff`: if the spaces `Fⁱ` are finite dimensional,
  equality holds for all `n` if and only if `π` is onto in all degrees.
-/

@[expose] public section

noncomputable section

namespace TopComb.GysinModules

open Function Finset

variable {R : Type*} [CommRing R] {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]

/-- **A Gysin sequence of degree** `d`: the sequence
`⋯ → Hⁿ⁻ᵈ --t--> Hⁿ --π--> Fⁿ --δ--> Hⁿ⁺¹⁻ᵈ --t--> Hⁿ⁺¹ → ⋯` is exact, where the groups `H` of
negative degree are zero. The degrees of the maps are given by equations `d + i = n` and
`d + i = n + 1`. -/
structure IsGysinSequence (d : ℕ) (t : ∀ i n, d + i = n → H i →ₗ[R] H n) (π : ∀ n, H n →ₗ[R] F n)
    (δ : ∀ n i, d + i = n + 1 → F n →ₗ[R] H i) : Prop where
  /-- The degree is positive. -/
  pos : 0 < d
  /-- Exactness at `Hⁿ`. -/
  exact_t_π : ∀ {i n} (h : d + i = n), Exact (t i n h) (π n)
  /-- Exactness at `Fⁿ`. -/
  exact_π_δ : ∀ {i n} (h : d + i = n + 1), Exact (π n) (δ n i h)
  /-- Exactness at `Hⁿ⁺¹⁻ᵈ`. -/
  exact_δ_t : ∀ {i n} (h : d + i = n + 1), Exact (δ n i h) (t i (n + 1) h)
  /-- The map `π` is injective in the degrees `≤ d − 1`. -/
  injective_π : ∀ n < d, Injective (π n)
  /-- The map `π` is onto in the degrees `< d − 1`. -/
  surjective_π : ∀ n, n + 1 < d → Surjective (π n)

/-- The sum of the values `f i` over the degrees `i ≤ n` with `i ≡ n` modulo `d`. -/
def residueSum {S : Type*} [AddCommMonoid S] (d : ℕ) (f : ℕ → S) (n : ℕ) : S :=
  ∑ i ∈ (range (n + 1)).filter (fun i => i % d = n % d), f i

section ResidueSum

variable {S : Type*} [AddCommMonoid S] {d : ℕ} (f : ℕ → S)

/-- Below degree `d` there is one summand. -/
theorem residueSum_of_lt {n : ℕ} (h : n < d) : residueSum d f n = f n := by
  rw [residueSum, sum_eq_single n]
  · intro i hi hne
    rw [mem_filter, mem_range] at hi
    exact absurd (by rw [← Nat.mod_eq_of_lt h, ← hi.2, Nat.mod_eq_of_lt (by omega)]) hne
  · exact fun h' => (h' (mem_filter.2 ⟨mem_range.2 n.lt_succ_self, rfl⟩)).elim

/-- The recursion in steps of length `d`. -/
theorem residueSum_add (hd : 0 < d) {i n : ℕ} (h : d + i = n) :
    residueSum d f n = f n + residueSum d f i := by
  subst h
  have hs : (range (d + i + 1)).filter (fun j => j % d = (d + i) % d) =
      insert (d + i) ((range (i + 1)).filter fun j => j % d = i % d) := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, Nat.add_mod_left]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases eq_or_ne j (d + i) with h | h
      · exact .inl h
      · refine .inr ⟨?_, h₂⟩
        by_contra hlt
        have hd' : d ∣ j - i := (Nat.modEq_iff_dvd' (by omega)).1 (Eq.symm h₂)
        exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
    · rintro (rfl | ⟨h₁, h₂⟩)
      · exact ⟨by omega, Nat.add_mod_left d i⟩
      · exact ⟨by omega, h₂⟩
  rw [residueSum, hs, sum_insert fun h' => by
    have := mem_range.1 (mem_filter.1 h').1; omega]
  rfl

/-- The sum depends only on the values in the degrees that occur. -/
theorem residueSum_congr {f g : ℕ → S} {n : ℕ} (h : ∀ i ≤ n, i % d = n % d → f i = g i) :
    residueSum d f n = residueSum d g n :=
  sum_congr rfl fun i hi => h i (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1))
    (mem_filter.1 hi).2

/-- **The sums over `d` consecutive degrees `r, …, r + d − 1`** add up to the sum over the degrees
`< r + d`. -/
theorem sum_residueSum (hd : 0 < d) (r : ℕ) :
    ∑ j ∈ range d, residueSum d f (r + j) = ∑ i ∈ range (r + d), f i := by
  induction r with
  | zero =>
    simp only [Nat.zero_add]
    exact sum_congr rfl fun j hj => residueSum_of_lt f (mem_range.1 hj)
  | succ r ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [sum_range_succ, show r + 1 + e = r + (e + 1) by omega,
      residueSum_add f hd (Nat.add_comm (e + 1) r), show r + 1 + (e + 1) = r + (e + 1) + 1 by omega,
      sum_range_succ _ (r + (e + 1)), ← ih, sum_range_succ', add_zero, ← add_assoc, add_right_comm,
      ← add_assoc]
    congr 2
    exact sum_congr rfl fun j _ => by rw [show r + 1 + j = r + (j + 1) by omega]

end ResidueSum

namespace IsGysinSequence

variable {d : ℕ} {t : ∀ i n, d + i = n → H i →ₗ[R] H n} {π : ∀ n, H n →ₗ[R] F n}
  {δ : ∀ n i, d + i = n + 1 → F n →ₗ[R] H i} (S : IsGysinSequence d t π δ)

include S

/-- **The map** `π` **is onto in degree** `n` **if and only if** `t` **is injective
on** `Hⁿ⁺¹⁻ᵈ`. -/
theorem surjective_iff_injective {i n : ℕ} (h : d + i = n + 1) :
    Surjective (π n) ↔ Injective (t i (n + 1) h) := by
  rw [← LinearMap.range_eq_top, ← (S.exact_π_δ h).linearMap_ker_eq, LinearMap.ker_eq_top,
    ← LinearMap.ker_eq_bot, (S.exact_δ_t h).linearMap_ker_eq, LinearMap.range_eq_bot]

/-- **The map** `π` **is onto in all degrees if and only if** `t` **is injective.** -/
theorem forall_surjective_iff : (∀ n, Surjective (π n)) ↔ ∀ i n h, Injective (t i n h) := by
  refine ⟨fun hs i n h => ?_, fun ht n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := S.pos; omega⟩
    exact (S.surjective_iff_injective h).1 (hs m)
  · rcases Nat.lt_or_ge (n + 1) d with h | h
    · exact S.surjective_π n h
    · exact (S.surjective_iff_injective (Nat.add_sub_cancel' h)).2 (ht _ _ _)

/-- **The map** `t` **is bijective on** `Hⁱ` **if** `F` **vanishes in the degrees** `d + i − 1`
**and** `d + i`. -/
theorem bijective_t {i n : ℕ} (h : d + i = n) (h₁ : ∀ m, m + 1 = n → Subsingleton (F m))
    (h₂ : Subsingleton (F n)) : Bijective (t i n h) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := S.pos; omega⟩
  have := h₁ m rfl
  refine ⟨(S.surjective_iff_injective h).1 fun y => ⟨0, Subsingleton.elim _ _⟩, fun y => ?_⟩
  exact (S.exact_t_π h y).1 (Subsingleton.elim _ _)

end IsGysinSequence

/-! ### Ranks -/

section Ranks

universe v w

variable {K : Type v} [Field K] {H F : ℕ → Type w} [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)] {d : ℕ} {t : ∀ i n, d + i = n → H i →ₗ[K] H n}
  {π : ∀ n, H n →ₗ[K] F n} {δ : ∀ n i, d + i = n + 1 → F n →ₗ[K] H i}
  (S : IsGysinSequence d t π δ)

namespace IsGysinSequence

include S

/-- The rank of `Hⁿ` in terms of the image of `t` and the image of `π`. -/
theorem rankENat_eq {i n : ℕ} (h : d + i = n) : rankENat K (H n) =
    rankENat K (LinearMap.range (π n)) + rankENat K (LinearMap.range (t i n h)) := by
  rw [rankENat_eq_range_add_range (S.exact_t_π h), add_comm]

/-- The rank of `Hⁿ` for `n < d`. -/
theorem rankENat_eq_of_lt {n : ℕ} (h : n < d) :
    rankENat K (H n) = rankENat K (LinearMap.range (π n)) :=
  rankENat_congr (LinearEquiv.ofInjective _ (S.injective_π n h))

/-- **The rank inequality of a Gysin sequence** over a field: `dim Hⁿ ≤ ∑ dim Fⁱ`, the sum over the
degrees `i ≤ n` with `i ≡ n` modulo `d`. -/
theorem rankENat_le (n : ℕ) :
    rankENat K (H n) ≤ residueSum d (fun i => rankENat K (F i)) n := by
  have hle (n : ℕ) : rankENat K (LinearMap.range (π n)) ≤ rankENat K (F n) := by
    rw [← rankENat_congr (Submodule.topEquiv (R := K) (M := F n))]
    exact rankENat_mono le_top
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n d with h | h
    · rw [residueSum_of_lt _ h, S.rankENat_eq_of_lt h]
      exact hle n
    · have h' := Nat.add_sub_cancel' h
      rw [residueSum_add _ S.pos h', S.rankENat_eq h']
      exact add_le_add (hle n) ((rankENat_le_of_surjective _ (LinearMap.surjective_rangeRestrict _)
        ).trans (ih _ (by have := S.pos; omega)))

/-- **Equality in the rank inequality** if `π` is onto in all degrees. -/
theorem rankENat_eq_residueSum (hs : ∀ n, Surjective (π n)) (n : ℕ) :
    rankENat K (H n) = residueSum d (fun i => rankENat K (F i)) n := by
  have hle (n : ℕ) : rankENat K (LinearMap.range (π n)) = rankENat K (F n) :=
    rankENat_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 (hs n)))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n d with h | h
    · rw [residueSum_of_lt _ h, S.rankENat_eq_of_lt h, hle]
    · have h' := Nat.add_sub_cancel' h
      rw [residueSum_add _ S.pos h', S.rankENat_eq h', hle, ← ih _ (by have := S.pos; omega),
        rankENat_congr (LinearEquiv.ofInjective _ (S.forall_surjective_iff.1 hs _ _ h'))]

/-- **Equality in the rank inequality in one degree** `n`, for finite dimensional spaces `Fⁱ`,
`i ≤ n`: the map `π` is onto in degree `n`, and equality holds in degree `n − d`. -/
theorem surjective_of_residueSum_le {n : ℕ} (hF : ∀ i ≤ n, FiniteDimensional K (F i))
    (h : residueSum d (fun i => rankENat K (F i)) n ≤ rankENat K (H n)) :
    Surjective (π n) ∧ ∀ i, d + i = n →
      residueSum d (fun i => rankENat K (F i)) i ≤ rankENat K (H i) := by
  have hfin (m : ℕ) (hm : m ≤ n) : residueSum d (fun i => rankENat K (F i)) m ≠ ⊤ :=
    (WithTop.sum_lt_top.2 fun i hi => by
      have := hF i ((Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1)).trans hm)
      rw [rankENat_eq_finrank]; exact ENat.natCast_lt_top _).ne
  have := hF n le_rfl
  have hsurj (h₁ : rankENat K (F n) ≤ rankENat K (LinearMap.range (π n))) : Surjective (π n) := by
    rw [rankENat_eq_finrank, rankENat_eq_finrank] at h₁
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by exact_mod_cast h₁)))
  have hle : rankENat K (LinearMap.range (π n)) ≤ rankENat K (F n) := by
    rw [← rankENat_congr (Submodule.topEquiv (R := K) (M := F n))]
    exact rankENat_mono le_top
  have hn : rankENat K (F n) ≠ ⊤ := by rw [rankENat_eq_finrank]; exact ENat.natCast_ne_top _
  rcases Nat.lt_or_ge n d with hd | hd
  · rw [residueSum_of_lt _ hd, S.rankENat_eq_of_lt hd] at h
    exact ⟨hsurj h, fun i hi => by omega⟩
  · have h' := Nat.add_sub_cancel' hd
    have hr : rankENat K (LinearMap.range (t _ _ h')) ≤ rankENat K (H (n - d)) :=
      rankENat_le_of_surjective _ (LinearMap.surjective_rangeRestrict _)
    have hi := S.rankENat_le (n - d)
    have hf := hfin (n - d) (Nat.sub_le n d)
    rw [residueSum_add _ S.pos h', S.rankENat_eq h'] at h
    refine ⟨hsurj ?_, fun i hi' => ?_⟩
    · exact (ENat.add_le_add_iff_right hf).1 (h.trans (add_le_add_right (hr.trans hi) _))
    · obtain rfl : i = n - d := by omega
      refine le_trans ?_ hr
      exact (ENat.add_le_add_iff_left hn).1 (h.trans (add_le_add_left hle _))

/-- **Equality in the rank inequality in one degree** `n` implies that `π` is onto in the degrees
`j ≤ n`, `j ≡ n` modulo `d`. -/
theorem surjective_of_residueSum_le_of_modEq {n : ℕ} (hF : ∀ i ≤ n, FiniteDimensional K (F i))
    (h : residueSum d (fun i => rankENat K (F i)) n ≤ rankENat K (H n)) (k j : ℕ)
    (hj : j + d * k = n) : Surjective (π j) := by
  induction k generalizing n with
  | zero => obtain rfl : j = n := hj; exact (S.surjective_of_residueSum_le hF h).1
  | succ k ih =>
    have hj' : d + (j + d * k) = n := by rw [← hj, Nat.mul_succ]; omega
    exact ih (fun i hi => hF i (by omega)) ((S.surjective_of_residueSum_le hF h).2 _ hj') rfl

/-- **Totally nonhomologous fibres and ranks.** If the spaces `Fⁱ` are finite dimensional, then `π`
is onto in all degrees if and only if equality holds in the rank inequality
`dim Hⁿ ≤ ∑_{i ≤ n, i ≡ n (d)} dim Fⁱ` for all `n`. -/
theorem rankENat_eq_iff (hF : ∀ i, FiniteDimensional K (F i)) :
    (∀ n, rankENat K (H n) = residueSum d (fun i => rankENat K (F i)) n) ↔
      ∀ n, Surjective (π n) :=
  ⟨fun h n => (S.surjective_of_residueSum_le (fun i _ => hF i) (h n).ge).1,
    S.rankENat_eq_residueSum⟩

/-- **The ranks in large degrees.** If `Fⁱ = 0` for `i > m`, then the ranks of `Hⁿ` in the `d`
consecutive degrees `r, …, r + d − 1`, `m < r + d`, add up to at most `∑ dim Fⁱ`. -/
theorem sum_rankENat_le {m r : ℕ} (hr : m < r + d) (hm : ∀ i > m, Subsingleton (F i)) :
    ∑ j ∈ range d, rankENat K (H (r + j)) ≤ ∑ i ∈ range (m + 1), rankENat K (F i) := by
  refine (sum_le_sum fun j _ => S.rankENat_le (r + j)).trans ?_
  rw [sum_residueSum _ S.pos]
  refine (sum_subset (range_mono (Nat.succ_le_of_lt hr)) fun i _ hi => ?_).symm.le
  have := hm i (by simpa using hi)
  exact rankENat_eq_zero

/-- **Totally nonhomologous fibres and the ranks in large degrees.** Let the spaces `Fⁱ` be finite
dimensional, and `Fⁱ = 0` for `i > m`. Then `π` is onto in all degrees if and only if the ranks of
`Hⁿ` in the `d` consecutive degrees `r, …, r + d − 1` add up to `∑ dim Fⁱ`; here `m < r + d`. -/
theorem sum_rankENat_eq_iff (hF : ∀ i, FiniteDimensional K (F i)) {m r : ℕ} (hr : m < r + d)
    (hm : ∀ i > m, Subsingleton (F i)) :
    ∑ j ∈ range d, rankENat K (H (r + j)) = ∑ i ∈ range (m + 1), rankENat K (F i) ↔
      ∀ n, Surjective (π n) := by
  have hsum : ∑ j ∈ range d, residueSum d (fun i => rankENat K (F i)) (r + j) =
      ∑ i ∈ range (m + 1), rankENat K (F i) := by
    rw [sum_residueSum _ S.pos]
    refine (sum_subset (range_mono (Nat.succ_le_of_lt hr)) fun i _ hi => ?_).symm
    have := hm i (by simpa using hi)
    exact rankENat_eq_zero
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge m n with hn | hn
    · have := hm n hn
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
    have hd := S.pos
    -- the degree of the window that is congruent to `n`
    obtain ⟨j, hj, k, hk⟩ : ∃ j < d, ∃ k, n + d * k = r + j := by
      rcases Nat.lt_or_ge n r with hnr | hnr
      · refine ⟨(d - 1) - (r + (d - 1) - n) % d, by omega, (r + (d - 1) - n) / d, ?_⟩
        have h₁ := Nat.div_add_mod (r + (d - 1) - n) d
        have h₂ := Nat.mod_lt (r + (d - 1) - n) hd
        omega
      · exact ⟨n - r, by omega, 0, by omega⟩
    have hfin (j : ℕ) : residueSum d (fun i => rankENat K (F i)) (r + j) ≠ ⊤ :=
      (WithTop.sum_lt_top.2 fun i _ => by
        have := hF i; rw [rankENat_eq_finrank]; exact ENat.natCast_lt_top _).ne
    refine S.surjective_of_residueSum_le_of_modEq (fun i _ => hF i) ?_ k n hk
    have h' := (h.trans hsum.symm).ge
    rw [← add_sum_erase _ _ (mem_range.2 hj), ← add_sum_erase _ _ (mem_range.2 hj)] at h'
    exact (ENat.add_le_add_iff_right (WithTop.sum_lt_top.2 fun i _ => (hfin i).lt_top).ne).1
      (h'.trans (add_le_add_right (sum_le_sum fun i _ => S.rankENat_le (r + i)) _))
  · rw [← hsum]
    exact sum_congr rfl fun j _ => S.rankENat_eq_residueSum h (r + j)

end IsGysinSequence

end Ranks

end TopComb.GysinModules
