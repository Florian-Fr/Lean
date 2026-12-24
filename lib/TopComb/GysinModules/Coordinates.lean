module

public import TopComb.GysinModules.Sequence

/-!
# Coordinates in a Gysin sequence with totally nonhomologous fibre

Let `⋯ → Hⁿ⁻ᵈ --t--> Hⁿ --π--> Fⁿ → Hⁿ⁺¹⁻ᵈ → ⋯` be a Gysin sequence of degree `d`
(`GysinModules.IsGysinSequence`) for which `π` is onto, and let `s` be a linear section of `π`; over
a field a section exists (`IsGysinSequence.exists_section`). Then every `x ∈ Hⁿ` is
`x = ∑ tᵏ s(aᵢ)`, the sum over the degrees `i ≤ n`, `i = n − d k`, with unique `aᵢ ∈ Fⁱ`: the
module `⨁ Hⁿ` is free over the polynomial ring in `t` on a basis of `⨁ Fⁱ` (see
`GysinModules/Freeness.lean`).

* `GysinModules.tPow t i m`: the power of `t` that maps `Hⁱ` to `Hᵐ`; it is zero unless `i ≤ m` and
  `i ≡ m` modulo `d`.
* `IsGysinSequence.coord hs i m : Hᵐ → Fⁱ`: **the coordinates**; `IsGysinSequence.sum_coord` is the
  expansion `x = ∑ᵢ tᵏ s(xᵢ)`, `IsGysinSequence.coord_unique` its uniqueness.
* `IsGysinSequence.coord_self`: the coordinate of `x ∈ Hᵐ` in degree `m` is `π x`.
* `IsGysinSequence.coord_tPow`: the coordinates of `tᵏ x` are those of `x`.
-/

@[expose] public section

noncomputable section

namespace TopComb.GysinModules

open Function Finset

variable {R : Type*} [CommRing R] {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)] {d : ℕ}

/-- **The power** `tᵏ : Hⁱ → Hᵐ`, `d k + i = m`. -/
def tIter (t : ∀ i n, d + i = n → H i →ₗ[R] H n) : ∀ k i m, d * k + i = m → (H i →ₗ[R] H m)
  | 0, _, _, h => ((Nat.zero_add _).symm.trans h) ▸ LinearMap.id
  | k + 1, i, _, h => t (d * k + i) _ (by rw [← h, Nat.mul_succ]; omega) ∘ₗ tIter t k i _ rfl

open Classical in
/-- **The power of** `t` **that maps** `Hⁱ` **to** `Hᵐ`: it is `tᵏ` for `m = d k + i`, and zero if
`m` does not have this form. -/
def tPow (t : ∀ i n, d + i = n → H i →ₗ[R] H n) (i m : ℕ) : H i →ₗ[R] H m :=
  if h : ∃ k, d * k + i = m then tIter t h.choose i m h.choose_spec else 0

section Powers

variable (t : ∀ i n, d + i = n → H i →ₗ[R] H n)

theorem tPow_eq (hd : 0 < d) {k i m : ℕ} (h : d * k + i = m) : tPow t i m = tIter t k i m h := by
  have h' : ∃ k, d * k + i = m := ⟨k, h⟩
  have hk : h'.choose = k :=
    Nat.eq_of_mul_eq_mul_left hd (by have := h'.choose_spec; omega)
  rw [tPow, dite_eq_left h']
  congr

theorem tPow_eq_zero {i m : ℕ} (h : ¬ ∃ k, d * k + i = m) : tPow t i m = 0 := dite_eq_right h

theorem tPow_self (hd : 0 < d) (i : ℕ) (x : H i) : tPow t i i x = x := by
  rw [tPow_eq t hd (k := 0) (by omega)]
  rfl

theorem t_tPow (hd : 0 < d) {i m m' : ℕ} (h : d + m = m') (hi : i ≤ m) (x : H i) :
    t m m' h (tPow t i m x) = tPow t i m' x := by
  by_cases h' : ∃ k, d * k + i = m
  · obtain ⟨k, rfl⟩ := h'
    rw [tPow_eq t hd rfl, tPow_eq t hd (k := k + 1) (by rw [← h, Nat.mul_succ]; omega)]
    rfl
  · rw [tPow_eq_zero t h', tPow_eq_zero t, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    rintro ⟨k, hk⟩
    rcases k with _ | k
    · omega
    · exact h' ⟨k, by rw [Nat.mul_succ] at hk; omega⟩

theorem tPow_one (hd : 0 < d) {i m : ℕ} (h : d + i = m) (x : H i) :
    tPow t i m x = t i m h x := by
  rw [← t_tPow t hd h le_rfl, tPow_self t hd]

/-- The powers of `t` compose. -/
theorem tPow_tPow (hd : 0 < d) {i j k m : ℕ} (hij : i ≤ j) (h : d * k + j = m) (x : H i) :
    tPow t j m (tPow t i j x) = tPow t i m x := by
  induction k generalizing m with
  | zero => obtain rfl : j = m := by omega
            rw [tPow_self t hd]
  | succ k ih =>
    have h' : d + (d * k + j) = m := by rw [← h, Nat.mul_succ]; omega
    rw [← t_tPow t hd h' (by omega), ih rfl, t_tPow t hd h' (by omega)]

/-- A power of `t` can be taken with the first step outside. -/
theorem tPow_t (hd : 0 < d) {i j k m : ℕ} (hij : d + i = j) (h : d * k + j = m) (x : H i) :
    tPow t j m (t i j hij x) = tPow t i m x := by
  rw [← tPow_one t hd hij, tPow_tPow t hd (by omega) h]

/-- **Maps that commute with** `t` commute with its powers. -/
theorem map_tPow {H' : ℕ → Type*} [∀ n, AddCommGroup (H' n)] [∀ n, Module R (H' n)]
    {t' : ∀ i n, d + i = n → H' i →ₗ[R] H' n} (hd : 0 < d) (g : ∀ n, H n → H' n)
    (hg₀ : ∀ n, g n 0 = 0) (hg : ∀ i n h x, g n (t i n h x) = t' i n h (g i x))
    (i m : ℕ) (x : H i) :
    g m (tPow t i m x) = tPow t' i m (g i x) := by
  by_cases h' : ∃ k, d * k + i = m
  · obtain ⟨k, rfl⟩ := h'
    induction k with
    | zero =>
      have : ∀ {m} (h : i = m), g m (tPow t i m x) = tPow t' i m (g i x) := by
        rintro _ rfl
        rw [tPow_self t hd, tPow_self t' hd]
      exact this (by omega)
    | succ k ih =>
      have h' : d + (d * k + i) = d * (k + 1) + i := by rw [Nat.mul_succ]; omega
      rw [← t_tPow t hd h' (by omega), hg, ih, t_tPow t' hd h' (by omega)]
  · rw [tPow_eq_zero t h', tPow_eq_zero t' h', LinearMap.zero_apply, hg₀, LinearMap.zero_apply]

end Powers

namespace IsGysinSequence

variable {t : ∀ i n, d + i = n → H i →ₗ[R] H n} {π : ∀ n, H n →ₗ[R] F n}
  {δ : ∀ n i, d + i = n + 1 → F n →ₗ[R] H i} (S : IsGysinSequence d t π δ)

/-- Over a field, a section of `π` exists if `π` is onto. -/
theorem exists_section {K : Type*} [Field K] {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    [∀ n, Module K (H n)] [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)] {π : ∀ n, H n →ₗ[K] F n}
    (hπ : ∀ n, Surjective (π n)) : ∃ s : ∀ n, F n →ₗ[K] H n, ∀ n x, π n (s n x) = x :=
  ⟨fun n => ((π n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hπ n))).choose,
    fun n => LinearMap.congr_fun
      ((π n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hπ n))).choose_spec⟩

include S

/-- The powers of `t` are injective if `π` is onto. -/
theorem injective_tPow (hπ : ∀ n, Surjective (π n)) {i k m : ℕ} (h : d * k + i = m) :
    Injective (tPow t i m) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : i = m := by omega
    exact fun x y hxy => by rwa [tPow_self t S.pos, tPow_self t S.pos] at hxy
  | succ k ih =>
    have h' : d + (d * k + i) = m := by rw [← h, Nat.mul_succ]; omega
    intro x y hxy
    rw [← t_tPow t S.pos h' (by omega), ← t_tPow t S.pos h' (by omega)] at hxy
    exact ih rfl (S.forall_surjective_iff.1 hπ _ _ h' hxy)

/-- The map `π` vanishes on the image of a proper power of `t`. -/
theorem π_tPow {i m : ℕ} (h : i < m) (x : H i) : π m (tPow t i m x) = 0 := by
  by_cases h' : ∃ k, d * k + i = m
  · obtain ⟨k, hk⟩ := h'
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hk ⊢; omega⟩
    rw [Nat.mul_succ] at hk
    rw [← t_tPow t S.pos (m := d * l + i) (by omega) (by omega)]
    exact (S.exact_t_π _).apply_apply_eq_zero _
  · rw [tPow_eq_zero t h', LinearMap.zero_apply, map_zero]

section Coordinates

variable {s : ∀ n, F n →ₗ[R] H n} (hs : ∀ n x, π n (s n x) = x)

omit S in
/-- The degrees `i ≤ m` with `i ≡ m` modulo `d`. -/
abbrev Degrees (d m : ℕ) : Type := {i : ℕ // ∃ k, d * k + i = m}

omit S in
theorem exists_degree_add {i j m : ℕ} (h : d + i = m) (hj : ∃ k, d * k + j = i) :
    ∃ k, d * k + j = m :=
  let ⟨k, hk⟩ := hj
  ⟨k + 1, by rw [Nat.mul_succ]; omega⟩

omit S in
theorem Degrees.le {d m : ℕ} (i : Degrees d m) : i.1 ≤ m := by
  obtain ⟨i, k, h⟩ := i
  change i ≤ m
  omega

omit S in
instance (m : ℕ) : Finite (Degrees d m) :=
  Finite.of_injective
    (fun i : Degrees d m => (⟨i.1, Nat.lt_succ_of_le (Degrees.le i)⟩ : Fin (m + 1)))
    fun _ _ h => Subtype.ext (congrArg Fin.val h)

omit S in
instance (m : ℕ) : Fintype (Degrees d m) := Fintype.ofFinite _

omit S in
variable (t s) in
/-- The map `(aᵢ) ↦ ∑ᵢ tᵏ s(aᵢ)`. -/
def expand (m : ℕ) : (∀ i : Degrees d m, F i) →ₗ[R] H m :=
  ∑ i : Degrees d m, tPow t i m ∘ₗ s i ∘ₗ LinearMap.proj i

omit S in
theorem expand_apply (m : ℕ) (a : ∀ i : Degrees d m, F i) :
    expand t s m a = ∑ i : Degrees d m, tPow t i m (s i (a i)) :=
  LinearMap.sum_apply _ _ _

include hs

/-- **Existence and uniqueness of the coordinates.** -/
theorem bijective_expand (m : ℕ) : Bijective (expand t s m) := by
  classical
  have hπ : ∀ n, Surjective (π n) := fun n x => ⟨_, hs n x⟩
  have key (m : ℕ) (a : ∀ i : Degrees d m, F i) :
      π m (expand t s m a) = a ⟨m, 0, by omega⟩ := by
    rw [expand_apply, map_sum, sum_eq_single (⟨m, 0, by omega⟩ : Degrees d m),
      tPow_self t S.pos, hs]
    · rintro ⟨i, k, hk⟩ _ hi
      exact S.π_tPow (lt_of_le_of_ne (Degrees.le ⟨i, k, hk⟩) fun h => hi (Subtype.ext h)) _
    · exact fun h => absurd (mem_univ _) h
  -- the recursion
  have step {i m : ℕ} (h : d + i = m) (a : ∀ j : Degrees d m, F j) : expand t s m a =
      s m (a ⟨m, 0, by omega⟩) + t i m h (expand t s i fun j =>
        a ⟨j, exists_degree_add h j.2⟩) := by
    have hd := S.pos
    rw [expand_apply, expand_apply, map_sum, ← add_sum_erase _ _ (mem_univ
      (⟨m, 0, by omega⟩ : Degrees d m)), tPow_self t S.pos]
    congr 1
    symm
    refine sum_nbij (fun j => (⟨j, exists_degree_add h j.2⟩ : Degrees d m))
      ?_ ?_ ?_ ?_
    · rintro ⟨j, k, hk⟩ _
      refine mem_erase.2 ⟨fun h' => ?_, mem_univ _⟩
      have : j = m := congrArg Subtype.val h'
      omega
    · exact fun j _ j' _ h' => Subtype.ext (congrArg (fun i : Degrees d m => i.1) h')
    · rintro ⟨j, k, hk⟩ hj
      have hne : j ≠ m := fun h' => (mem_erase.1 hj).1 (Subtype.ext h')
      rcases k with _ | k
      · omega
      · exact ⟨⟨j, k, by rw [Nat.mul_succ] at hk; omega⟩, mem_univ _, rfl⟩
    · rintro ⟨j, k, hk⟩ _
      exact t_tPow t S.pos h (Degrees.le ⟨j, k, hk⟩) _
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun x => ?_⟩
    · have h₀ : a ⟨m, 0, by omega⟩ = 0 := by rw [← key m a, ha, map_zero]
      funext ⟨j, k, hk⟩
      rcases k with _ | k
      · obtain rfl : j = m := by omega
        exact h₀
      · have h : d + (d * k + j) = m := by rw [← hk, Nat.mul_succ]; omega
        rw [step h, h₀, map_zero, zero_add] at ha
        have h' := (injective_iff_map_eq_zero _).1 (S.forall_surjective_iff.1 hπ _ _ h) _ ha
        exact congrFun ((injective_iff_map_eq_zero _).1
          (ih _ (by have := S.pos; omega)).1 _ h') ⟨j, k, rfl⟩
    · rcases Nat.lt_or_ge m d with h | h
      · refine ⟨fun j => if h' : m = j.1 then h' ▸ π m x else 0, S.injective_π m h ?_⟩
        rw [key, dite_eq_left rfl]
      · have h' := Nat.add_sub_cancel' h
        obtain ⟨y, hy⟩ := (S.exact_t_π h' (x - s m (π m x))).1 (by rw [map_sub, hs, sub_self])
        obtain ⟨b, rfl⟩ := (ih _ (by have := S.pos; omega)).2 y
        refine ⟨fun j => if hj : ∃ k, d * k + j.1 = m - d then b ⟨j, hj⟩ else
          if h' : m = j.1 then h' ▸ π m x else 0, ?_⟩
        have hm : ¬ ∃ k, d * k + m = m - d := by rintro ⟨k, hk⟩; have := S.pos; omega
        rw [step h', dite_eq_right hm, dite_eq_left rfl]
        refine (congrArg (s m (π m x) + ·) ?_).trans (add_sub_cancel _ _)
        rw [← hy]
        congr 2
        funext j
        exact dite_eq_left j.2

/-- The isomorphism `(aᵢ) ↦ ∑ᵢ tᵏ s(aᵢ)`. -/
def coordEquiv (m : ℕ) : (∀ i : Degrees d m, F i) ≃ₗ[R] H m :=
  LinearEquiv.ofBijective (expand t s m) (S.bijective_expand hs m)

open Classical in
/-- **The coordinates**: for `x ∈ Hᵐ` the elements `coord hs i m x ∈ Fⁱ` with
`x = ∑ᵢ tᵏ s(coord hs i m x)`; they are zero unless `i ≤ m` and `i ≡ m` modulo `d`. -/
def coord (i m : ℕ) : H m →ₗ[R] F i :=
  if h : ∃ k, d * k + i = m then
    LinearMap.proj (⟨i, h⟩ : Degrees d m) ∘ₗ (S.coordEquiv hs m).symm.toLinearMap
  else 0

/-- The coordinates of an expansion. -/
theorem coord_expand (m : ℕ) (a : ∀ i : Degrees d m, F i) (i : Degrees d m) :
    S.coord hs i m (expand t s m a) = a i := by
  rw [coord, dite_eq_left i.2]
  exact congrFun ((S.coordEquiv hs m).symm_apply_apply a) i

theorem coord_eq_zero {i m : ℕ} (h : ¬ ∃ k, d * k + i = m) (x : H m) : S.coord hs i m x = 0 := by
  rw [coord, dite_eq_right h, LinearMap.zero_apply]

/-- **The expansion of an element** `x ∈ Hᵐ`: `x = ∑_{i ≤ m} tᵏ s(xᵢ)`. -/
theorem sum_coord (m : ℕ) (x : H m) :
    ∑ i ∈ range (m + 1), tPow t i m (s i (S.coord hs i m x)) = x := by
  classical
  obtain ⟨a, rfl⟩ := (S.bijective_expand hs m).2 x
  conv_rhs => rw [expand_apply]
  symm
  refine sum_of_injOn (fun i => i.1) (fun _ _ _ _ h => Subtype.ext h) ?_ ?_ ?_
  · rintro ⟨i, k, hk⟩ _
    exact mem_coe.2 (mem_range.2 (by change i < m + 1; omega))
  · intro i _ hi
    rw [tPow_eq_zero t fun h => hi ⟨⟨i, h⟩, mem_coe.2 (mem_univ _), rfl⟩, LinearMap.zero_apply]
  · intro i _
    rw [S.coord_expand hs]

/-- **Uniqueness of the coordinates.** -/
theorem coord_unique {m : ℕ} (a : ∀ i, F i) {i k : ℕ} (hi : d * k + i = m) :
    S.coord hs i m (∑ i ∈ range (m + 1), tPow t i m (s i (a i))) = a i := by
  classical
  rw [show ∑ i ∈ range (m + 1), tPow t i m (s i (a i)) = expand t s m fun i => a i from ?_]
  · exact S.coord_expand hs m _ ⟨i, k, hi⟩
  · rw [expand_apply]
    symm
    refine sum_of_injOn (fun i => i.1) (fun _ _ _ _ h => Subtype.ext h) ?_ ?_ fun _ _ => rfl
    · rintro ⟨i, k, hk⟩ _
      exact mem_coe.2 (mem_range.2 (by change i < m + 1; omega))
    · intro i _ hi
      rw [tPow_eq_zero t fun h => hi ⟨⟨i, h⟩, mem_coe.2 (mem_univ _), rfl⟩, LinearMap.zero_apply]

/-- Elements with the same coordinates are equal. -/
theorem eq_of_coord {m : ℕ} {x y : H m} (h : ∀ i, S.coord hs i m x = S.coord hs i m y) : x = y := by
  rw [← S.sum_coord hs m x, ← S.sum_coord hs m y]
  exact sum_congr rfl fun i _ => by rw [h]

/-- The coordinates of `tᵏ s(a)`. -/
theorem coord_tPow_s {i j k m : ℕ} (h : d * k + j = m) (a : F j) :
    (i ≠ j → S.coord hs i m (tPow t j m (s j a)) = 0) ∧
      S.coord hs j m (tPow t j m (s j a)) = a := by
  classical
  have e : ∑ i ∈ range (m + 1), tPow t i m (s i ((Pi.single j a : ∀ i, F i) i)) =
      tPow t j m (s j a) := by
    rw [sum_eq_single j, Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, map_zero, map_zero]
    · exact fun h' => absurd (mem_range.2 (by omega)) h'
  refine ⟨fun hij => ?_, ?_⟩
  · by_cases h' : ∃ l, d * l + i = m
    · obtain ⟨l, hl⟩ := h'
      rw [← e, S.coord_unique hs _ hl, Pi.single_eq_of_ne hij]
    · exact S.coord_eq_zero hs h' _
  · rw [← e, S.coord_unique hs _ h, Pi.single_eq_same]

/-- **The coordinate of** `x ∈ Hᵐ` **in degree** `m` is `π x`. -/
theorem coord_self (m : ℕ) (x : H m) : S.coord hs m m x = π m x := by
  conv_rhs => rw [← S.sum_coord hs m x]
  rw [map_sum, sum_range_succ, sum_eq_zero, zero_add, tPow_self t S.pos, hs]
  exact fun i hi => S.π_tPow (mem_range.1 hi) _

/-- **The coordinates of** `tᵏ x` **are those of** `x`, in the degrees `i ≤ deg x`. -/
theorem coord_tPow {i j k m : ℕ} (hi : i ≤ j) (h : d * k + j = m) (x : H j) :
    S.coord hs i m (tPow t j m x) = S.coord hs i j x := by
  by_cases h' : ∃ l, d * l + i = j
  · obtain ⟨l, hl⟩ := h'
    conv_lhs => rw [← S.sum_coord hs j x]
    rw [map_sum, map_sum, sum_eq_single i]
    · rw [tPow_tPow t S.pos hi h, (S.coord_tPow_s hs (i := i) (k := k + l)
        (by rw [Nat.mul_add]; omega) _).2]
    · intro i' hi' hne
      rw [tPow_tPow t S.pos (Nat.lt_succ_iff.1 (mem_range.1 hi')) h]
      by_cases hl' : ∃ l, d * l + i' = j
      · obtain ⟨l', hl'⟩ := hl'
        exact (S.coord_tPow_s hs (k := k + l') (by rw [Nat.mul_add]; omega) _).1 hne.symm
      · rw [S.coord_eq_zero hs hl', map_zero, map_zero, map_zero]
    · exact fun h' => absurd (mem_range.2 (by omega)) h'
  · rw [S.coord_eq_zero hs h', S.coord_eq_zero hs]
    rintro ⟨l, hl⟩
    have hkl : k ≤ l := le_of_mul_le_mul_left (by omega : d * k ≤ d * l) S.pos
    exact h' ⟨l - k, by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left d hkl; omega⟩

/-- The coordinates of `tᵏ x` in the degrees above the degree of `x` are zero. -/
theorem coord_tPow_of_lt {i j m : ℕ} (hi : j < i) (x : H j) :
    S.coord hs i m (tPow t j m x) = 0 := by
  by_cases h : ∃ k, d * k + j = m
  · obtain ⟨k, hk⟩ := h
    conv_lhs => rw [← S.sum_coord hs j x]
    rw [map_sum, map_sum]
    refine sum_eq_zero fun i' hi' => ?_
    have hi'' := Nat.lt_succ_iff.1 (mem_range.1 hi')
    rw [tPow_tPow t S.pos hi'' hk]
    by_cases hl' : ∃ l, d * l + i' = j
    · obtain ⟨l', hl'⟩ := hl'
      exact (S.coord_tPow_s hs (k := k + l') (by rw [Nat.mul_add]; omega) _).1 (by omega)
    · rw [S.coord_eq_zero hs hl', map_zero, map_zero, map_zero]
  · rw [tPow_eq_zero t h, LinearMap.zero_apply, map_zero]

end Coordinates

end IsGysinSequence

end TopComb.GysinModules
