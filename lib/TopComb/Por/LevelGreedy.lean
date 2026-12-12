module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Maximal level assignments

Let `E ⊆ ℕ` be a finite set colored by `c : ℕ → Fin r`. A *level assignment* with levels
`0, …, t` gives each element of `E` a level so that every level `v` contains one element of
each color except one, the *missing* color `z v` (`Valid`). Such an assignment exists if and only
if `|E| = (r - 1)(t + 1)` and every color class has at most `t + 1` elements (`Good`). For a
weight `w : ℕ → ℕ` growing fast enough along `E` (`SI`: `(t + 1) ∑_{j < p} w j < w p`), the
weight `∑ lv i * w i` of an assignment is largest for the *greedy* assignment `glv`:

* the top level `t` misses the color `beta c E t`: among the classes with at most `t` elements
  (the *deficient* classes, which must miss some level), the one with the smallest maximum (an
  empty class counts as smallest);
* the top level consists of the maxima of all other classes (`topOf`);
* the remaining levels are filled recursively on what is left.

`gz c t E` is the pattern of missing colors computed by this recursion, and the greedy assignment
`glv c t E` is its *placement*: `place c t E z` fills each class increasingly into the levels
where its color is present. Every assignment with missing colors `z` has weight at most that of
the placement of `z` (`weight_le_place`), and the placement of `z`
has weight at most that of the greedy placement: if `z t ≠ beta`, switching the missing colors
of the top level and of a level missing `beta` gains the maximum of the class `z t`, which
outweighs everything the class `beta` loses (`exists_switch`). Main result:
`weight_le_glv`.

This is the combinatorial core of the leading-term computation for the stretched moment curve
(Pór, arXiv:1805.07197, §§6–7, in the case where the top coordinate dominates).
-/

noncomputable section

open Finset

namespace TopComb

namespace LevelGreedy

/-! ### Definitions -/

/-- The number of elements of `A` above `i`. -/
def abv (A : Finset ℕ) (i : ℕ) : ℕ := #{j ∈ A | i < j}

/-- The `k` largest elements of `A`. -/
def upper (k : ℕ) (A : Finset ℕ) : Finset ℕ := {i ∈ A | abv A i < k}

/-- The sum of the weights of the elements of `X`. -/
def wsum (w : ℕ → ℕ) (X : Finset ℕ) : ℕ := ∑ i ∈ X, w i

variable {r : ℕ} (c : ℕ → Fin r)

/-- The class of color `m` in `E`. -/
def cls (E : Finset ℕ) (m : Fin r) : Finset ℕ := {i ∈ E | c i = m}

/-- The number of elements of the class of `i` in `E` above `i`. -/
def ab (E : Finset ℕ) (i : ℕ) : ℕ := abv (cls c E (c i)) i

/-- `0` for an empty class, the maximum plus one otherwise. -/
def key (E : Finset ℕ) (m : Fin r) : ℕ := (cls c E m).sup (· + 1)

/-- The deficient classes for the levels `0, …, t`: at most `t` elements. -/
def defic (E : Finset ℕ) (t : ℕ) : Finset (Fin r) := {m | #(cls c E m) ≤ t}

/-- The deficient classes of smallest `key`. -/
def betaSet (E : Finset ℕ) (t : ℕ) : Finset (Fin r) :=
  {m ∈ defic c E t | ∀ m' ∈ defic c E t, key c E m ≤ key c E m'}

/-- The color missing from the top level `t` of the greedy assignment. -/
def beta (E : Finset ℕ) (t : ℕ) : Fin r :=
  if h : (betaSet c E t).Nonempty then (betaSet c E t).min' h else c 0

/-- The maxima of all classes except the class `m`. -/
def topOf (E : Finset ℕ) (m : Fin r) : Finset ℕ := {i ∈ E | c i ≠ m ∧ ab c E i = 0}

/-- The missing colors of the greedy assignment with levels `0, …, t`. -/
def gz : ℕ → Finset ℕ → ℕ → Fin r
  | 0, E, _ => beta c E 0
  | t + 1, E, s =>
    if s = t + 1 then beta c E (t + 1) else gz t (E \ topOf c E (beta c E (t + 1))) s

/-- The number of levels in `u, …, t` where the color `m` is present. -/
def cnt (z : ℕ → Fin r) (t : ℕ) (m : Fin r) (u : ℕ) : ℕ := #{v ∈ Icc u t | z v ≠ m}

/-- The placement of `E` for the missing colors `z`: each class goes increasingly into the
levels where its color is present. -/
def place (t : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) (i : ℕ) : ℕ :=
  #{u ∈ Icc 1 t | ab c E i < cnt z t (c i) u}

/-- The greedy level assignment. -/
def glv (t : ℕ) (E : Finset ℕ) : ℕ → ℕ := place c t E (gz c t E)

/-- The weight of a level assignment. -/
def weight (w : ℕ → ℕ) (E : Finset ℕ) (lv : ℕ → ℕ) : ℕ := ∑ i ∈ E, lv i * w i

/-- `lv` is a level assignment of `E` with levels `0, …, t` and missing colors `z`. -/
def Valid (t : ℕ) (E : Finset ℕ) (lv : ℕ → ℕ) (z : ℕ → Fin r) : Prop :=
  (∀ i ∈ E, lv i ≤ t) ∧
    ∀ v ≤ t, ∀ m, #{i ∈ E | c i = m ∧ lv i = v} = if z v = m then 0 else 1

/-- `z` is a pattern of missing colors for `E`: the color `m` is missing from exactly
`t + 1 - |cls m|` of the levels `0, …, t`. -/
def ValidZ (t : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) : Prop :=
  ∀ m, #{v ∈ range (t + 1) | z v = m} + #(cls c E m) = t + 1

/-- `E` admits level assignments with levels `0, …, t`: `|E| = (r - 1)(t + 1)` and every class
has at most `t + 1` elements. -/
def Good (t : ℕ) (E : Finset ℕ) : Prop :=
  #E + (t + 1) = r * (t + 1) ∧ ∀ m, #(cls c E m) ≤ t + 1

/-- The weights grow fast along `E`: `(t + 1) ∑_{j ∈ E, j < p} w j < w p`. -/
def SI (w : ℕ → ℕ) (t : ℕ) (E : Finset ℕ) : Prop :=
  ∀ p ∈ E, (t + 1) * ∑ j ∈ E with j < p, w j < w p

/-! ### The `k` largest elements -/

theorem abv_lt_abv {A : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j ∈ A) : abv A j < abv A i := by
  unfold abv
  refine card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hk ⊢
    exact ⟨hk.1, hij.trans hk.2⟩
  · have := h (mem_filter.2 ⟨hj, hij⟩)
    simp at this

theorem abv_injOn (A : Finset ℕ) : Set.InjOn (abv A) A := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (abv_lt_abv hij hj).ne'
  · rfl
  · exact absurd h (abv_lt_abv hij hi).ne

theorem abv_lt_card {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) : abv A i < #A :=
  card_lt_card ⟨filter_subset _ _, fun h => by simpa using h hi⟩

theorem image_abv (A : Finset ℕ) : A.image (abv A) = range #A := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (abv_lt_card hi)
  · rw [card_image_of_injOn (abv_injOn A), card_range]

theorem card_upper {k : ℕ} {A : Finset ℕ} (hk : k ≤ #A) : #(upper k A) = k := by
  unfold upper
  have h := filter_image (s := A) (f := abv A) (p := (· < k))
  rw [← card_image_of_injOn ((abv_injOn A).mono (filter_subset _ _)), ← h, image_abv]
  rw [show (range #A).filter (· < k) = range k by ext; simp; omega, card_range]

theorem upper_mono {k k' : ℕ} (h : k ≤ k') (A : Finset ℕ) : upper k A ⊆ upper k' A :=
  fun i hi => by
    simp only [upper, mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩

theorem upper_subset (k : ℕ) (A : Finset ℕ) : upper k A ⊆ A := filter_subset _ _

theorem upper_zero (A : Finset ℕ) : upper 0 A = ∅ := by
  ext; simp [upper]

theorem abv_max' {A : Finset ℕ} (h : A.Nonempty) : abv A (A.max' h) = 0 := by
  unfold abv
  rw [card_eq_zero, filter_eq_empty_iff]
  intro j hj
  exact not_lt.2 (le_max' A j hj)

theorem upper_one {A : Finset ℕ} (h : A.Nonempty) : upper 1 A = {A.max' h} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨max'_mem A h, by rw [abv_max']; omega⟩,
    fun i hi => ?_⟩
  simp only [upper, mem_filter, Nat.lt_one_iff] at hi
  by_contra hne
  have := abv_lt_abv (lt_of_le_of_ne (le_max' A i hi.1) hne) (max'_mem A h)
  omega

theorem lt_of_mem_upper {k : ℕ} {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hi' : i ∉ upper k A)
    (hj : j ∈ upper k A) : i < j := by
  simp only [upper, mem_filter, not_and, not_lt] at hi' hj
  have h1 := hi' hi
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h | rfl
  · have := abv_lt_abv h hi
    omega
  · omega

theorem wsum_mono {w : ℕ → ℕ} {X Y : Finset ℕ} (h : X ⊆ Y) : wsum w X ≤ wsum w Y :=
  sum_le_sum_of_subset h

/-- Among subsets of `A` of a given size, the `k` largest elements have the largest weight. -/
theorem wsum_le_upper {w : ℕ → ℕ} {A X : Finset ℕ} (hXA : X ⊆ A)
    (hw : ∀ i ∈ A, ∀ j ∈ A, i ≤ j → w i ≤ w j) : wsum w X ≤ wsum w (upper #X A) := by
  set T := upper #X A with hT
  have hTcard : #T = #X := card_upper (card_le_card hXA)
  have hcard : #(X \ T) = #(T \ X) := by
    have h1 := card_sdiff_add_card_inter X T
    have h2 := card_sdiff_add_card_inter T X
    rw [inter_comm] at h2
    omega
  have hlt : ∀ i ∈ X \ T, ∀ j ∈ T \ X, i < j := fun i hi j hj =>
    lt_of_mem_upper (hXA (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2 (mem_sdiff.1 hj).1
  have key : wsum w (X \ T) ≤ wsum w (T \ X) := by
    rcases (X \ T).eq_empty_or_nonempty with h | h
    · simp [wsum, h]
    · obtain ⟨i0, hi0, hmax⟩ := exists_max_image (X \ T) w h
      calc wsum w (X \ T) ≤ #(X \ T) • w i0 := sum_le_card_nsmul _ _ _ hmax
        _ = #(T \ X) • w i0 := by rw [hcard]
        _ ≤ wsum w (T \ X) := card_nsmul_le_sum _ _ _ fun j hj =>
            hw _ (hXA (mem_sdiff.1 hi0).1) _ (upper_subset _ _ (mem_sdiff.1 hj).1)
              (hlt i0 hi0 j hj).le
  have e1 : wsum w X = wsum w (X \ T) + wsum w (X ∩ T) := by
    unfold wsum
    rw [add_comm, sum_inter_add_sum_sdiff]
  have e2 : wsum w T = wsum w (T \ X) + wsum w (X ∩ T) := by
    unfold wsum
    rw [inter_comm, add_comm, sum_inter_add_sum_sdiff]
  omega

/-! ### Classes, maxima and the greedy choice -/

variable {c}

theorem mem_cls {E : Finset ℕ} {m : Fin r} {i : ℕ} : i ∈ cls c E m ↔ i ∈ E ∧ c i = m :=
  mem_filter

theorem cls_subset (E : Finset ℕ) (m : Fin r) : cls c E m ⊆ E := filter_subset _ _

theorem sum_card_cls (E : Finset ℕ) : ∑ m, #(cls c E m) = #E :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

theorem ab_eq_zero_iff {E : Finset ℕ} {i : ℕ} :
    ab c E i = 0 ↔ ∀ j ∈ E, c j = c i → j ≤ i := by
  simp only [ab, abv, card_eq_zero, filter_eq_empty_iff, mem_cls, not_lt, and_imp]

theorem key_eq_zero_iff {E : Finset ℕ} {m : Fin r} : key c E m = 0 ↔ cls c E m = ∅ := by
  constructor
  · intro h
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have := le_sup (f := (· + 1)) hi
    simp only [key] at h
    omega
  · intro h
    rw [key, h, sup_empty]
    rfl

theorem le_key {E : Finset ℕ} {m : Fin r} {i : ℕ} (hi : i ∈ cls c E m) : i + 1 ≤ key c E m :=
  le_sup (f := (· + 1)) hi

theorem key_eq_max {E : Finset ℕ} {m : Fin r} (h : (cls c E m).Nonempty) :
    key c E m = (cls c E m).max' h + 1 := by
  refine le_antisymm (Finset.sup_le fun i hi => by simpa using le_max' _ i hi)
    (le_key (max'_mem _ h))

theorem key_congr {E E' : Finset ℕ} {m : Fin r} (h : cls c E m = cls c E' m) :
    key c E m = key c E' m := by
  rw [key, key, h]

theorem lt_of_key_le {E : Finset ℕ} {m m' : Fin r} (hmm : m ≠ m')
    (h' : (cls c E m').Nonempty) (hk : key c E m ≤ key c E m') {i : ℕ} (hi : i ∈ cls c E m) :
    i < (cls c E m').max' h' := by
  have h1 := le_key hi
  rw [key_eq_max h'] at hk
  refine lt_of_le_of_ne (by omega) fun h => hmm ?_
  have := (mem_cls.1 (max'_mem _ h')).2
  rw [← h] at this
  exact (mem_cls.1 hi).2.symm.trans this

theorem mem_betaSet_of_nonempty {E : Finset ℕ} {t : ℕ} (h : (defic c E t).Nonempty) :
    (betaSet c E t).Nonempty := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image (defic c E t) (key c E) h
  exact ⟨m, mem_filter.2 ⟨hm, hmin⟩⟩

theorem beta_mem {E : Finset ℕ} {t : ℕ} (h : (defic c E t).Nonempty) :
    beta c E t ∈ betaSet c E t := by
  unfold beta
  split_ifs with h'
  · exact min'_mem _ _
  · exact absurd (mem_betaSet_of_nonempty h) h'

theorem beta_defic {E : Finset ℕ} {t : ℕ} (h : (defic c E t).Nonempty) :
    #(cls c E (beta c E t)) ≤ t := by
  have := (mem_filter.1 (beta_mem h)).1
  simpa [defic] using this

theorem key_beta_le {E : Finset ℕ} {t : ℕ} (h : (defic c E t).Nonempty) {m : Fin r}
    (hm : #(cls c E m) ≤ t) : key c E (beta c E t) ≤ key c E m :=
  (mem_filter.1 (beta_mem h)).2 m (by simpa [defic] using hm)

/-- The greedy choice depends only on the deficient classes and their keys. -/
theorem beta_congr {E E' : Finset ℕ} {t t' : ℕ}
    (hD : ∀ m, #(cls c E m) ≤ t ↔ #(cls c E' m) ≤ t')
    (hK : ∀ m, #(cls c E m) ≤ t → key c E m = key c E' m) : beta c E t = beta c E' t' := by
  have hS : betaSet c E t = betaSet c E' t' := by
    ext m
    simp only [betaSet, defic, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hm, h⟩
      refine ⟨(hD m).1 hm, fun m' hm' => ?_⟩
      rw [← hK m hm, ← hK m' ((hD m').2 hm')]
      exact h m' ((hD m').2 hm')
    · rintro ⟨hm, h⟩
      refine ⟨(hD m).2 hm, fun m' hm' => ?_⟩
      rw [hK m ((hD m).2 hm), hK m' hm']
      exact h m' ((hD m').1 hm')
  unfold beta
  simp only [hS]

/-- A deficient class whose key is smaller than that of every other deficient class is the
greedy choice. -/
theorem beta_eq {E : Finset ℕ} {t : ℕ} {m : Fin r} (hm : #(cls c E m) ≤ t)
    (h : ∀ m', m' ≠ m → #(cls c E m') ≤ t → key c E m < key c E m') : beta c E t = m := by
  have hD : (defic c E t).Nonempty := ⟨m, by simpa [defic] using hm⟩
  have hb := beta_mem hD
  by_contra hne
  have h1 := h _ hne (beta_defic hD)
  have h2 := key_beta_le hD hm
  omega

/-! ### Counting under `Good` -/

theorem defic_nonempty {E : Finset ℕ} {t : ℕ} (hG : Good c t E) : (defic c E t).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
  have hall : ∀ m, t + 1 ≤ #(cls c E m) := fun m => by
    have := h m
    simp [defic] at this
    omega
  have := sum_le_sum fun m (_ : m ∈ univ) => hall m
  rw [sum_card_cls, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  have := hG.1
  omega

/-- Under `Good`, at most one class is empty. -/
theorem eq_of_cls_empty {E : Finset ℕ} {t : ℕ} (hG : Good c t E) {m m' : Fin r}
    (hm : cls c E m = ∅) (hm' : cls c E m' = ∅) : m = m' := by
  by_contra hne
  have h1 : ∑ x ∈ (univ.erase m).erase m', #(cls c E x) ≤ #((univ.erase m).erase m') * (t + 1) :=
    by simpa using sum_le_card_nsmul _ _ _ fun x _ => hG.2 x
  have h2 : ∑ x, #(cls c E x) = ∑ x ∈ (univ.erase m).erase m', #(cls c E x) := by
    rw [← add_sum_erase _ _ (mem_univ m), ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne,
      mem_univ m'⟩), hm, hm', card_empty, zero_add, zero_add]
  rw [sum_card_cls] at h2
  have h3 : #((univ.erase m).erase m') + 2 = r := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, mem_univ m'⟩),
      card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin]
    have : 2 ≤ r := by
      have : (Finset.univ : Finset (Fin r)).card ≥ ({m, m'} : Finset (Fin r)).card :=
        card_le_card (subset_univ _)
      rw [card_univ, Fintype.card_fin, card_pair hne] at this
      exact this
    omega
  have h4 := hG.1
  rw [← h3, add_mul] at h4
  omega

/-- Under `Good`, every class other than the greedy choice is nonempty. -/
theorem cls_nonempty {E : Finset ℕ} {t : ℕ} (hG : Good c t E) {m : Fin r}
    (hm : m ≠ beta c E t) : (cls c E m).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro he
  have hD := defic_nonempty hG
  have h1 : key c E (beta c E t) ≤ key c E m :=
    key_beta_le hD (by rw [he, card_empty]; exact Nat.zero_le _)
  rw [key_eq_zero_iff.2 he, Nat.le_zero, key_eq_zero_iff] at h1
  exact hm (eq_of_cls_empty hG he h1)

/-! ### The maxima of the classes -/

theorem abv_eq_zero_iff {A : Finset ℕ} (h : A.Nonempty) {i : ℕ} (hi : i ∈ A) :
    abv A i = 0 ↔ i = A.max' h := by
  constructor
  · intro h0
    by_contra hne
    have := abv_lt_abv (lt_of_le_of_ne (le_max' A i hi) hne) (max'_mem A h)
    omega
  · rintro rfl
    exact abv_max' h

theorem ab_max' {E : Finset ℕ} {m : Fin r} (h : (cls c E m).Nonempty) :
    ab c E ((cls c E m).max' h) = 0 := by
  have hc : c ((cls c E m).max' h) = m := (mem_cls.1 (max'_mem _ h)).2
  unfold ab
  rw [hc]
  exact abv_max' h

theorem abv_erase {A : Finset ℕ} {M i : ℕ} (hM : M ∈ A) (hi : i < M) :
    abv (A.erase M) i + 1 = abv A i := by
  unfold abv
  have h1 : {j ∈ A.erase M | i < j} = {j ∈ A | i < j}.erase M := by
    ext j
    simp only [mem_filter, mem_erase]
    tauto
  rw [h1, card_erase_add_one (mem_filter.2 ⟨hM, hi⟩)]

theorem mem_topOf {E : Finset ℕ} {m : Fin r} {i : ℕ} :
    i ∈ topOf c E m ↔ i ∈ E ∧ c i ≠ m ∧ ab c E i = 0 := mem_filter

theorem topOf_subset (E : Finset ℕ) (m : Fin r) : topOf c E m ⊆ E := filter_subset _ _

/-- The elements of `topOf c E m` of color `m' ≠ m` are the maximum of the class `m'`. -/
theorem filter_topOf {E : Finset ℕ} {m m' : Fin r} (hm : m' ≠ m) (h : (cls c E m').Nonempty) :
    {i ∈ topOf c E m | c i = m'} = {(cls c E m').max' h} := by
  ext i
  simp only [mem_filter, mem_topOf, mem_singleton]
  constructor
  · rintro ⟨⟨hi, -, h0⟩, rfl⟩
    exact (abv_eq_zero_iff h (mem_cls.2 ⟨hi, rfl⟩)).1 h0
  · rintro rfl
    have hm' := max'_mem _ h
    have hc := (mem_cls.1 hm').2
    refine ⟨⟨(mem_cls.1 hm').1, by rw [hc]; exact hm, ab_max' h⟩, hc⟩

theorem filter_topOf_self (E : Finset ℕ) (m : Fin r) : {i ∈ topOf c E m | c i = m} = ∅ := by
  ext i
  simp only [mem_filter, mem_topOf, notMem_empty, iff_false]
  rintro ⟨⟨-, h, -⟩, h'⟩
  exact h h'

theorem cls_sdiff_topOf_self (E : Finset ℕ) (m : Fin r) :
    cls c (E \ topOf c E m) m = cls c E m := by
  ext i
  simp only [mem_cls, mem_sdiff, mem_topOf]
  constructor
  · rintro ⟨⟨hi, -⟩, h⟩
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    exact ⟨⟨hi, fun h' => h'.2.1 h⟩, h⟩

theorem cls_sdiff_topOf {E : Finset ℕ} {m m' : Fin r} (hm : m' ≠ m)
    (h : (cls c E m').Nonempty) :
    cls c (E \ topOf c E m) m' = (cls c E m').erase ((cls c E m').max' h) := by
  ext i
  have := filter_topOf hm h
  rw [Finset.ext_iff] at this
  have hi := this i
  simp only [mem_filter, mem_singleton] at hi
  simp only [mem_cls, mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨hE, hY⟩, hc⟩
    exact ⟨fun h' => hY (hi.2 h').1, hE, hc⟩
  · rintro ⟨hne, hE, hc⟩
    exact ⟨⟨hE, fun hY => hne (hi.1 ⟨hY, hc⟩)⟩, hc⟩

theorem card_cls_sdiff_topOf {E : Finset ℕ} {m m' : Fin r} (h : m' ≠ m → (cls c E m').Nonempty) :
    #(cls c (E \ topOf c E m) m') + (if m' = m then 0 else 1) = #(cls c E m') := by
  by_cases hm : m' = m
  · subst hm
    rw [cls_sdiff_topOf_self, ite_eq_left rfl, add_zero]
  · rw [cls_sdiff_topOf hm (h hm), ite_eq_right hm, card_erase_of_mem (max'_mem _ _)]
    have := card_pos.2 (h hm)
    omega

theorem card_filter_topOf {E : Finset ℕ} {m m' : Fin r} (h : m' ≠ m → (cls c E m').Nonempty) :
    #{i ∈ topOf c E m | c i = m'} = if m' = m then 0 else 1 := by
  by_cases hm : m' = m
  · subst hm
    rw [filter_topOf_self, ite_eq_left rfl, card_empty]
  · rw [filter_topOf hm (h hm), ite_eq_right hm, card_singleton]

/-- Removing the maxima of the classes other than `m` lowers the count above `i` by one in
those classes. -/
theorem ab_sdiff_topOf {E : Finset ℕ} {m : Fin r} {i : ℕ} (hi : i ∈ E) (hY : i ∉ topOf c E m) :
    ab c (E \ topOf c E m) i + (if c i = m then 0 else 1) = ab c E i := by
  unfold ab
  by_cases hm : c i = m
  · rw [hm, cls_sdiff_topOf_self, ite_eq_left rfl, add_zero]
  · have hne : (cls c E (c i)).Nonempty := ⟨i, mem_cls.2 ⟨hi, rfl⟩⟩
    rw [cls_sdiff_topOf hm hne, ite_eq_right hm]
    have hiA : i ∈ cls c E (c i) := mem_cls.2 ⟨hi, rfl⟩
    have hlt : i < (cls c E (c i)).max' hne := by
      refine lt_of_le_of_ne (le_max' _ i hiA) fun h => hY (mem_topOf.2 ⟨hi, hm, ?_⟩)
      rw [h]
      exact ab_max' hne
    exact abv_erase (max'_mem _ hne) hlt

/-! ### Patterns of missing colors -/

theorem card_filter_range_succ (z : ℕ → Fin r) (t : ℕ) (m : Fin r) :
    #{v ∈ range (t + 2) | z v = m} = #{v ∈ range (t + 1) | z v = m} +
      if z (t + 1) = m then 1 else 0 := by
  rw [range_add_one (n := t + 1), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem sum_card_filter_eq (z : ℕ → Fin r) (t : ℕ) :
    ∑ m, #{v ∈ range (t + 1) | z v = m} = t + 1 := by
  rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_range]

theorem good_of_validZ {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (h : ValidZ c t E z) :
    Good c t E := by
  refine ⟨?_, fun m => by have := h m; omega⟩
  have := sum_congr rfl fun m (_ : m ∈ univ) => h m
  rw [sum_add_distrib, sum_card_filter_eq, sum_card_cls, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at this
  omega

theorem cls_nonempty_of_validZ {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (h : ValidZ c t E z)
    {m : Fin r} (hm : m ≠ z t) : (cls c E m).Nonempty := by
  rw [← card_pos]
  have h1 := h m
  have h2 : #{v ∈ range (t + 1) | z v = m} ≤ t := by
    have : {v ∈ range (t + 1) | z v = m} ⊆ (range (t + 1)).erase t := fun v hv => by
      simp only [mem_filter, mem_range] at hv
      exact mem_erase.2 ⟨fun h => hm (h ▸ hv.2).symm, mem_range.2 hv.1⟩
    have := card_le_card this
    rwa [card_erase_of_mem (by simp), card_range, Nat.add_sub_cancel] at this
  omega

/-- Removing the top level of the placement leaves a pattern for the remaining levels. -/
theorem validZ_step {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (h : ValidZ c (t + 1) E z) :
    ValidZ c t (E \ topOf c E (z (t + 1))) z := by
  intro m
  have h1 := h m
  have h2 := card_cls_sdiff_topOf (c := c) (E := E) (m := z (t + 1)) (m' := m)
    fun hm => cls_nonempty_of_validZ h hm
  rw [card_filter_range_succ] at h1
  split_ifs at h1 h2 with h3 h4 h4
  · omega
  · exact absurd h3.symm h4
  · exact absurd h4.symm h3
  · omega

theorem good_step {t : ℕ} {E : Finset ℕ} (hG : Good c (t + 1) E) :
    Good c t (E \ topOf c E (beta c E (t + 1))) := by
  have hD := defic_nonempty hG
  refine ⟨?_, fun m => ?_⟩
  · have h1 := sum_congr rfl fun m (_ : m ∈ univ) =>
      card_cls_sdiff_topOf (c := c) (E := E) (m := beta c E (t + 1)) (m' := m)
        fun hm => cls_nonempty hG hm
    rw [sum_add_distrib, sum_card_cls, sum_card_cls, sum_ite, sum_const_zero, zero_add,
      sum_const, smul_eq_mul, mul_one, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at h1
    have h2 := hG.1
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; exact (beta c E (t + 1)).elim0
      · exact h
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    rw [add_mul, one_mul, Nat.mul_succ] at h2
    rw [add_mul, one_mul]
    omega
  · have h1 := card_cls_sdiff_topOf (c := c) (E := E) (m := beta c E (t + 1)) (m' := m)
      fun hm => cls_nonempty hG hm
    have h2 := hG.2 m
    split_ifs at h1 with hm
    · subst hm
      have := beta_defic hD
      omega
    · omega

/-- The greedy pattern is a pattern of missing colors. -/
theorem validZ_gz : ∀ (t : ℕ) (E : Finset ℕ), Good c t E → ValidZ c t E (gz c t E) := by
  intro t
  induction t with
  | zero =>
    intro E hG m
    have hD := defic_nonempty hG
    simp only [gz, zero_add, range_one]
    by_cases hm : beta c E 0 = m
    · subst hm
      rw [filter_singleton, ite_eq_left rfl, card_singleton]
      have := beta_defic hD
      omega
    · rw [filter_singleton, ite_eq_right hm, card_empty, zero_add]
      have := card_pos.2 (cls_nonempty hG (Ne.symm hm))
      have := hG.2 m
      omega
  | succ t ih =>
    intro E hG m
    have h1 := ih _ (good_step hG) m
    have h2 := card_cls_sdiff_topOf (c := c) (E := E) (m := beta c E (t + 1)) (m' := m)
      fun hm => cls_nonempty hG hm
    have h3 : #{v ∈ range (t + 2) | gz c (t + 1) E v = m} =
        #{v ∈ range (t + 1) | gz c t (E \ topOf c E (beta c E (t + 1))) v = m} +
          if beta c E (t + 1) = m then 1 else 0 := by
      rw [card_filter_range_succ]
      congr 2
      · refine filter_congr fun v hv => ?_
        rw [mem_range] at hv
        simp only [gz, ite_eq_right (by omega : v ≠ t + 1)]
      · simp [gz]
    rw [h3]
    by_cases hm : beta c E (t + 1) = m
    · rw [ite_eq_left hm]
      rw [ite_eq_left hm.symm] at h2
      omega
    · rw [ite_eq_right hm]
      rw [ite_eq_right (Ne.symm hm)] at h2
      omega

/-! ### The placement of a pattern -/

theorem Icc_succ_right {u t : ℕ} (hu : u ≤ t + 1) : Icc u (t + 1) = insert (t + 1) (Icc u t) := by
  ext v
  simp only [mem_Icc, mem_insert]
  omega

theorem cnt_succ (z : ℕ → Fin r) {t u : ℕ} (hu : u ≤ t + 1) (m : Fin r) :
    cnt z (t + 1) m u = cnt z t m u + if z (t + 1) = m then 0 else 1 := by
  unfold cnt
  rw [Icc_succ_right hu, filter_insert]
  by_cases h : z (t + 1) = m
  · rw [ite_eq_right (fun h' => h' h), ite_eq_left h, add_zero]
  · rw [ite_eq_left h, ite_eq_right h, card_insert_of_notMem (by simp)]

theorem cnt_top (z : ℕ → Fin r) (t : ℕ) (m : Fin r) : cnt z t m (t + 1) = 0 := by
  unfold cnt
  rw [Icc_eq_empty (by omega), filter_empty, card_empty]

theorem cnt_anti (z : ℕ → Fin r) (t : ℕ) (m : Fin r) {u u' : ℕ} (h : u ≤ u') :
    cnt z t m u' ≤ cnt z t m u :=
  card_le_card fun v hv => by
    simp only [mem_filter, mem_Icc] at hv ⊢
    exact ⟨⟨by omega, hv.1.2⟩, hv.2⟩

theorem cnt_congr {z z' : ℕ → Fin r} {t u : ℕ} (h : ∀ v, u ≤ v → v ≤ t → z v = z' v)
    (m : Fin r) : cnt z t m u = cnt z' t m u := by
  unfold cnt
  congr 1
  refine filter_congr fun v hv => ?_
  rw [mem_Icc] at hv
  rw [h v hv.1 hv.2]

theorem place_le (c : ℕ → Fin r) (t : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) (i : ℕ) :
    place c t E z i ≤ t := by
  unfold place
  calc _ ≤ #(Icc 1 t) := card_filter_le _ _
    _ = t := by simp

/-- For an antitone condition on the levels `1, …, t`, the levels satisfying it are the first
ones. -/
theorem le_card_filter_iff {t : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ u u', 1 ≤ u → u ≤ u' → P u' → P u) {u : ℕ} (hu : 1 ≤ u) (hut : u ≤ t) :
    u ≤ #{v ∈ Icc 1 t | P v} ↔ P u := by
  constructor
  · intro h
    by_contra hPu
    have : {v ∈ Icc 1 t | P v} ⊆ Icc 1 (u - 1) := fun v hv => by
      simp only [mem_filter, mem_Icc] at hv ⊢
      refine ⟨hv.1.1, ?_⟩
      by_contra hv'
      exact hPu (hP u v hu (by omega) hv.2)
    have := card_le_card this
    simp at this
    omega
  · intro hPu
    have : Icc 1 u ⊆ {v ∈ Icc 1 t | P v} := fun v hv => by
      simp only [mem_filter, mem_Icc] at hv ⊢
      exact ⟨⟨hv.1, by omega⟩, hP v u hv.1 hv.2 hPu⟩
    have := card_le_card this
    simpa using this

theorem le_place_iff {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {i u : ℕ} (hu : 1 ≤ u)
    (hut : u ≤ t) : u ≤ place c t E z i ↔ ab c E i < cnt z t (c i) u :=
  le_card_filter_iff (fun _ _ _ h h' => lt_of_lt_of_le h' (cnt_anti z t _ h)) hu hut

theorem place_congr {t : ℕ} {E : Finset ℕ} {z z' : ℕ → Fin r}
    (h : ∀ v, 1 ≤ v → v ≤ t → z v = z' v) (i : ℕ) : place c t E z i = place c t E z' i := by
  unfold place
  congr 1
  refine filter_congr fun u hu => ?_
  rw [mem_Icc] at hu
  rw [cnt_congr fun v hv hvt => h v (by omega) hvt]

/-- The top level of a placement consists of the maxima of the classes present there. -/
theorem place_succ {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {i : ℕ} (hi : i ∈ E) :
    place c (t + 1) E z i = if i ∈ topOf c E (z (t + 1)) then t + 1 else
      place c t (E \ topOf c E (z (t + 1))) z i := by
  split_ifs with hY
  · rw [mem_topOf] at hY
    unfold place
    rw [filter_true_of_mem fun u hu => ?_]
    · simp
    · rw [mem_Icc] at hu
      rw [hY.2.2, cnt_succ z hu.2, ite_eq_right (Ne.symm hY.2.1)]
      omega
  · have hab := ab_sdiff_topOf hi hY
    unfold place
    rw [Icc_succ_right (by omega : 1 ≤ t + 1), filter_insert, ite_eq_right]
    · congr 1
      refine filter_congr fun u hu => ?_
      rw [mem_Icc] at hu
      rw [cnt_succ z (by omega)]
      split_ifs at hab ⊢ <;> omega
    · rw [cnt_succ z le_rfl, cnt_top]
      by_cases h1 : c i = z (t + 1)
      · rw [ite_eq_left h1] at hab
        rw [ite_eq_left h1.symm]
        omega
      · rw [ite_eq_right h1] at hab
        rw [ite_eq_right (Ne.symm h1)]
        have : ab c E i ≠ 0 := fun h0 => hY (mem_topOf.2 ⟨hi, h1, h0⟩)
        omega

/-- The placement of a pattern is a level assignment. -/
theorem valid_place : ∀ (t : ℕ) (E : Finset ℕ) (z : ℕ → Fin r), ValidZ c t E z →
    Valid c t E (place c t E z) z := by
  intro t
  induction t with
  | zero =>
    intro E z hz
    refine ⟨fun i _ => place_le c _ _ _ _, fun v hv m => ?_⟩
    obtain rfl : v = 0 := by omega
    have h1 := hz m
    have : {i ∈ E | c i = m ∧ place c 0 E z i = 0} = cls c E m := by
      ext i
      simp only [mem_filter, mem_cls]
      have := place_le c 0 E z i
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by omega⟩
    rw [this]
    simp only [zero_add, range_one, filter_singleton] at h1
    by_cases hm : z 0 = m
    · rw [ite_eq_left hm, card_singleton] at h1
      rw [ite_eq_left hm]
      omega
    · rw [ite_eq_right hm, card_empty] at h1
      rw [ite_eq_right hm]
      omega
  | succ t ih =>
    intro E z hz
    set Y := topOf c E (z (t + 1)) with hY
    have hrec := ih _ z (validZ_step hz)
    refine ⟨fun i _ => place_le c _ _ _ _, fun v hv m => ?_⟩
    rcases Nat.lt_or_ge v (t + 1) with hv' | hv'
    · have : {i ∈ E | c i = m ∧ place c (t + 1) E z i = v} =
          {i ∈ E \ Y | c i = m ∧ place c t (E \ Y) z i = v} := by
        ext i
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨hi, hc, hp⟩
          rw [place_succ hi] at hp
          split_ifs at hp with h
          · omega
          · exact ⟨⟨hi, h⟩, hc, hp⟩
        · rintro ⟨⟨hi, h⟩, hc, hp⟩
          rw [place_succ hi, ite_eq_right h]
          exact ⟨hi, hc, hp⟩
      rw [this]
      exact hrec.2 v (by omega) m
    · obtain rfl : v = t + 1 := by omega
      have : {i ∈ E | c i = m ∧ place c (t + 1) E z i = t + 1} = {i ∈ Y | c i = m} := by
        ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨hi, hc, hp⟩
          rw [place_succ hi] at hp
          split_ifs at hp with h
          · exact ⟨h, hc⟩
          · have := place_le c t (E \ topOf c E (z (t + 1))) z i
            omega
        · rintro ⟨h, hc⟩
          have hi := topOf_subset (c := c) E _ h
          exact ⟨hi, hc, by rw [place_succ hi, ite_eq_left h]⟩
      rw [this, card_filter_topOf fun hm => cls_nonempty_of_validZ hz hm]
      split_ifs <;> first | rfl | (exfalso; tauto)

/-- The greedy assignment is a level assignment with missing colors `gz`. -/
theorem valid_glv {t : ℕ} {E : Finset ℕ} (hG : Good c t E) :
    Valid c t E (glv c t E) (gz c t E) :=
  valid_place t E _ (validZ_gz t E hG)

theorem validZ_of_valid {t : ℕ} {E : Finset ℕ} {lv : ℕ → ℕ} {z : ℕ → Fin r}
    (h : Valid c t E lv z) : ValidZ c t E z := by
  intro m
  have h1 : #(cls c E m) = ∑ v ∈ range (t + 1), #{i ∈ cls c E m | lv i = v} :=
    card_eq_sum_card_fiberwise fun i hi => mem_range.2 (Nat.lt_succ_of_le
      (h.1 i (cls_subset E m hi)))
  have h2 : ∀ v ∈ range (t + 1), #{i ∈ cls c E m | lv i = v} = if z v = m then 0 else 1 :=
    fun v hv => by
      rw [← h.2 v (Nat.le_of_lt_succ (mem_range.1 hv)) m, cls, filter_filter]
  rw [sum_congr rfl h2, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul,
    mul_one] at h1
  have := card_filter_add_card_filter_not (s := range (t + 1)) (fun v => z v = m)
  rw [card_range] at this
  omega

/-! ### Weights -/

theorem weight_congr {w : ℕ → ℕ} {E : Finset ℕ} {lv lv' : ℕ → ℕ} (h : ∀ i ∈ E, lv i = lv' i) :
    weight w E lv = weight w E lv' :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem card_filter_Icc_le {t k : ℕ} (hk : k ≤ t) : #{u ∈ Icc 1 t | u ≤ k} = k := by
  have : {u ∈ Icc 1 t | u ≤ k} = Icc 1 k := by
    ext u
    simp only [mem_filter, mem_Icc]
    omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- The weight of an assignment as a sum over the levels `u ≥ 1` of the weights of the elements
on level `u` or higher, split by color. -/
theorem weight_eq_sum (w : ℕ → ℕ) {t : ℕ} {E : Finset ℕ} {lv : ℕ → ℕ}
    (h : ∀ i ∈ E, lv i ≤ t) :
    weight w E lv = ∑ u ∈ Icc 1 t, ∑ m, wsum w {i ∈ cls c E m | u ≤ lv i} := by
  have h1 : ∀ i ∈ E, lv i * w i = ∑ u ∈ Icc 1 t, if u ≤ lv i then w i else 0 := fun i hi => by
    rw [← sum_filter, sum_const, smul_eq_mul, card_filter_Icc_le (h i hi)]
  unfold weight
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, ← sum_fiberwise _ c]
  refine sum_congr rfl fun m _ => ?_
  unfold wsum cls
  rw [filter_filter, filter_filter]
  exact sum_congr (filter_congr fun i _ => and_comm) fun _ _ => rfl

theorem filter_le_place {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {m : Fin r} {u : ℕ}
    (hu : u ∈ Icc 1 t) :
    {i ∈ cls c E m | u ≤ place c t E z i} = upper (cnt z t m u) (cls c E m) := by
  rw [mem_Icc] at hu
  ext i
  simp only [mem_filter, upper]
  constructor
  · rintro ⟨hi, h⟩
    have hc := (mem_cls.1 hi).2
    rw [le_place_iff hu.1 hu.2, hc] at h
    refine ⟨hi, ?_⟩
    unfold ab at h
    rwa [hc] at h
  · rintro ⟨hi, h⟩
    have hc := (mem_cls.1 hi).2
    refine ⟨hi, ?_⟩
    rw [le_place_iff hu.1 hu.2, hc]
    unfold ab
    rwa [hc]

theorem weight_place (w : ℕ → ℕ) {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} :
    weight w E (place c t E z) = ∑ u ∈ Icc 1 t, ∑ m, wsum w (upper (cnt z t m u) (cls c E m)) := by
  rw [weight_eq_sum w fun i _ => place_le c t E z i]
  exact sum_congr rfl fun u hu => sum_congr rfl fun m _ => by rw [filter_le_place hu]

theorem mono_of_SI {w : ℕ → ℕ} {t : ℕ} {E : Finset ℕ} (h : SI w t E) :
    ∀ i ∈ E, ∀ j ∈ E, i ≤ j → w i ≤ w j := by
  intro i hi j hj hij
  rcases hij.lt_or_eq with hij | rfl
  · have h1 := h j hj
    have h2 : w i ≤ ∑ k ∈ E with k < j, w k :=
      single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hi, hij⟩)
    calc w i ≤ ∑ k ∈ E with k < j, w k := h2
      _ ≤ (t + 1) * ∑ k ∈ E with k < j, w k := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ w j := h1.le
  · exact le_rfl

theorem SI_mono {w : ℕ → ℕ} {t : ℕ} {E E' : Finset ℕ} (h : SI w (t + 1) E) (hE : E' ⊆ E) :
    SI w t E' := by
  intro p hp
  have h1 := h p (hE hp)
  have h2 : ∑ j ∈ E' with j < p, w j ≤ ∑ j ∈ E with j < p, w j :=
    sum_le_sum_of_subset (filter_subset_filter _ hE)
  calc (t + 1) * ∑ j ∈ E' with j < p, w j ≤ (t + 1 + 1) * ∑ j ∈ E with j < p, w j :=
        Nat.mul_le_mul (by omega) h2
    _ < w p := h1

theorem card_filter_le_lv {t : ℕ} {E : Finset ℕ} {lv : ℕ → ℕ} {z : ℕ → Fin r}
    (h : Valid c t E lv z) (m : Fin r) (u : ℕ) :
    #{i ∈ cls c E m | u ≤ lv i} = cnt z t m u := by
  rw [card_eq_sum_card_fiberwise (f := lv) (t := Icc u t) fun i hi => by
    simp only [coe_filter, Set.mem_ofPred_eq] at hi
    exact mem_Icc.2 ⟨hi.2, h.1 i (cls_subset E m hi.1)⟩]
  have : ∀ v ∈ Icc u t, #{i ∈ {i ∈ cls c E m | u ≤ lv i} | lv i = v} =
      if z v = m then 0 else 1 := fun v hv => by
    rw [mem_Icc] at hv
    rw [← h.2 v hv.2 m]
    congr 1
    ext i
    simp only [mem_filter, mem_cls]
    constructor
    · rintro ⟨⟨⟨hi, hc⟩, -⟩, hl⟩
      exact ⟨hi, hc, hl⟩
    · rintro ⟨hi, hc, hl⟩
      exact ⟨⟨⟨hi, hc⟩, by omega⟩, hl⟩
  rw [sum_congr rfl this, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
  rfl

/-- **Rearrangement.** An assignment has at most the weight of the placement of its pattern. -/
theorem weight_le_place {w : ℕ → ℕ} {t : ℕ} {E : Finset ℕ} {lv : ℕ → ℕ} {z : ℕ → Fin r}
    (h : Valid c t E lv z) (hw : ∀ i ∈ E, ∀ j ∈ E, i ≤ j → w i ≤ w j) :
    weight w E lv ≤ weight w E (place c t E z) := by
  rw [weight_eq_sum w h.1, weight_place]
  refine sum_le_sum fun u _ => sum_le_sum fun m _ => ?_
  rw [← card_filter_le_lv h m u]
  exact wsum_le_upper (filter_subset _ _) fun i hi j hj => hw i (cls_subset E m hi) j
    (cls_subset E m hj)

/-- The weight of a placement: the top level and the rest. -/
theorem weight_place_succ (w : ℕ → ℕ) {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} :
    weight w E (place c (t + 1) E z) = (t + 1) * wsum w (topOf c E (z (t + 1))) +
      weight w (E \ topOf c E (z (t + 1))) (place c t (E \ topOf c E (z (t + 1))) z) := by
  unfold weight wsum
  rw [← sum_sdiff (topOf_subset (c := c) E (z (t + 1))), add_comm, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [place_succ (topOf_subset E _ hi), ite_eq_left hi]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_sdiff] at hi
    rw [place_succ hi.1, ite_eq_right hi.2]

theorem card_filter_comp_swap {t s : ℕ} (hs : s ≤ t) (z : ℕ → Fin r) (m : Fin r) :
    #{v ∈ range (t + 1) | (z ∘ Equiv.swap s t) v = m} = #{v ∈ range (t + 1) | z v = m} := by
  refine card_nbij' (Equiv.swap s t) (Equiv.swap s t) (fun v hv => ?_) (fun v hv => ?_)
    (fun v _ => Equiv.swap_apply_self _ _ _) (fun v _ => Equiv.swap_apply_self _ _ _)
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Function.comp_apply] at hv ⊢
    refine ⟨?_, hv.2⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Function.comp_apply] at hv ⊢
    refine ⟨?_, by rw [Equiv.swap_apply_self]; exact hv.2⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- **The switch.** If the top level of a pattern does not miss the greedy color `beta`, moving
the missing color `beta` from a lower level to the top gives a pattern of larger weight: the
class missing on top gains its maximum, which outweighs all of the class `beta`. -/
theorem exists_switch {w : ℕ → ℕ} {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r}
    (hz : ValidZ c (t + 1) E z) (hw : SI w (t + 1) E) (hne : z (t + 1) ≠ beta c E (t + 1)) :
    ∃ z', ValidZ c (t + 1) E z' ∧ z' (t + 1) = beta c E (t + 1) ∧
      weight w E (place c (t + 1) E z) ≤ weight w E (place c (t + 1) E z') := by
  have hG := good_of_validZ hz
  have hD := defic_nonempty hG
  set β := beta c E (t + 1) with hβ
  set β' := z (t + 1) with hβ'
  have hβd : #(cls c E β) ≤ t + 1 := beta_defic hD
  obtain ⟨s, hs, hzs⟩ : ∃ s ≤ t, z s = β := by
    have h1 := hz β
    obtain ⟨s, hs⟩ : ({v ∈ range (t + 1 + 1) | z v = β}).Nonempty := by
      rw [← card_pos]
      omega
    simp only [mem_filter, mem_range] at hs
    refine ⟨s, ?_, hs.2⟩
    by_contra h
    have h' : s = t + 1 := by omega
    rw [h'] at hs
    exact hne hs.2
  set z' := z ∘ Equiv.swap s (t + 1) with hz'
  have hz't : z' (t + 1) = β := by simp [hz', hzs]
  have hz'v : ValidZ c (t + 1) E z' := fun m => by
    rw [hz', card_filter_comp_swap (by omega)]
    exact hz m
  refine ⟨z', hz'v, hz't, ?_⟩
  -- the class missing on top is nonempty, and lies above the class `β`
  have hne' : (cls c E β').Nonempty := cls_nonempty hG hne
  set M := (cls c E β').max' hne' with hM
  have hβ'd : #(cls c E β') ≤ t + 1 := by
    have h1 := hz β'
    have : 0 < #{v ∈ range (t + 1 + 1) | z v = β'} := card_pos.2 ⟨t + 1, by simp [hβ']⟩
    omega
  have hlt : ∀ j ∈ cls c E β, j < M :=
    fun j hj => lt_of_key_le (Ne.symm hne) hne' (key_beta_le hD hβ'd) hj
  have hMw : (t + 1) * wsum w (cls c E β) < w M := by
    have h1 := hw M ((cls_subset E β') (max'_mem _ hne'))
    have h2 : wsum w (cls c E β) ≤ ∑ j ∈ E with j < M, w j :=
      sum_le_sum_of_subset fun j hj => mem_filter.2 ⟨cls_subset E β hj, hlt j hj⟩
    calc (t + 1) * wsum w (cls c E β) ≤ (t + 1 + 1) * ∑ j ∈ E with j < M, w j :=
          Nat.mul_le_mul (by omega) h2
      _ < w M := h1
  -- counts of the other classes do not change; the class `β'` gains
  have hcnt : ∀ m, m ≠ β → m ≠ β' → ∀ u, cnt z' (t + 1) m u = cnt z (t + 1) m u := by
    intro m h1 h2 u
    unfold cnt
    congr 1
    refine filter_congr fun v _ => ?_
    simp only [hz', Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, hzs, ← hβ']
      exact ⟨fun _ => Ne.symm h1, fun _ => Ne.symm h2⟩
    · rw [h4, hzs, ← hβ']
      exact ⟨fun _ => Ne.symm h2, fun _ => Ne.symm h1⟩
    · exact Iff.rfl
  have hcnt' : ∀ u, cnt z (t + 1) β' u ≤ cnt z' (t + 1) β' u := by
    intro u
    unfold cnt
    refine card_le_card_of_injOn (fun v => if v = s then t + 1 else v) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hv ⊢
      have hvt : v ≠ t + 1 := fun h => hv.2 (by rw [h])
      split_ifs with h
      · refine ⟨⟨by omega, le_rfl⟩, ?_⟩
        rw [hz't]
        exact Ne.symm hne
      · refine ⟨hv.1, ?_⟩
        simp only [hz', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h hvt]
        exact hv.2
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hv hv' h
      have hvt : v ≠ t + 1 := fun h => hv.2 (by rw [h])
      have hvt' : v' ≠ t + 1 := fun h => hv'.2 (by rw [h])
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · omega
      · omega
      · exact h
  have htop : cnt z (t + 1) β' (t + 1) = 0 := by
    unfold cnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    rw [mem_Icc] at hv
    rw [show v = t + 1 by omega, not_not]
  have htop' : cnt z' (t + 1) β' (t + 1) = 1 := by
    unfold cnt
    rw [Icc_self, filter_singleton, ite_eq_left (by rw [hz't]; exact Ne.symm hne), card_singleton]
  -- level by level
  set F : (ℕ → Fin r) → Fin r → ℕ → ℕ :=
    fun y m u => wsum w (upper (cnt y (t + 1) m u) (cls c E m)) with hF
  have hlevel : ∀ u ∈ Icc 1 (t + 1), ∑ m, F z m u + (if u = t + 1 then w M else 0) ≤
      ∑ m, F z' m u + wsum w (cls c E β) := by
    intro u _
    have hββ' : β' ∈ univ.erase β := mem_erase.2 ⟨hne, mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ β), ← add_sum_erase _ _ hββ',
      ← add_sum_erase _ (F z' · u) (mem_univ β), ← add_sum_erase _ (F z' · u) hββ']
    have hrest : ∑ m ∈ (univ.erase β).erase β', F z m u =
        ∑ m ∈ (univ.erase β).erase β', F z' m u :=
      sum_congr rfl fun m hm => by
        simp only [mem_erase] at hm
        simp only [hF, hcnt m hm.2.1 hm.1 u]
    have h1 : F z β u ≤ wsum w (cls c E β) := wsum_mono (upper_subset _ _)
    have h2 : F z β' u + (if u = t + 1 then w M else 0) ≤ F z' β' u := by
      split_ifs with hu
      · subst hu
        simp only [hF, htop, htop', upper_zero, upper_one hne', wsum, sum_empty, zero_add,
          sum_singleton, hM, le_refl]
      · rw [add_zero]
        exact wsum_mono (upper_mono (hcnt' u) _)
    omega
  have hsum := sum_le_sum hlevel
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (Icc 1 (t + 1)) (t + 1), sum_const,
    Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, ite_eq_left (by simp)] at hsum
  rw [weight_place, weight_place]
  simp only [hF] at hsum
  omega

/-- **The greedy pattern has the largest placement weight.** -/
theorem weight_place_le_glv (w : ℕ → ℕ) : ∀ (t : ℕ) (E : Finset ℕ) (z : ℕ → Fin r),
    ValidZ c t E z → SI w t E → weight w E (place c t E z) ≤ weight w E (glv c t E) := by
  intro t
  induction t with
  | zero =>
    intro E z _ _
    have : weight w E (place c 0 E z) = 0 := by
      unfold weight
      exact sum_eq_zero fun i _ => by
        have := place_le c 0 E z i
        rw [Nat.le_zero.1 this, zero_mul]
    rw [this]
    exact Nat.zero_le _
  | succ t ih =>
    intro E z hz hw
    have case1 : ∀ z', ValidZ c (t + 1) E z' → z' (t + 1) = beta c E (t + 1) →
        weight w E (place c (t + 1) E z') ≤ weight w E (glv c (t + 1) E) := by
      intro z' hz' hzt
      have hg : gz c (t + 1) E (t + 1) = beta c E (t + 1) := by simp [gz]
      rw [glv, weight_place_succ, weight_place_succ, hzt, hg]
      have hcongr : ∀ i ∈ E \ topOf c E (beta c E (t + 1)),
          place c t (E \ topOf c E (beta c E (t + 1))) (gz c (t + 1) E) i =
            glv c t (E \ topOf c E (beta c E (t + 1))) i := fun i _ => by
        unfold glv
        refine place_congr (fun v _ hv => ?_) i
        simp only [gz, ite_eq_right (show v ≠ t + 1 by omega)]
      rw [weight_congr hcongr]
      have hv := validZ_step hz'
      rw [hzt] at hv
      have := ih _ z' hv (SI_mono hw sdiff_subset)
      omega
    by_cases h : z (t + 1) = beta c E (t + 1)
    · exact case1 z hz h
    · obtain ⟨z', hz', hzt, hle⟩ := exists_switch hz hw h
      exact hle.trans (case1 z' hz' hzt)

/-- **The greedy assignment has the largest weight** among all level assignments. -/
theorem weight_le_glv {w : ℕ → ℕ} {t : ℕ} {E : Finset ℕ} {lv : ℕ → ℕ} {z : ℕ → Fin r}
    (h : Valid c t E lv z) (hw : SI w t E) : weight w E lv ≤ weight w E (glv c t E) :=
  (weight_le_place h (mono_of_SI hw)).trans
    (weight_place_le_glv w t E z (validZ_of_valid h) hw)

end LevelGreedy

end TopComb
