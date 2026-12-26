module

public import TopComb.GTheorem.MSequence
public import Mathlib.Data.Nat.Nth

/-!
# Strongly stable order ideals of monomials

A finite order ideal `M` of monomials in the variables `x_0, …, x_{r-1}` is **strongly stable** if
for each `m ∈ M` that is divisible by `x_j` and each `i < j` the monomial `m x_i / x_j` is in `M`.

* `TopComb.GTheorem.compress M i j`: the compression of `M` in the variables `x_i`, `x_j`. In each
  set of monomials that differ only in the exponents of `x_i` and `x_j`, with a given degree, the
  elements of `M` are replaced by the same number of monomials with smallest exponents of `x_j`.
* `TopComb.GTheorem.isLowerSet_compress`: the compression of an order ideal is an order ideal.
* `TopComb.GTheorem.exists_isStronglyStable`: for each finite order ideal there is a strongly stable
  order ideal with the same number of elements in each degree.

This is the part of Macaulay's theorem that needs only compressions in two variables; see
G. F. Clements, B. Lindström, *A generalization of a combinatorial theorem of Macaulay*, J. Combin.
Theory 7 (1969), 230–238, for compressions.
-/

@[expose] public section

open Finset

namespace TopComb.GTheorem

variable {r : ℕ}

/-- An order ideal is **strongly stable** if it contains with each multiple `m` of `x_j` the
monomials `m x_i / x_j` for `i < j`. -/
def IsStronglyStable (M : Set (Fin r →₀ ℕ)) : Prop :=
  ∀ m ∈ M, ∀ i j, i < j → m j ≠ 0 → m - Finsupp.single j 1 + Finsupp.single i 1 ∈ M

/-- The monomial with the exponent `b` of `x_j`, the same degree in `x_i`, `x_j` together, and the
same exponents of the other variables. -/
noncomputable def moveTo (i j : Fin r) (m : Fin r →₀ ℕ) (b : ℕ) : Fin r →₀ ℕ :=
  (m.update i (m i + m j - b)).update j b

section moveTo

variable {i j : Fin r} (m : Fin r →₀ ℕ) (b : ℕ)

@[simp]
theorem moveTo_right : moveTo i j m b j = b := by
  simp [moveTo]

theorem moveTo_left (hij : i ≠ j) : moveTo i j m b i = m i + m j - b := by
  simp [moveTo, hij]

theorem moveTo_of_ne {u : Fin r} (hi : u ≠ i) (hj : u ≠ j) : moveTo i j m b u = m u := by
  simp [moveTo, hi, hj]

theorem moveTo_self (hij : i ≠ j) : moveTo i j m (m j) = m := by
  ext u
  by_cases hj : u = j
  · rw [hj, moveTo_right]
  by_cases hi : u = i
  · rw [hi, moveTo_left m _ hij, Nat.add_sub_cancel]
  · exact moveTo_of_ne m _ hi hj

variable {b}

theorem moveTo_moveTo (hij : i ≠ j) (hb : b ≤ m i + m j) (c : ℕ) :
    moveTo i j (moveTo i j m b) c = moveTo i j m c := by
  ext u
  by_cases hj : u = j
  · rw [hj, moveTo_right, moveTo_right]
  by_cases hi : u = i
  · rw [hi, moveTo_left _ _ hij, moveTo_left _ _ hij, moveTo_left _ _ hij, moveTo_right,
      Nat.sub_add_cancel hb]
  · rw [moveTo_of_ne _ _ hi hj, moveTo_of_ne _ _ hi hj, moveTo_of_ne _ _ hi hj]

/-- The weight of a monomial. -/
def weight (f : Fin r → ℕ) (m : Fin r →₀ ℕ) : ℕ := ∑ u, f u * m u

theorem weight_moveTo (hij : i ≠ j) (f : Fin r → ℕ) :
    weight f (moveTo i j m b) + f i * m i + f j * m j =
      weight f m + f i * (m i + m j - b) + f j * b := by
  classical
  have h : ∀ x : Fin r →₀ ℕ, weight f x =
      f j * x j + (f i * x i + ∑ u ∈ (univ.erase j).erase i, f u * x u) := fun x => by
    rw [weight, ← Finset.add_sum_erase _ _ (mem_univ j),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
  have h1 : ∑ u ∈ (univ.erase j).erase i, f u * moveTo i j m b u =
      ∑ u ∈ (univ.erase j).erase i, f u * m u := Finset.sum_congr rfl fun u hu => by
    rw [mem_erase, mem_erase] at hu
    rw [moveTo_of_ne m b hu.1 hu.2.1]
  rw [h, h m, moveTo_right, moveTo_left m b hij, h1]
  ring

theorem degree_eq_weight : m.degree = weight (fun _ => 1) m := by
  rw [Finsupp.degree_eq_sum, weight]
  exact sum_congr rfl fun u _ => (one_mul _).symm

theorem degree_moveTo (hij : i ≠ j) (hb : b ≤ m i + m j) :
    (moveTo i j m b).degree = m.degree := by
  have := weight_moveTo (b := b) m hij fun _ => 1
  rw [degree_eq_weight, degree_eq_weight m]
  omega

end moveTo

section compress

variable (M : Finset (Fin r →₀ ℕ)) (i j : Fin r)

/-- The exponents of `x_j` of the monomials in `M` that differ from `m` only in the exponents of
`x_i` and `x_j` and have the same degree. -/
def IsExponent (m : Fin r →₀ ℕ) (b : ℕ) : Prop := b ≤ m i + m j ∧ moveTo i j m b ∈ M

theorem finite_isExponent (m : Fin r →₀ ℕ) : (Set.ofPred (IsExponent M i j m)).Finite :=
  (Set.finite_Iic (m i + m j)).subset fun _ hb => hb.1

open Classical in
/-- The compression of one monomial: the exponent `b` of `x_j` is replaced by the number of the
exponents of `x_j` that are smaller than `b`. -/
noncomputable def compressOne (m : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  moveTo i j m (Nat.count (IsExponent M i j m) (m j))

open Classical in
/-- The compression of a finite set of monomials in the variables `x_i`, `x_j`. -/
noncomputable def compress : Finset (Fin r →₀ ℕ) := M.image (compressOne M i j)

variable {M i j}

theorem isExponent_moveTo (hij : i ≠ j) (m : Fin r →₀ ℕ) {b : ℕ} (hb : b ≤ m i + m j) :
    IsExponent M i j (moveTo i j m b) = IsExponent M i j m := by
  funext c
  rw [IsExponent, IsExponent, moveTo_moveTo m hij hb, moveTo_left m b hij, moveTo_right,
    Nat.sub_add_cancel hb]

theorem isExponent_self (hij : i ≠ j) {m : Fin r →₀ ℕ} : IsExponent M i j m (m j) ↔ m ∈ M := by
  rw [IsExponent, moveTo_self m hij]
  exact and_iff_right (Nat.le_add_left _ _)

theorem count_le (m : Fin r →₀ ℕ) [DecidablePred (IsExponent M i j m)] :
    Nat.count (IsExponent M i j m) (m j) ≤ m i + m j :=
  (Nat.count_le _).trans (Nat.le_add_left _ _)

theorem compressOne_injOn (hij : i ≠ j) : Set.InjOn (compressOne M i j) M := by
  classical
  intro m hm m' hm' h
  have h1 : IsExponent M i j m = IsExponent M i j m' := by
    have := congrArg (IsExponent M i j) h
    rwa [compressOne, compressOne, isExponent_moveTo hij m (count_le m),
      isExponent_moveTo hij m' (count_le m')] at this
  have h2 : Nat.count (IsExponent M i j m) (m j) = Nat.count (IsExponent M i j m) (m' j) := by
    have := DFunLike.congr_fun h j
    rw [compressOne, compressOne, moveTo_right, moveTo_right] at this
    simpa only [h1] using this
  have h3 := Nat.count_injective ((isExponent_self hij).mpr hm)
    (h1 ▸ (isExponent_self hij).mpr hm') h2
  have h4 : ∀ c, moveTo i j m c = moveTo i j m' c := fun c => by
    have := congrArg (fun x => moveTo i j x c) h
    simpa only [compressOne, moveTo_moveTo m hij (count_le m),
      moveTo_moveTo m' hij (count_le m')] using this
  rw [← moveTo_self m hij, h4, h3, moveTo_self m' hij]

/-- A monomial is in the compression if the exponent of `x_j` is smaller than the number of
monomials of `M` in the same class. -/
theorem mem_compress_iff (hij : i ≠ j) {m : Fin r →₀ ℕ} :
    m ∈ compress M i j ↔ m j < (Set.ofPred (IsExponent M i j m)).ncard := by
  classical
  have hcard : ∀ m, (finite_isExponent M i j m).toFinset.card =
      (Set.ofPred (IsExponent M i j m)).ncard := fun m => (Set.ncard_eq_toFinset_card _ _).symm
  rw [compress, mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [compressOne, isExponent_moveTo hij m (count_le m), moveTo_right, ← hcard,
      Nat.count_eq_card_filter_range]
    refine card_lt_card ⟨fun b hb => (Set.Finite.mem_toFinset _).mpr (mem_filter.mp hb).2,
      fun h => ?_⟩
    have := h ((Set.Finite.mem_toFinset _).mpr ((isExponent_self hij).mpr hm))
    exact absurd (mem_range.mp (mem_filter.mp this).1) (lt_irrefl _)
  · intro h
    rw [← hcard] at h
    have hb := Nat.nth_mem_of_lt_card (finite_isExponent M i j m) h
    refine ⟨moveTo i j m (Nat.nth (IsExponent M i j m) (m j)), hb.2, ?_⟩
    rw [compressOne, isExponent_moveTo hij m hb.1, moveTo_right,
      Nat.count_nth fun hf => (Subsingleton.elim (finite_isExponent M i j m) hf ▸ h :),
      moveTo_moveTo m hij hb.1, moveTo_self m hij]

theorem card_filter_compress (hij : i ≠ j) (e : ℕ) :
    ((compress M i j).filter fun m => m.degree = e).card =
      (M.filter fun m => m.degree = e).card := by
  classical
  rw [compress, filter_image, card_image_of_injOn ((compressOne_injOn hij).mono fun m hm =>
    (mem_filter.mp hm).1)]
  refine congrArg card (filter_congr fun m _ => ?_)
  rw [compressOne, degree_moveTo m hij (count_le m)]

/-- The counts of the exponents in the next smaller degree. -/
theorem min_ncard_le {P Q : ℕ → Prop} {s : ℕ} (hP : ∀ b, P b → b ≤ s + 1)
    (hQ : ∀ b, Q b → b ≤ s) (h1 : ∀ b ≤ s, P b → Q b) (h2 : ∀ b, P (b + 1) → Q b) :
    min (Set.ofPred P).ncard (s + 1) ≤ (Set.ofPred Q).ncard := by
  have hfin : (Set.ofPred Q).Finite := (Set.finite_Iic s).subset hQ
  by_cases hall : ∀ b ≤ s + 1, P b
  · refine (min_le_right _ _).trans ?_
    have : Set.ofPred Q = ((range (s + 1) : Finset ℕ) : Set ℕ) := by
      ext b
      rw [mem_coe, mem_range]
      exact ⟨fun h => Nat.lt_succ_of_le (hQ b h), fun h => h2 b (hall _ (by omega))⟩
    rw [this, Set.ncard_coe_finset, card_range]
  · push Not at hall
    obtain ⟨c, hc, hPc⟩ := hall
    refine (min_le_left _ _).trans
      (Set.ncard_le_ncard_of_injOn (fun b => if b < c then b else b - 1) ?_ ?_ hfin)
    · intro b hb
      have h3 : b ≠ c := fun h => hPc (h ▸ hb)
      have h4 := hP b hb
      split_ifs with h
      · exact h1 b (by omega) hb
      · exact h2 _ (by rwa [Nat.sub_add_cancel (by omega)])
    · intro a ha b hb hab
      have h3 : a ≠ c := fun h => hPc (h ▸ ha)
      have h4 : b ≠ c := fun h => hPc (h ▸ hb)
      dsimp only at hab
      split_ifs at hab <;> omega

theorem isLowerSet_of_forall_sub_single {M : Set (Fin r →₀ ℕ)}
    (h : ∀ m, ∀ u, m + Finsupp.single u 1 ∈ M → m ∈ M) : IsLowerSet M := by
  have key : ∀ c m : Fin r →₀ ℕ, m + c ∈ M → m ∈ M := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => exact fun m hm => by rwa [add_zero] at hm
    | add a b ha hb => exact fun m hm => ha _ (hb _ (by rwa [add_assoc]))
    | single u n =>
      induction n with
      | zero => exact fun m hm => by rwa [Finsupp.single_zero, add_zero] at hm
      | succ n ih => exact fun m hm => ih _ (h _ u (by rwa [add_assoc, ← Finsupp.single_add]))
  intro m m' hle hm
  obtain ⟨c, rfl⟩ := exists_add_of_le hle
  exact key c _ hm

/-- **The compression of an order ideal is an order ideal.** -/
theorem isLowerSet_compress (hij : i ≠ j) (hM : IsLowerSet (M : Set (Fin r →₀ ℕ))) :
    IsLowerSet (compress M i j : Set (Fin r →₀ ℕ)) := by
  refine isLowerSet_of_forall_sub_single fun m u hm => ?_
  rw [mem_coe, mem_compress_iff hij] at hm ⊢
  set m' := m + Finsupp.single u 1 with hm'
  have hval : ∀ v, m' v = m v + if v = u then 1 else 0 := fun v => by
    rw [hm', Finsupp.add_apply, Finsupp.single_apply]
    simp only [eq_comm]
  by_cases hu : u = i ∨ u = j
  · have hs : m' i + m' j = m i + m j + 1 := by
      rw [hval, hval]
      rcases hu with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_right hij.symm]
        omega
      · rw [ite_eq_left rfl, ite_eq_right hij]
        omega
    have key := min_ncard_le (P := IsExponent M i j m') (Q := IsExponent M i j m)
      (s := m i + m j) (fun b hb => hb.1.trans hs.le) (fun b hb => hb.1)
      (fun b hb h => ⟨hb, hM (fun v => ?_) h.2⟩) (fun b h => ⟨by have := h.1; omega,
        hM (fun v => ?_) h.2⟩)
    · have h1 : m j ≤ m' j := by rw [hval]; omega
      have h2 : m j < m i + m j + 1 := by omega
      exact (lt_min (h1.trans_lt hm) h2).trans_le key
    · by_cases hj : v = j
      · rw [hj, moveTo_right, moveTo_right]
      by_cases hi : v = i
      · rw [hi, moveTo_left _ _ hij, moveTo_left _ _ hij, hs]
        omega
      · rw [moveTo_of_ne _ _ hi hj, moveTo_of_ne _ _ hi hj, hval]
        omega
    · by_cases hj : v = j
      · rw [hj, moveTo_right, moveTo_right]
        omega
      by_cases hi : v = i
      · rw [hi, moveTo_left _ _ hij, moveTo_left _ _ hij, hs]
        omega
      · rw [moveTo_of_ne _ _ hi hj, moveTo_of_ne _ _ hi hj, hval]
        omega
  · push Not at hu
    have h1 : m' i = m i := by rw [hval, ite_eq_right hu.1.symm, add_zero]
    have h2 : m' j = m j := by rw [hval, ite_eq_right hu.2.symm, add_zero]
    rw [h2] at hm
    refine hm.trans_le (Set.ncard_le_ncard (fun b hb => ⟨?_, hM (fun v => ?_) hb.2⟩)
      (finite_isExponent M i j m))
    · have := hb.1
      rwa [h1, h2] at this
    · by_cases hj : v = j
      · rw [hj, moveTo_right, moveTo_right]
      by_cases hi : v = i
      · rw [hi, moveTo_left _ _ hij, moveTo_left _ _ hij, h1, h2]
      · rw [moveTo_of_ne _ _ hi hj, moveTo_of_ne _ _ hi hj, hval]
        omega

theorem weight_compressOne_add (hij : i < j) (m : Fin r →₀ ℕ)
    [DecidablePred (IsExponent M i j m)] :
    weight (fun u => (u : ℕ)) (compressOne M i j m) +
      ((j : ℕ) - i) * (m j - Nat.count (IsExponent M i j m) (m j)) =
        weight (fun u => (u : ℕ)) m := by
  have h1 := weight_moveTo (b := Nat.count (IsExponent M i j m) (m j)) m hij.ne fun u => (u : ℕ)
  have h2 : Nat.count (IsExponent M i j m) (m j) ≤ m j := Nat.count_le _
  have h3 : compressOne M i j m = moveTo i j m (Nat.count (IsExponent M i j m) (m j)) := by
    rw [compressOne]
    congr!
  rw [h3]
  set c := Nat.count (IsExponent M i j m) (m j)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
  have h4 : m i + m j - c = m i + e := by omega
  have h5 : m j - c = e := by omega
  have h6 : (j : ℕ) - i = p + 1 := by omega
  rw [h4] at h1
  rw [h5, h6]
  rw [hp, he] at h1
  linarith

/-- A compression that changes something lowers the total weight. -/
theorem sum_weight_compress_lt (hij : i < j) {m : Fin r →₀ ℕ} (hm : m ∈ M) (hj : m j ≠ 0)
    (h : m - Finsupp.single j 1 + Finsupp.single i 1 ∉ M) :
    ∑ x ∈ compress M i j, weight (fun u => (u : ℕ)) x < ∑ x ∈ M, weight (fun u => (u : ℕ)) x := by
  classical
  rw [compress, sum_image (compressOne_injOn hij.ne)]
  refine sum_lt_sum (fun x _ => (Nat.le_add_right _ _).trans (weight_compressOne_add hij x).le)
    ⟨m, hm, ?_⟩
  have h1 := weight_compressOne_add (M := M) hij m
  have h2 : m - Finsupp.single j 1 + Finsupp.single i 1 = moveTo i j m (m j - 1) := by
    ext v
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hv : v = j
    · rw [hv, moveTo_right, ite_eq_left rfl, ite_eq_right hij.ne, add_zero]
    by_cases hv' : v = i
    · rw [hv', moveTo_left _ _ hij.ne, ite_eq_left rfl, ite_eq_right hij.ne']
      omega
    · rw [moveTo_of_ne _ _ hv' hv, ite_eq_right (Ne.symm hv), ite_eq_right (Ne.symm hv')]
      omega
  have h3 : Nat.count (IsExponent M i j m) (m j) < m j := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hb, Nat.count_succ, ite_eq_right]
    · exact Nat.lt_succ_of_le (Nat.count_le _)
    · intro h4
      refine h (h2 ▸ ?_)
      rw [hb]
      exact h4.2
  have h4 : 0 < ((j : ℕ) - i) * (m j - Nat.count (IsExponent M i j m) (m j)) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Fin.lt_def.mp hij)) (Nat.sub_pos_of_lt h3)
  omega

end compress

/-- **For each finite order ideal of monomials there is a strongly stable order ideal with the same
number of elements in each degree.** -/
theorem exists_isStronglyStable (M : Finset (Fin r →₀ ℕ))
    (hM : IsLowerSet (M : Set (Fin r →₀ ℕ))) : ∃ M' : Finset (Fin r →₀ ℕ),
      IsLowerSet (M' : Set (Fin r →₀ ℕ)) ∧ IsStronglyStable (M' : Set (Fin r →₀ ℕ)) ∧
      ∀ e, (M'.filter fun m => m.degree = e).card = (M.filter fun m => m.degree = e).card := by
  induction h : ∑ x ∈ M, weight (fun u => (u : ℕ)) x
    using Nat.strong_induction_on generalizing M with
  | _ N ih =>
    by_cases hs : IsStronglyStable (M : Set (Fin r →₀ ℕ))
    · exact ⟨M, hM, hs, fun _ => rfl⟩
    · rw [IsStronglyStable] at hs
      push Not at hs
      obtain ⟨m, hm, i, j, hij, hj, h1⟩ := hs
      obtain ⟨M', h2, h3, h4⟩ := ih _ (h ▸ sum_weight_compress_lt hij hm hj h1) (compress M i j)
        (isLowerSet_compress hij.ne hM) rfl
      exact ⟨M', h2, h3, fun e => (h4 e).trans (card_filter_compress hij.ne e)⟩

end TopComb.GTheorem
