module

public import TopComb.Polytopes.McMullenCorrespondence

/-!
# Unimodality of f-vectors of simplicial polytopes

Let `P` be a simplicial polytope of dimension `d ≥ 3` with the f-vector `(f_(-1), f_0, …, f_(d-1))`.

* `TopComb.Polytopes.fVector_lt_succ`, `fVector_le_succ`, `fVector_succ_lt`: **the theorem of
  Björner**, `f_(-1) < f_0 < ⋯ < f_(⌊d/2⌋-1) ≤ f_⌊d/2⌋` and `f_⌊3(d-1)/4⌋ > ⋯ > f_(d-1)`.
* `TopComb.Polytopes.exists_isSimplicial_peak`: for every `p` with `d / 2 ≤ p ≤ 3 * (d - 1) / 4`
  there is a simplicial polytope of dimension `d` whose f-vector increases strictly up to `f_p` and
  then decreases strictly.
* `TopComb.Polytopes.isUnimodalUpTo_fVector`: **the f-vectors of simplicial polytopes of dimension
  at most ten are unimodal**.
* `TopComb.Polytopes.fVector_lt_reverse`, `TopComb.Polytopes.fVector_le_reverse`: the inequalities
  `f_i < f_(d-2-i)` and `f_i ≤ f_(d-1-i)` for `2 * i + 3 ≤ d`.

## References

* A. Björner, *The unimodality conjecture for convex polytopes*, Bull. Amer. Math. Soc. 4 (1981),
  187–188.
* A. Björner, *Partial unimodality for f-vectors of simplicial polytopes and spheres*, in:
  Jerusalem Combinatorics '93, Contemp. Math. 178 (1994), 45–54.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 271–272 and Exercise 8.34.
-/

public section

open Set Convex TopComb.Polytope TopComb.FaceNumbers TopComb.GTheorem

namespace TopComb.FaceNumbers

variable {d j k : ℕ}

/-! ### Entries in opposite columns -/

/-- `binom m y ≤ binom m x` for `x ≤ y` and `m ≤ x + y`: the number `x` is at least as close to
`m / 2` as `y`. -/
theorem choose_le_choose_of_le_add {m x y : ℕ} (hxy : x ≤ y) (h : m ≤ x + y) :
    m.choose y ≤ m.choose x := by
  have hmono : MonotoneOn (fun i => m.choose i) (Set.Iic (m / 2)) :=
    monotoneOn_Iic_of_le_succ fun i hi => Nat.choose_le_succ_of_lt_half_left hi
  rcases lt_or_ge m y with hy | hy
  · rw [Nat.choose_eq_zero_of_lt hy]
    exact Nat.zero_le _
  · rw [← Nat.choose_symm hy]
    rcases le_or_gt x (m / 2) with hx | hx
    · exact hmono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hx) (by omega)
    · rw [← Nat.choose_symm (hxy.trans hy)]
      exact hmono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)

/-- For `2 * i + 1 ≤ d` the entry in the column `i + 1` is at most the entry in the column
`d - i` of the same row. -/
theorem gfEntry_le_reverse {i : ℕ} (hj : 2 * j ≤ d) (hi : 2 * i + 1 ≤ d) :
    gfEntry d j (i + 1) ≤ gfEntry d j (d - i) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine le_of_eq ?_
    rw [gfEntry, gfEntry, Nat.sub_zero, show d + 1 - (i + 1) = d - i by omega,
      show d + 1 - (d - i) = i + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < d - i),
      Nat.choose_eq_zero_of_lt (Nat.succ_pos i),
      Nat.choose_symm_of_eq_add (by omega : d + 1 = d - i + (i + 1))]
  · rw [gfEntry_eq_sum hj (by omega), gfEntry_eq_sum hj (Nat.sub_le d i)]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' := Finset.mem_Ico.1 hm
    exact_mod_cast choose_le_choose_of_le_add (by omega) (by omega)

/-- For `2 * i + 2 ≤ d` the entry in the column `i + 1` is at most the entry in the column
`d - 1 - i` of the same row. -/
theorem gfEntry_le_reverse_pred {i : ℕ} (hj : 2 * j ≤ d) (hi : 2 * i + 2 ≤ d) :
    gfEntry d j (i + 1) ≤ gfEntry d j (d - 1 - i) := by
  rw [gfEntry_eq_sum hj (by omega), gfEntry_eq_sum hj (by omega)]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := Finset.mem_Ico.1 hm
  exact_mod_cast choose_le_choose_of_le_add (by omega) (by omega)

/-- In the row `0` the inequality between the columns `i + 1` and `d - 1 - i` is strict for
`2 * i + 3 ≤ d`. -/
theorem gfEntry_zero_lt_reverse_pred {i : ℕ} (hi : 2 * i + 3 ≤ d) :
    gfEntry d 0 (i + 1) < gfEntry d 0 (d - 1 - i) := by
  have h := chooseFall_neg (n := d + 1) (s := i + 1) (by omega)
  rw [gfEntry, gfEntry, Nat.sub_zero, show d + 1 - (i + 1) = d - i by omega,
    show d + 1 - (d - 1 - i) = i + 1 + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < d - i),
    Nat.choose_eq_zero_of_lt (Nat.succ_pos (i + 1)),
    Nat.choose_symm_of_eq_add (by omega : d + 1 = d - i + (i + 1))]
  rw [chooseFall] at h
  omega

end TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k : ℕ}

/-- The f-vector belongs to a sequence of nonnegative numbers `g_j` with `g_0 > 0`. -/
theorem exists_nonneg_fVector_eq (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) :
    ∃ g : ℕ → ℤ, 0 < g 0 ∧ (∀ j, 0 ≤ g j) ∧
      ∀ k ≤ d, (fVector P k : ℤ) = faceNumbersOfG d g k := by
  obtain ⟨g, hg, -, h⟩ := exists_isMSequence_gNumber hP hs hdim hd
  refine ⟨fun j => g j, ?_, fun j => Int.natCast_nonneg _, fun k hk => ?_⟩
  · dsimp only
    rw [hg.zero]
    exact one_pos
  · rw [fVector_eq_faceNumbersOfG hP hs hdim hd hk]
    exact faceNumbersOfG_congr h k

/-- **The strict increase in the first half** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
8.39): `f_(k-1) < f_k` for `2 * k < d`. -/
theorem fVector_lt_succ (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hk : 2 * k < d) : fVector P k < fVector P (k + 1) := by
  obtain ⟨g, h0, hg, h⟩ := exists_nonneg_fVector_eq hP hs hdim (by omega)
  rw [← Nat.cast_lt (α := ℤ), h k (by omega), h (k + 1) (by omega)]
  exact faceNumbersOfG_lt_succ h0 hg hk

/-- `f_(k-1) ≤ f_k` for `2 * k ≤ d`, `d ≥ 1`. -/
theorem fVector_le_succ (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 1 ≤ d) (hk : 2 * k ≤ d) : fVector P k ≤ fVector P (k + 1) := by
  obtain ⟨g, -, hg, h⟩ := exists_nonneg_fVector_eq hP hs hdim hd
  rw [← Nat.cast_le (α := ℤ), h k (by omega), h (k + 1) (by omega)]
  exact faceNumbersOfG_le_succ hg hd hk

/-- **The strict decrease in the last quarter** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
8.39): `f_(k-1) > f_k` for `3 * (d - 1) / 4 < k < d`, `d ≥ 3`. -/
theorem fVector_succ_lt (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 3 ≤ d) (hk : 3 * (d - 1) / 4 < k) (hkd : k < d) :
    fVector P (k + 1) < fVector P k := by
  obtain ⟨g, h0, hg, h⟩ := exists_nonneg_fVector_eq hP hs hdim (by omega)
  rw [← Nat.cast_lt (α := ℤ), h k (by omega), h (k + 1) (by omega)]
  exact faceNumbersOfG_succ_lt h0 hg hd hk hkd

/-- **Every position of the maximum between `d / 2` and `3 * (d - 1) / 4` occurs** (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 8.39): there is a simplicial polytope of dimension `d` whose
f-vector satisfies `f_(-1) < ⋯ < f_(p-1) < f_p > f_(p+1) > ⋯ > f_(d-1)`. -/
theorem exists_isSimplicial_peak {p : ℕ} (hd : 1 ≤ d) (hp : d / 2 ≤ p)
    (hp' : p ≤ 3 * (d - 1) / 4) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (∀ k ≤ p, fVector P k < fVector P (k + 1)) ∧
        ∀ k, p < k → k < d → fVector P (k + 1) < fVector P k := by
  obtain ⟨r, -, X, hX⟩ := exists_peak_faceNumbersOfG hd hp hp'
  obtain ⟨h1, h2⟩ := hX X le_rfl
  obtain ⟨P, hP, hs, hdim, h⟩ := (exists_fVector_eq_iff hd).2
    ⟨_, isMSequence_truncChoose X r, fun k _ => rfl⟩
  refine ⟨P, hP, hs, hdim, fun k hk => ?_, fun k hk hkd => ?_⟩
  · rw [← Nat.cast_lt (α := ℤ), h k (by omega), h (k + 1) (by omega)]
    exact h1 k hk
  · rw [← Nat.cast_lt (α := ℤ), h k (by omega), h (k + 1) (by omega)]
    exact h2 k hk hkd

/-- A polytope with a unimodal sequence `f_(-1), …, f_(d-1)` has a unimodal f-vector
`f_(-1), …, f_(d-1), f_d = 1`, if it has facets. -/
theorem isUnimodalUpTo_fVector_succ (hP : IsPolytope P) (hne : P.Nonempty)
    (hpos : 0 < fVector P (affineDim P)) (h : IsUnimodalUpTo (affineDim P) (fVector P)) :
    IsUnimodalUpTo (affineDim P + 1) (fVector P) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  refine ⟨p, by omega, h1, antitoneOn_Icc_of_succ_le fun k hk hkd => ?_⟩
  rcases (Nat.lt_succ_iff.1 hkd).lt_or_eq with hk' | rfl
  · exact h2 ⟨hk, hk'.le⟩ ⟨by omega, hk'⟩ (Nat.le_succ k)
  · rw [fVector_affineDim hP hne]
    exact hpos

/-- **Unimodality up to dimension ten** (G. M. Ziegler, *Lectures on Polytopes*, p. 272): for a
simplicial polytope of dimension `1 ≤ d ≤ 10` the f-vector `f_(-1), f_0, …, f_(d-1), f_d` is
unimodal. -/
theorem isUnimodalUpTo_fVector (hP : IsPolytope P) (hs : IsSimplicial P) (hd : 1 ≤ affineDim P)
    (hd' : affineDim P ≤ 10) : IsUnimodalUpTo (affineDim P + 1) (fVector P) := by
  obtain ⟨g, h0, hg, h⟩ := exists_nonneg_fVector_eq hP hs rfl hd
  refine isUnimodalUpTo_fVector_succ hP (nonempty_of_affineDim_pos hd) ?_
    (isUnimodalUpTo_natCast.1 ((isUnimodalUpTo_faceNumbersOfG h0 hg hd hd').congr
      fun k hk => (h k hk).symm))
  zify
  rw [h _ le_rfl, faceNumbersOfG]
  refine Finset.sum_pos' (fun j hj => mul_nonneg (hg j) (gfEntry_nonneg
    (by have := Finset.mem_range.1 hj; omega) le_rfl)) ⟨0, Finset.mem_range.2 (by omega), ?_⟩
  exact mul_pos h0 (gfEntry_pos (by omega) (Nat.zero_le _) le_rfl)

/-! ### Faces of low and of high dimension -/

/-- `f_i ≤ f_(d-1-i)` for a simplicial polytope of dimension `d ≥ 2 * i + 1` (G. M. Ziegler,
*Lectures on Polytopes*, Exercise 8.34). -/
theorem fVector_le_reverse {i : ℕ} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hi : 2 * i + 1 ≤ d) :
    fVector P (i + 1) ≤ fVector P (d - i) := by
  obtain ⟨g, -, hg, h⟩ := exists_nonneg_fVector_eq hP hs hdim (by omega)
  rw [← Nat.cast_le (α := ℤ), h _ (by omega), h _ (Nat.sub_le d i)]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (gfEntry_le_reverse (by have := Finset.mem_range.1 hj; omega) hi) (hg j)

/-- `f_i < f_(d-2-i)` for a simplicial polytope of dimension `d ≥ 2 * i + 3` (G. M. Ziegler,
*Lectures on Polytopes*, Exercise 8.34). -/
theorem fVector_lt_reverse {i : ℕ} (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hi : 2 * i + 3 ≤ d) :
    fVector P (i + 1) < fVector P (d - 1 - i) := by
  obtain ⟨g, h0, hg, h⟩ := exists_nonneg_fVector_eq hP hs hdim (by omega)
  rw [← Nat.cast_lt (α := ℤ), h _ (by omega), h _ (by omega)]
  exact Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
    (gfEntry_le_reverse_pred (by have := Finset.mem_range.1 hj; omega) (by omega)) (hg j))
    ⟨0, Finset.mem_range.2 (by omega),
      mul_lt_mul_of_pos_left (gfEntry_zero_lt_reverse_pred hi) h0⟩

end TopComb.Polytopes
