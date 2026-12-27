module

public import TopComb.Polytopes.UnimodalFaceVectors

/-!
# Lecture 8: simplicial polytopes whose f-vectors are not unimodal

G. M. Ziegler, *Lectures on Polytopes*, Examples 8.40, pp. 272–274. The polytopes are given by their
g-vectors: by the g-theorem 8.35 every M-sequence `g_0, …, g_⌊d/2⌋` belongs to a simplicial polytope
of dimension `d`. The f-vector is `g * M_d` by Theorem 8.36.

`fVector P k` is the entry `f_(k-1)` of the f-vector. The lists begin with `f_(-1) = 1` and end with
`f_(d-1)`.
-/

public section

open Convex TopComb.Polytope TopComb.Polytopes TopComb.FaceNumbers TopComb.GTheorem
open TopComb.SimplicialPolytopes

namespace LecturesOnPolytopes

/-! ### Evaluation of the numbers -/

/-- A form of `faceNumbersOfG` for evaluation, with quotients in place of the recursion for binomial
coefficients. -/
private theorem faceNumbersOfG_eval (d : ℕ) (g : ℕ → ℕ) (k : ℕ) :
    faceNumbersOfG d (fun j => g j) k = ∑ j ∈ Finset.range (d / 2 + 1), (g j : ℤ) *
      (((d + 1 - j).descFactorial (d + 1 - k) / (d + 1 - k).factorial : ℕ) -
        (j.descFactorial (d + 1 - k) / (d + 1 - k).factorial : ℕ)) := by
  simp only [faceNumbersOfG, gfEntry, Nat.choose_eq_descFactorial_div_factorial]

/-- The polytope that belongs to an M-sequence, with a list of the entries of its f-vector, and a
valley in this list. -/
private theorem exists_example {d : ℕ} (hd : 2 ≤ d) {g : ℕ → ℕ} (hg : IsMSequence g) {l : List ℕ}
    (hl : ((List.range (d + 1)).map fun k => ∑ j ∈ Finset.range (d / 2 + 1), (g j : ℤ) *
      (((d + 1 - j).descFactorial (d + 1 - k) / (d + 1 - k).factorial : ℕ) -
        (j.descFactorial (d + 1 - k) / (d + 1 - k).factorial : ℕ))) = l.map (↑)) (k : ℕ)
    (hk : k + 2 ≤ d) (h1 : l[k + 1]?.getD 0 < l[k]?.getD 0)
    (h2 : l[k + 1]?.getD 0 < l[k + 2]?.getD 0) {n : ℕ} (hn : d + 1 + g 1 = n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = n ∧ (List.range (d + 1)).map (fVector P) = l ∧
      fVector P (k + 1) < fVector P k ∧ fVector P (k + 1) < fVector P (k + 2) ∧
        ¬IsUnimodalUpTo (d + 1) (fVector P) := by
  obtain ⟨P, hP, hs, hdim, hPn, h⟩ := exists_isSimplicial_fVector_eq hd hg
  have h3 : (List.range (d + 1)).map (fVector P) = l := by
    refine List.map_injective_iff.2 (Nat.cast_injective (R := ℤ)) ?_
    rw [← hl, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    rw [Function.comp_apply, h k (Nat.lt_succ_iff.1 (List.mem_range.1 hk)), faceNumbersOfG_eval]
  have h4 : ∀ i ≤ d, l[i]?.getD 0 = fVector P i := by
    intro i hi
    rw [← h3, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [h4 _ (by omega), h4 _ (by omega)] at h1 h2
  exact ⟨P, hP, hs, hdim, hPn.trans hn, h3, h1, h2,
    not_isUnimodalUpTo (Nat.le_succ k) (Nat.le_succ (k + 1)) (by omega) h1 h2⟩

/-! ### The examples -/

/-- **The g-vectors `C_d(n)⟨r⟩`** (p. 273). For `n ≥ d + 1`, `d ≥ 2` and `r ≥ 0` the numbers
`g_0 = 1`, `g_1 = n - d - 1 + r` and `g_k = binom (n - d - 2 + k) k` for `k ≥ 2` form an M-sequence,
and there is a simplicial polytope of dimension `d` with `n + r` vertices with this g-vector. Its
f-vector is the sum of the f-vector of the cyclic polytope `C_d(n)` and of `r` times the row `1` of
the matrix `M_d`. -/
theorem page_273_family {d n : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n) (r : ℕ) :
    IsMSequence (Function.update (fun k => (n - d - 1 + k - 1).choose k) 1 (n - d - 1 + r)) ∧
      ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
        (P.extremePoints ℝ).ncard = n + r ∧
        ∀ k ≤ d, (fVector P k : ℤ) = cyclicFaceNumber n d k + r * gfEntry d 1 k := by
  have hg := isMSequence_update_one (isMSequence_choose_add (n - d - 1)) (m := n - d - 1 + r)
    (by rw [Nat.add_sub_cancel, Nat.choose_one_right]; omega)
  refine ⟨hg, ?_⟩
  obtain ⟨P, hP, hs, hdim, hP1, h⟩ := exists_isSimplicial_fVector_eq hd hg
  rw [Function.update_self] at hP1
  refine ⟨P, hP, hs, hdim, by omega, fun k hk => ?_⟩
  rw [h k hk, cyclicFaceNumber_eq_faceNumbersOfG hn hk, faceNumbersOfG, faceNumbersOfG,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · rw [Function.update_self, Nat.add_sub_cancel, Nat.choose_one_right]
    push_cast
    ring
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · intro h1
    exact absurd (Finset.mem_range.2 (by omega)) h1

/-- The g-vector of p. 273 in a form for evaluation. -/
private theorem update_eq (m r : ℕ) :
    Function.update (fun k => (m + k - 1).choose k) 1 (m + r) =
      fun k => if k = 1 then m + r else (m + k - 1).descFactorial k / k.factorial := by
  ext k
  rw [Function.update_apply]
  split_ifs
  · rfl
  · exact Nat.choose_eq_descFactorial_div_factorial _ _

/-- **Examples 8.40, dimension 20** (pp. 272–273): a simplicial polytope of dimension 20 with
`f_0 = 4203045807626` vertices and `f_11 > f_12 < f_13`. Its g-vector is the one of p. 273 for
`n = 169` and `r = 4203045807457`. -/
theorem example_8_40_dim_20 :
    ∃ P : Set (EuclideanSpace ℝ (Fin 20)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 20 ∧
      (P.extremePoints ℝ).ncard = 4203045807626 ∧
      (List.range 21).map (fVector P) =
        [1, 4203045807626, 84060916163336, 798578704207074, 4791472253296106,
          20363758019368323, 65164051780016980, 162910744316489788, 325834059588060117,
          529707205213463823, 709935971390166248, 805494832051588614, 821976324224631043,
          821976324224611712, 822000129478641948, 747383755288236256, 546761228419958342,
          293715859557026466, 106920718330384544, 23458617733909980, 2345861773390998] ∧
      fVector P 13 < fVector P 12 ∧ fVector P 13 < fVector P 14 ∧
      ¬IsUnimodalUpTo 21 (fVector P) := by
  have hg := (page_273_family (d := 20) (n := 169) (by omega) (by omega) 4203045807457).1
  rw [update_eq] at hg
  exact exists_example (by omega) hg (by decide +kernel) 12 (by omega) (by decide) (by decide) rfl

/-- **Examples 8.40, dimension 30** (p. 273): a simplicial polytope of dimension 30 with
`f_0 = 65602` vertices whose f-vector is not unimodal, since `f_17 > f_18 < f_19`. Its g-vector is
the one of p. 273 for `n = 47` and `r = 65555`. -/
theorem example_8_40_dim_30 :
    ∃ P : Set (EuclideanSpace ℝ (Fin 30)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 30 ∧
      (P.extremePoints ℝ).ncard = 65602 ∧
      (List.range 31).map (fVector P) =
        [1, 65602, 1967731, 28532640, 266331665, 1798068714, 9352718403, 38987811624,
          133771326495, 385051147520, 943083285001, 1987018091942, 3633344052351, 5810740213320,
          8192500741545, 10284799764174, 11671505974983, 12266894187834, 12361580491165,
          12361557103040, 12377890367591, 12036735203922, 10778770846077, 8445589419150,
          5560665636825, 2975300324100, 1250933076135, 396184980450, 88677386825, 12492095100,
          832806340] ∧
      fVector P 19 < fVector P 18 ∧ fVector P 19 < fVector P 20 ∧
      ¬IsUnimodalUpTo 31 (fVector P) := by
  have hg := (page_273_family (d := 30) (n := 47) (by omega) (by omega) 65555).1
  rw [update_eq] at hg
  exact exists_example (by omega) hg (by decide +kernel) 18 (by omega) (by decide) (by decide) rfl

/-- **Eckhoff's g-vector** (p. 274): `g_0 = 1`, `g_1 = 1289`, `g_2 = 830484`,
`g_i = binom (i + 18) i + binom (i + 16) (i - 1)` for `3 ≤ i ≤ 14`, and `g_15 = 1252344784`,
continued by `0`. -/
def eckhoffG (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 1289 else if i = 2 then 830484
  else if i ≤ 14 then (i + 18).choose i + (i + 16).choose (i - 1)
  else if i = 15 then 1252344784 else 0

/-- **Eckhoff's g-vector is an M-sequence** (p. 274). -/
theorem page_274_mSequence : IsMSequence eckhoffG := by
  have hmid : ∀ i, 3 ≤ i → i ≤ 14 →
      eckhoffG i = (i + 18).choose i + (i + 16).choose (i - 1) := fun i hi hi' => by
    rw [eckhoffG, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hi']
  have hpow : ∀ i, 3 ≤ i → i ≤ 14 → pseudopower i (eckhoffG i) =
      (i + 19).choose (i + 1) + (i + 17).choose i := by
    intro i hi hi'
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
    have h := pseudopower_add (r := r + 1) (t := r + 20) (x := (r + 18).choose (r + 1)) (by
      rw [Nat.choose_succ_succ' (r + 19), Nat.choose_succ_succ' (r + 18)]
      have := Nat.choose_pos (n := r + 19) (k := r) (by omega)
      have := Nat.choose_pos (n := r + 18) (k := r) (by omega)
      omega)
    rw [hmid _ hi hi']
    refine h.trans ?_
    rw [pseudopower_choose]
  refine isMSequence_iff.2 ⟨rfl, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · interval_cases i
    · exact absurd rfl hi
    · have h := pseudopower_choose 0 1289
      rw [zero_add, Nat.choose_one_right] at h
      change 830484 ≤ pseudopower 1 1289
      rw [h, zero_add, Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    · have h := pseudopower_mono 2 (show Nat.choose 1289 2 ≤ 830484 by
        rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
      rw [pseudopower_choose 1 1289, Nat.choose_eq_descFactorial_div_factorial] at h
      refine le_trans ?_ h
      rw [hmid 3 le_rfl (by omega), Nat.choose_eq_descFactorial_div_factorial,
        Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
  · rcases Nat.lt_or_ge i 14 with h14 | h14
    · rw [hpow i h3 h14.le, hmid (i + 1) (by omega) h14]
      exact le_of_eq (by rw [Nat.add_sub_cancel, show i + 1 + 18 = i + 19 by omega,
        show i + 1 + 16 = i + 17 by omega])
    · rcases h14.eq_or_lt with rfl | h15
      · rw [hpow 14 h3 le_rfl, Nat.choose_eq_descFactorial_div_factorial,
          Nat.choose_eq_descFactorial_div_factorial]
        decide +kernel
      · have h0 : eckhoffG (i + 1) = 0 := by
          rw [eckhoffG, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h0]
        exact Nat.zero_le _

private theorem eckhoffG_eq : eckhoffG = fun i =>
    if i = 0 then 1 else if i = 1 then 1289 else if i = 2 then 830484
    else if i ≤ 14 then (i + 18).descFactorial i / i.factorial +
      (i + 16).descFactorial (i - 1) / (i - 1).factorial
    else if i = 15 then 1252344784 else 0 := by
  ext i
  simp only [eckhoffG, Nat.choose_eq_descFactorial_div_factorial]

/-- **Examples 8.40, the example of Eckhoff** (pp. 273–274): a simplicial polytope of dimension 30
with `f_0 = 1320` vertices and `f_17 > f_18 < f_19`. Its g-vector is `eckhoffG`. -/
theorem example_8_40_eckhoff :
    ∃ P : Set (EuclideanSpace ℝ (Fin 30)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 30 ∧
      (P.extremePoints ℝ).ncard = 1320 ∧
      (List.range 31).map (fVector P) =
        [1, 1320, 869619, 24650747, 342491792, 3070918789, 19918328394, 99465082767, 397591643442,
          1306188319799, 3593770140180, 8397239870111, 16843753477928, 29259588507633,
          44370698483306, 59263421467414, 70604148959649, 76609321169592, 78245589858777,
          78245589349944, 78245589350797, 76598891788386, 69592677861523, 55485099387534,
          37137014371927, 20144065902012, 8558343705069, 2730558787586, 613985498319, 86678396880,
          5778559792] ∧
      fVector P 19 < fVector P 18 ∧ fVector P 19 < fVector P 20 ∧
      ¬IsUnimodalUpTo 31 (fVector P) := by
  have hg := page_274_mSequence
  rw [eckhoffG_eq] at hg
  exact exists_example (by omega) hg (by decide +kernel) 18 (by omega) (by decide) (by decide) rfl

end LecturesOnPolytopes
