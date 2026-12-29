module

public import TopComb.TolerantTverberg.AvoidanceNet
public import TopComb.TolerantTverberg.Counting
public import TopComb.TolerantTverberg.TopNumber

/-!
# Large tolerance

* `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt` (Proposition 4.3): if `q ≥ r` is a prime
  power and `n ≥ (q - 1) (d + 1) + 1`, then for every continuous map from the simplex with `n`
  vertices to `ℝ^d` one partition into `r` parts has tolerance `t` for all
  `t < n / r - 2 √(n (d + 1) (q - 1)) log (e n / ((q - 1) (d + 1)))`.
* `TopComb.TolerantTverberg.guarantees_of_lt`: the same for one number `t`, as a statement on the
  number of vertices.
* `TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log`:
  `N_top(r, d, t) ≤ r t + O(√(t + 1) log (t + 2))`, with one constant for all `t ≥ 0`.
* `TopComb.TolerantTverberg.topNumber_le_ceil_half`: a bound for `N_top(r, d, t)` for all `d ≥ 2`
  and all `t` above a number that depends only on `r`.

A partial labeling of the vertices is *bad* if the images of the faces spanned by its parts have no
common point. By the topological Tverberg theorem the bad labelings fully shatter no set of
`(q - 1) (d + 1) + 1` vertices, so they have a small avoidance net. A labeling that agrees with
every member of the net on more than `t` vertices has tolerance `t`. The two statements of Lemma 4.2
are `exists_forall_nonempty_iInter_of_extends` and `exists_isAvoidanceNet_badLabelings`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {U V α E : Type*} {r d q t v n : ℕ}

/-! ### Deletions and avoidance nets -/

open Classical in
/-- The partial labeling that arises from the labeling `χ` by deletion of the labels on `Y`. -/
noncomputable def deleteLabels (χ : U → α) (Y : Finset U) : U → Option α :=
  fun u => if u ∈ Y then none else some (χ u)

theorem deleteLabels_eq_some {χ : U → α} {Y : Finset U} {u : U} {a : α} :
    deleteLabels χ Y u = some a ↔ χ u = a ∧ u ∉ Y := by
  by_cases h : u ∈ Y <;> simp [deleteLabels, h]

/-- If `g` avoids the labeling that arises from `χ` by deletion of the labels on `Y`, then `Y`
contains all places where `χ` and `g` agree. -/
theorem mem_of_avoids {χ g : U → α} {Y : Finset U}
    (h : ∀ u, deleteLabels χ Y u ≠ some (g u)) {u : U} (hu : χ u = g u) : u ∈ Y := by
  by_contra hY
  exact h u (deleteLabels_eq_some.2 ⟨hu, hY⟩)

/-- **Lemma 4.1 of arXiv:2612.30206 with the estimate (4.1):** the logarithm of twice the size of
the avoidance net is at most `2 r v log² (e n / v)`. -/
theorem exists_isAvoidanceNet_log_le [Fintype U] [Fintype α] (hr : 2 ≤ r)
    (hα : Fintype.card α = r) (hn : Fintype.card U = n) (hv : 1 ≤ v) (hvn : v ≤ n)
    (H : Set (U → Option α)) (hH : ∀ W : Finset U, #W = v + 1 → ¬ FullyShatters H W) :
    ∃ F : Finset (U → α), IsAvoidanceNet F H ∧
      Real.log (2 * #F) ≤ 2 * r * v * Real.log (Real.exp 1 * n / v) ^ 2 := by
  obtain ⟨F, hF, hc⟩ := exists_isAvoidanceNet hr hα H hH
  refine ⟨F, hF, ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, mul_zero, Real.log_zero]
    positivity
  refine le_trans (Real.log_le_log ?_ ?_) (log_two_mul_netBound_le hr hv hvn)
  · have : (0 : ℝ) < #F := by exact_mod_cast hne.card_pos
    positivity
  · rw [hn] at hc
    have : (#F : ℝ) ≤ netBound r v n := by exact_mod_cast hc
    linarith

/-- **Labelings with large tolerance.** Let the family `H` of partial labelings of `n` elements with
`r` labels fully shatter no set of `v + 1` elements, where `1 ≤ v ≤ n`. If
`t < n / r - 2 √(n v) log (e n / v)`, then some labeling stays outside of `H` after the deletion of
any `t` labels. -/
theorem exists_forall_deleteLabels_notMem [Fintype U] [Fintype α] (hr : 2 ≤ r)
    (hα : Fintype.card α = r) (hn : Fintype.card U = n) (hv : 1 ≤ v) (hvn : v ≤ n)
    (H : Set (U → Option α)) (hH : ∀ W : Finset U, #W = v + 1 → ¬ FullyShatters H W)
    (ht : (t : ℝ) < n / r - 2 * √(n * v) * Real.log (Real.exp 1 * n / v)) :
    ∃ χ : U → α, ∀ Y : Finset U, #Y ≤ t → deleteLabels χ Y ∉ H := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨F, hF, hc⟩ := exists_isAvoidanceNet_log_le hr hα hn hv hvn H hH
  set L := Real.log (Real.exp 1 * n / v) with hL
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hvn' : (v : ℝ) ≤ n := by exact_mod_cast hvn
  have hn0 : (0 : ℝ) < n := hv0.trans_le hvn'
  have hL1 : 1 ≤ L := one_le_log_exp_mul_div hv0 hvn'
  obtain ⟨χ, hχ⟩ := exists_forall_le_card_agreements F (a := 2 * √(n * v) * L) (by positivity) (by
    have h1 : Fintype.card α * (2 * √(n * v) * L) ^ 2 / (2 * Fintype.card U) =
        2 * r * v * L ^ 2 := by
      rw [hα, hn, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rwa [h1])
  refine ⟨χ, fun Y hY hmem => ?_⟩
  obtain ⟨g, hg, hgχ⟩ := hF _ hmem
  have h1 := hχ g hg
  rw [hn, hα] at h1
  have h2 : (#{u | χ u = g u} : ℝ) ≤ t := by
    refine Nat.cast_le.2 (le_trans (card_le_card fun u hu => ?_) hY)
    exact mem_of_avoids hgχ (mem_filter.1 hu).2
  linarith

/-! ### Bad labelings -/

/-- The bad partial labelings of the vertices for the map `f`: the images of the faces spanned by
the parts have no common point. -/
def badLabelings [Fintype V] (r : ℕ) (f : (V → ℝ) → E) : Set (V → Option (Fin r)) :=
  {h | ⋂ i, f '' face {v | h v = some i} = ∅}

/-- A labeling has tolerance `t` if it is not bad after the deletion of any `t` labels. -/
theorem isTolerant_iff_deleteLabels [Fintype V] {f : (V → ℝ) → E} {c : V → Fin r} :
    IsTolerant f c t ↔ ∀ Y : Finset V, #Y ≤ t → deleteLabels c Y ∉ badLabelings r f := by
  simp only [IsTolerant, badLabelings, Set.mem_ofPred_eq, deleteLabels_eq_some,
    ← Set.nonempty_iff_ne_empty]

/-- By the topological Tverberg theorem the bad labelings fully shatter no set of
`(q - 1) (d + 1) + 1` vertices, where `q ≥ r` is a prime power. -/
theorem not_fullyShatters_badLabelings [Fintype V] (hr : 0 < r) (hq : IsPrimePow q) (hrq : r ≤ q)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) {W : Finset V}
    (hW : #W = (q - 1) * (d + 1) + 1) : ¬ FullyShatters (badLabelings r f) W := by
  intro hsh
  obtain ⟨c, hc⟩ := (guarantees_zero_of_isPrimePow hq hr hrq d).exists_label_of_le_card hr hW.ge hf
  obtain ⟨h, hh, hhc⟩ := hsh fun u => c u
  refine (hc ∅ (by simp)).ne_empty (Set.subset_empty_iff.1 (le_trans ?_ (le_of_eq hh)))
  refine Set.iInter_mono fun i => Set.image_mono (face_mono fun u hu => ?_)
  exact (hhc ⟨u, hu.1⟩).trans (congrArg some hu.2.1)

/-- **Lemma 4.2(i) of arXiv:2612.30206.** Let `q ≥ r` be a prime power. Every set `W` of
`(q - 1) (d + 1) + 1` vertices has a labeling such that every partial labeling of the vertices that
extends it is good: the images of the faces spanned by the parts have a common point. -/
theorem exists_forall_nonempty_iInter_of_extends [Fintype V] (hr : 0 < r) (hq : IsPrimePow q)
    (hrq : r ≤ q) {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) {W : Finset V}
    (hW : #W = (q - 1) * (d + 1) + 1) :
    ∃ σ : W → Fin r, ∀ h : V → Option (Fin r), (∀ u : W, h u = some (σ u)) →
      (⋂ i, f '' face {v | h v = some i}).Nonempty := by
  have h := not_fullyShatters_badLabelings hr hq hrq hf hW
  simp only [FullyShatters, not_forall, not_exists, not_and] at h
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun h hh => Set.nonempty_iff_ne_empty.2 fun h0 =>
    let ⟨u, hu⟩ := hσ h h0
    hu (hh u)⟩

/-- **Lemma 4.2(ii) of arXiv:2612.30206.** Let `q ≥ r ≥ 2`, where `q` is a prime power. The bad
partial labelings of `n` vertices have an avoidance net with at most `B_{r,v}(n)` elements,
`v = (q - 1) (d + 1)`. -/
theorem exists_isAvoidanceNet_badLabelings [Fintype V] (hr : 2 ≤ r) (hq : IsPrimePow q)
    (hrq : r ≤ q) {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) :
    ∃ F : Finset (V → Fin r), IsAvoidanceNet F (badLabelings r f) ∧
      #F ≤ netBound r ((q - 1) * (d + 1)) (Fintype.card V) :=
  exists_isAvoidanceNet_fin hr _ fun _ hW =>
    not_fullyShatters_badLabelings (by omega) hq hrq hf hW

/-! ### Proposition 4.3 -/

/-- For a prime power `q` and `v = (q - 1) (d + 1)`, as a real number. -/
theorem cast_sub_one_mul (hq : 1 ≤ q) (d : ℕ) :
    (((q - 1) * (d + 1) : ℕ) : ℝ) = ((q : ℝ) - 1) * (d + 1) := by
  push_cast [Nat.cast_sub hq]
  ring

/-- **Proposition 4.3 of arXiv:2612.30206** for one number `t`. Let `r ≥ 2` and `d ≥ 1`, let `q ≥ r`
be a prime power and `n ≥ (q - 1) (d + 1) + 1`, and let `t` have the bound (4.2). Then every
continuous map from the simplex with `n` vertices to `ℝ^d` has a Tverberg `r`-partition with
tolerance `t`. This holds for `d = 0` too. -/
theorem guarantees_of_lt (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hn : (q - 1) * (d + 1) + 1 ≤ n)
    (ht : (t : ℝ) < n / r - 2 * √(n * (d + 1) * (q - 1)) *
      Real.log (Real.exp 1 * n / ((q - 1) * (d + 1)))) : Guarantees r d t n := by
  intro f hf
  have hv : 1 ≤ (q - 1) * (d + 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (Nat.succ_pos d)
  obtain ⟨χ, hχ⟩ := exists_forall_deleteLabels_notMem hr (Fintype.card_fin r) (Fintype.card_fin n)
    hv (by omega) (badLabelings r f)
    (fun W hW => not_fullyShatters_badLabelings (by omega) hq hrq hf hW) (t := t) (by
      rw [cast_sub_one_mul hq.one_lt.le, show (n : ℝ) * (((q : ℝ) - 1) * (d + 1)) =
        n * (d + 1) * (q - 1) by ring]
      exact ht)
  exact ⟨χ, isTolerant_iff_deleteLabels.2 hχ⟩

/-- **Proposition 4.3 of arXiv:2612.30206.** Let `r ≥ 2`, let `q ≥ r` be a prime power and let `V`
have `n ≥ (q - 1) (d + 1) + 1` elements. For every continuous map from the simplex on `V` to `ℝ^d`
one partition into `r` parts has tolerance `t` for all `t` with the bound (4.2). The case `d = 0` is
included. -/
theorem exists_forall_isTolerant_of_lt [Fintype V] (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hV : Fintype.card V = n) (hn : (q - 1) * (d + 1) + 1 ≤ n) {f : (V → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, ∀ t : ℕ, (t : ℝ) < n / r - 2 * √(n * (d + 1) * (q - 1)) *
      Real.log (Real.exp 1 * n / ((q - 1) * (d + 1))) → IsTolerant f c t := by
  set B := (n : ℝ) / r - 2 * √(n * (d + 1) * (q - 1)) *
    Real.log (Real.exp 1 * n / ((q - 1) * (d + 1))) with hB
  rcases Nat.eq_zero_or_pos ⌈B⌉₊ with h0 | h0
  · refine ⟨fun _ => ⟨0, by omega⟩, fun t ht => ?_⟩
    exact absurd (Nat.lt_ceil.2 ht) (h0 ▸ Nat.not_lt_zero t)
  · obtain ⟨c, hc⟩ := (guarantees_of_lt (d := d) (t := ⌈B⌉₊ - 1) hr hq hrq hn
      (Nat.lt_ceil.1 (Nat.sub_lt h0 one_pos))).exists_isTolerant (by omega) hV.ge hf
    exact ⟨c, fun t ht => hc.anti (Nat.le_sub_one_of_lt (Nat.lt_ceil.2 ht))⟩

/-! ### The asymptotic form -/

/-- `√n log (e n / w)` is small compared with `n`. -/
theorem exists_forall_mul_sqrt_mul_log_lt {α β w : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hw : 0 < w) :
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → β * √n * Real.log (Real.exp 1 * n / w) < α * n := by
  set c : ℝ := Real.exp 1 / w with hc
  have hc0 : 0 < c := by positivity
  set ε : ℝ := α / (2 * (β * √c + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def hε0)
  refine ⟨max 1 (y₀ / c), le_max_left _ _, fun n hn => ?_⟩
  have hn0 : 0 < n := one_pos.trans_le ((le_max_left _ _).trans hn)
  have hy : y₀ ≤ c * n := by
    rw [← div_le_iff₀' hc0]
    exact (le_max_right _ _).trans hn
  have h1 := hy₀ _ hy
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hc0.le] at h1
  have h2 := (le_abs_self _).trans h1
  rw [show Real.exp 1 * n / w = c * n by rw [hc]; ring]
  have h3 : √n * √n = n := Real.mul_self_sqrt hn0.le
  have h4 : ε * (β * √c) < α := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hβ (Real.sqrt_nonneg c)]
  calc β * √n * Real.log (c * n) ≤ β * √n * (ε * (√c * √n)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε * (β * √c) * n := by linear_combination ε * β * √c * h3
    _ < α * n := mul_lt_mul_of_pos_right h4 hn0

/-- **Inversion of the bounds.** For `α > 0`, `β ≥ 0`, `w > 0` and any number `m` there is a
constant `C` such that for all integers `t ≥ 0` and all real numbers
`n ≥ t / α + C √(t + 1) log (t + 2)` one has `n ≥ m` and `t < α n - β √n log (e n / w)`. -/
theorem exists_forall_lt_of_le {α β w : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hw : 0 < w) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ) (n : ℝ), t / α + C * (√(t + 1) * Real.log (t + 2)) ≤ n →
      m ≤ n ∧ t < α * n - β * √n * Real.log (Real.exp 1 * n / w) := by
  obtain ⟨n₀, hn₀, hsmall⟩ := exists_forall_mul_sqrt_mul_log_lt (half_pos hα) hβ hw
  set K : ℝ := Real.log (Real.exp 1 * (2 / α) / w) with hK
  set C₂ : ℝ := β * √(2 / α) * (2 * |K| + 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨2 * (n₀ + |m|) + (C₂ / α + 1), by positivity, fun t n hn => ?_⟩
  set l := Real.log (t + 2) with hl
  set x := √(t + 1) * l with hx
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hl1 : 1 / 2 ≤ l := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ l := Real.log_le_log two_pos (by linarith)
    linarith
  have hs1 : 1 ≤ √((t : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
  have hx1 : 1 / 2 ≤ x := by nlinarith
  have hC0 : 0 ≤ C₂ / α := by positivity
  have hta : 0 ≤ t / α := by positivity
  have hnm : n₀ + |m| ≤ n := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ C₂ / α + 1) (by linarith : 0 ≤ x),
      mul_nonneg (by positivity : 0 ≤ n₀ + |m|) (by linarith : 0 ≤ x - 1 / 2)]
  have hn0 : 0 < n := by linarith [abs_nonneg m]
  refine ⟨by linarith [le_abs_self m], ?_⟩
  rcases le_total (2 * (t : ℝ)) (α * n) with hcase | hcase
  · have := hsmall n (by linarith [abs_nonneg m])
    linarith
  · have h1 : n ≤ 2 / α * (t + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
    have h2 : √n ≤ √(2 / α) * √(t + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    have h3 : Real.log (Real.exp 1 * n / w) ≤ (2 * |K| + 1) * l := by
      calc Real.log (Real.exp 1 * n / w)
          ≤ Real.log (Real.exp 1 * (2 / α) / w * (t + 1)) := by
            refine Real.log_le_log (by positivity) ?_
            rw [div_mul_eq_mul_div, mul_assoc]
            gcongr
        _ = K + Real.log (t + 1) := Real.log_mul (by positivity) (by positivity)
        _ ≤ |K| + l := add_le_add (le_abs_self K)
            (Real.log_le_log (by positivity) (by linarith))
        _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg K) (by linarith : 0 ≤ l - 1 / 2)]
    have h4 : β * √n * Real.log (Real.exp 1 * n / w) ≤ C₂ * x := by
      calc β * √n * Real.log (Real.exp 1 * n / w)
          ≤ β * √n * ((2 * |K| + 1) * l) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ β * (√(2 / α) * √(t + 1)) * ((2 * |K| + 1) * l) := by gcongr
        _ = _ := by rw [hC₂, hx]; ring
    have h5 : α * (t / α + (2 * (n₀ + |m|) + (C₂ / α + 1)) * x) ≤ α * n :=
      mul_le_mul_of_nonneg_left hn hα.le
    have h6 : α * (t / α + (2 * (n₀ + |m|) + (C₂ / α + 1)) * x) =
        t + C₂ * x + α * (2 * (n₀ + |m|) + 1) * x := by
      field_simp
      ring
    have h7 : 0 < α * (2 * (n₀ + |m|) + 1) * x := by
      have := abs_nonneg m
      have : 0 < x := by linarith
      positivity
    linarith

/-- `√(t + 1) log (t + 2) ≥ 1 / 2`. -/
theorem half_le_sqrt_mul_log (t : ℕ) : 1 / 2 ≤ √((t : ℝ) + 1) * Real.log (t + 2) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log two_pos (by linarith)
  have hs1 : 1 ≤ √((t : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
  nlinarith

/-- **Proposition 4.3 of arXiv:2612.30206, the asymptotic form:** for fixed `r ≥ 2` and `d` one has
`N_top(r, d, t) ≤ r t + O(√(t + 1) log (t + 2))`, with one constant for all `t ≥ 0`. -/
theorem topNumber_le_mul_add_sqrt_mul_log (hr : 2 ≤ r) (d : ℕ) :
    ∃ C : ℝ, ∀ t : ℕ, (topNumber r d t : ℝ) ≤ r * t + C * (√(t + 1) * Real.log (t + 2)) := by
  obtain ⟨q, hq, hrq⟩ := exists_isPrimePow_ge r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hv0 : 0 < ((q : ℝ) - 1) * (d + 1) := mul_pos (by linarith) (by positivity)
  obtain ⟨C, hC, h⟩ := exists_forall_lt_of_le (α := 1 / r) (β := 2 * √(((q : ℝ) - 1) * (d + 1)))
    (by positivity) (by positivity) hv0 (((q - 1) * (d + 1) + 1 : ℕ) : ℝ)
  refine ⟨C + 2, fun t => ?_⟩
  set x := √((t : ℝ) + 1) * Real.log (t + 2) with hx
  have hx1 : 1 / 2 ≤ x := half_le_sqrt_mul_log t
  have hnonneg : 0 ≤ (r : ℝ) * t + C * x := by positivity
  have h1 := Nat.ceil_lt_add_one hnonneg
  obtain ⟨h2, h3⟩ := h t ⌈(r : ℝ) * t + C * x⌉₊ (by
    rw [div_div_eq_mul_div, div_one, mul_comm (t : ℝ)]
    exact Nat.le_ceil _)
  have h4 : Guarantees r d t ⌈(r : ℝ) * t + C * x⌉₊ := by
    refine guarantees_of_lt hr hq hrq (by exact_mod_cast h2) (h3.trans_le (le_of_eq ?_))
    rw [mul_assoc (_ : ℝ) ((d : ℝ) + 1), mul_comm ((d : ℝ) + 1), Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  have h5 : (topNumber r d t : ℝ) ≤ ⌈(r : ℝ) * t + C * x⌉₊ := by exact_mod_cast h4.topNumber_le
  linarith

/-! ### Corollary 4.4 -/

/-- The numerical estimate in the proof of Corollary 4.4. -/
theorem mul_log_le_of_le {r z : ℝ} (hr : 2 ≤ r) (hz : 100 * r * Real.log (100 * r) ≤ z) :
    24 * r * Real.log (2 * Real.exp 1 * z ^ 2) ≤ z := by
  set L := Real.log (100 * r) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  set a := 100 * r * L with ha
  have ha0 : 0 < a := by positivity
  have hz0 : 0 < z := ha0.trans_le hz
  have h1 : Real.log z ≤ Real.log a + (z / a - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hz0 ha0)
    rw [Real.log_div hz0.ne' ha0.ne'] at this
    linarith
  have h2 : Real.log a = L + Real.log L := Real.log_mul (by positivity) (by positivity)
  have h3 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h4 : Real.log (2 * Real.exp 1 * z ^ 2) = Real.log 2 + 1 + 2 * Real.log z := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero (by positivity),
      Real.log_exp, Real.log_pow]
    norm_num
  have h5 := Real.log_two_lt_d9
  have h6 : Real.log (2 * Real.exp 1 * z ^ 2) ≤ 4 * L + 2 * (z / a - 1) := by linarith
  have h7 : 24 * r * (4 * L + 2 * (z / a - 1)) = 96 / 100 * a + 48 / (100 * L) * (z - a) := by
    rw [ha]
    field_simp
    ring
  have h8 : 48 / (100 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc _ ≤ 24 * r * (4 * L + 2 * (z / a - 1)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ z := by
        rw [h7]
        nlinarith [mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 hz)]

/-- For `r ≥ 2` some prime power `q` satisfies `r ≤ q ≤ 2 (r - 1)`. -/
theorem exists_isPrimePow_le (hr : 2 ≤ r) : ∃ q, IsPrimePow q ∧ r ≤ q ∧ q ≤ 2 * (r - 1) := by
  have h1 : 0 < Nat.clog 2 r := Nat.clog_pos one_lt_two hr
  refine ⟨2 ^ Nat.clog 2 r, Nat.prime_two.isPrimePow.pow h1.ne', Nat.le_pow_clog one_lt_two r, ?_⟩
  have h2 := Nat.pow_pred_clog_lt_self 2 (show 1 < r by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 r = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
  rw [hk, Nat.pred_succ] at h2
  rw [hk, pow_succ]
  omega

/-- The half of a natural number, rounded up. -/
theorem ceil_half (m : ℕ) : ⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2 := by
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : m ≤ (m + 1) / 2 * 2)
  · have h1 := Nat.le_ceil ((m : ℝ) / 2)
    rw [div_le_iff₀ two_pos] at h1
    have h2 : m ≤ ⌈(m : ℝ) / 2⌉₊ * 2 := by exact_mod_cast h1
    omega

/-- **Corollary 4.4 of arXiv:2612.30206.** Let `r, d ≥ 2`, and put `n₀ = (r - 1) (d + 1)`. For all
`t ≥ ⌈(100 r log (100 r))²⌉` the number `N_top(r, d, t)` is at most `⌈(n₀ + r) t / 2⌉ + n₀`, which
is at most `(t + 1) n₀`. -/
theorem topNumber_le_ceil_half (hr : 2 ≤ r) (hd : 2 ≤ d)
    (ht : ⌈(100 * r * Real.log (100 * r)) ^ 2⌉₊ ≤ t) :
    topNumber r d t ≤
        ⌈((((r - 1) * (d + 1) + r) * t : ℕ) : ℝ) / 2⌉₊ + (r - 1) * (d + 1) ∧
      ⌈((((r - 1) * (d + 1) + r) * t : ℕ) : ℝ) / 2⌉₊ + (r - 1) * (d + 1) ≤
        (t + 1) * ((r - 1) * (d + 1)) := by
  rw [ceil_half]
  set D := (r - 1) * (d + 1) with hD
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hD3 : 3 * (r - 1) ≤ D := by
    rw [mul_comm, hD]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the number `t` is large
  have hL0 : 0 < Real.log (100 * r) := Real.log_pos (by linarith)
  set a := 100 * r * Real.log (100 * r) with ha
  have ha0 : 0 < a := by positivity
  have hat : a ^ 2 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have haz : a ≤ √t := Real.le_sqrt_of_sq_le hat
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) < t := (by positivity : 0 < a ^ 2).trans_le hat
    exact_mod_cast this
  have hup : ((D + r) * t + 1) / 2 + D ≤ (t + 1) * D := by
    have h1 : (D + r) * t + 1 ≤ 2 * (t * D) := by
      calc (D + r) * t + 1 ≤ (D + r) * t + t := by omega
        _ = (D + (r + 1)) * t := by ring
        _ ≤ (D + D) * t := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have h2 : ((D + r) * t + 1) / 2 ≤ t * D := by omega
    calc _ ≤ t * D + D := Nat.add_le_add_right h2 _
      _ = _ := by ring
  refine ⟨?_, hup⟩
  set n := ((D + r) * t + 1) / 2 + D with hn
  obtain ⟨q, hq, hrq, hq2⟩ := exists_isPrimePow_le hr
  set v := (q - 1) * (d + 1) with hv
  have hDv : D ≤ v := Nat.mul_le_mul_right _ (by omega)
  have hvD : v ≤ 2 * D := by
    rw [hv, hD, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hv1 : 1 ≤ v := Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (Nat.succ_pos d)
  have hL1 : 1 ≤ Real.log (100 * r) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have ht2 : 2 ≤ t := by
    have h1 : 2 ≤ a := by
      rw [ha]
      nlinarith
    have : (2 : ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have hvn : v + 1 ≤ n := by
    have h1 : (D + r) * 2 ≤ (D + r) * t := Nat.mul_le_mul_left _ ht2
    omega
  refine (guarantees_of_lt hr hq hrq hvn ?_).topNumber_le
  rw [← cast_sub_one_mul hq.one_lt.le, ← hv, show (n : ℝ) * (d + 1) * (q - 1) = n * v by
    rw [hv, cast_sub_one_mul hq.one_lt.le]; ring]
  -- real numbers
  have hn1 : ((D : ℝ) + r) * t / 2 + D ≤ n := by
    have h1 : (D + r) * t + 2 * D ≤ 2 * n := by omega
    have h2 : ((D : ℝ) + r) * t + 2 * D ≤ 2 * n := by exact_mod_cast h1
    linarith
  have hn2 : (n : ℝ) ≤ (t + 1) * D := by exact_mod_cast hup
  have hDv' : (D : ℝ) ≤ v := by exact_mod_cast hDv
  have hvD' : (v : ℝ) ≤ 2 * D := by exact_mod_cast hvD
  have hDr : (D : ℝ) / 3 ≤ D - r := by
    have h1 : 3 * r ≤ D + 3 := by omega
    have h2 : 3 * (r : ℝ) ≤ D + 3 := by exact_mod_cast h1
    linarith
  have hv0 : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hD0 : (0 : ℝ) < D := by linarith
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hn0 : (0 : ℝ) < n := by
    have : (v : ℝ) + 1 ≤ n := by exact_mod_cast hvn
    linarith
  set z := √(t : ℝ) with hz
  have hzz : z ^ 2 = t := Real.sq_sqrt (by linarith)
  -- the estimate (8)
  have h8 : 2 * √((n : ℝ) * v) * Real.log (Real.exp 1 * n / v) ≤
      4 * D * z * Real.log (2 * Real.exp 1 * z ^ 2) := by
    have h1 : √((n : ℝ) * v) ≤ 2 * D * z := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hzz]
      calc (n : ℝ) * v ≤ (t + 1) * D * (2 * D) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (D : ℝ)) (sub_nonneg.2 ht0)]
    have h2 : Real.log (Real.exp 1 * n / v) ≤ Real.log (2 * Real.exp 1 * z ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      rw [hzz, div_le_iff₀ (by linarith)]
      calc Real.exp 1 * n ≤ Real.exp 1 * ((t + 1) * D) := by gcongr
        _ ≤ Real.exp 1 * ((t + t) * v) := by gcongr
        _ = _ := by ring
    have h3 : 0 ≤ Real.log (Real.exp 1 * n / v) := zero_le_one.trans
      (one_le_log_exp_mul_div (by linarith) (by exact_mod_cast (Nat.le_succ v).trans hvn))
    calc _ ≤ 2 * (2 * D * z) * Real.log (2 * Real.exp 1 * z ^ 2) := by gcongr
      _ = _ := by ring
  -- the estimate (9)
  have h9 : D * z ^ 2 / (6 * r) < n / r - t := by
    rw [hzz, div_sub' (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hDr) (by linarith : (0 : ℝ) ≤ t)]
  have h10 := mul_log_le_of_le hr2 haz
  have h11 : 4 * D * z * Real.log (2 * Real.exp 1 * z ^ 2) ≤ D * z ^ 2 / (6 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ D * z)]
  linarith

end TopComb.TolerantTverberg
