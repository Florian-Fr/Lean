module

public import TopComb.Arrangement.LinearSignPatterns
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import PaperLib.Topology.Dimension.GeneralPosition

/-!
# The number of Radon partitions

A Radon partition of a finite family of points divides it into two parts whose convex hulls
intersect. By Radon's theorem a family of `s ≥ n + 2` points in `ℝ^n` has a Radon partition. This
module determines the least number of Radon partitions of `s` points in `ℝ^n`: it is
`f(n, s) = ∑_{j ≤ s - n - 2} C(s - 1, j)`, and it is attained exactly by the points in general
position.

* `two_mul_card_radonPartitions_add`: the Radon partitions and the partitions by hyperplanes that
  contain none of the points are together all `2 ^ (s - 1)` partitions into two parts, where one
  part may be empty.
* `minRadonPartitions_le_card`, `card_radonPartitions_eq_iff`, `isLeast_minRadonPartitions`: the
  minimum and the case of equality.
* `minRadonPartitions_succ_succ`, `minRadonPartitions_one`, `minRadonPartitions_add_two`,
  `minRadonPartitions_add_reflect`, `minRadonPartitions_two_mul_add_two`,
  `sum_minRadonPartitions`, `minRadonPartitions_add_three`, `minRadonPartitions_two`: properties
  and values of `f(n, s)`.

A partition is not a Radon partition if and only if a hyperplane separates its parts strictly. So
the numbers come from the number of strict sign patterns of the linear functionals at the vectors
`(1, p_i)`, see `TopComb.card_linearSignPatterns_le`.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
* T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition*, IEEE Trans. Electron. Comput. 14 (1965), 326–334.
-/

@[expose] public section

open Finset Module

namespace TopComb.RadonPartitions

/-! ### The function `f(n, s)` -/

/-- The least number `f(n, s) = ∑_{j = 0}^{s - n - 2} C(s - 1, j)` of Radon partitions of `s` points
in `ℝ^n`. -/
def minRadonPartitions (n s : ℕ) : ℕ := ∑ j ∈ range (s - n - 1), (s - 1).choose j

/-- There is no Radon partition of `s ≤ n + 1` affinely independent points. -/
theorem minRadonPartitions_of_le {n s : ℕ} (h : s ≤ n + 1) : minRadonPartitions n s = 0 := by
  rw [minRadonPartitions, show s - n - 1 = 0 by lia, range_zero, sum_empty]

/-- **The recursion** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula
(8.1)): `f(n + 1, s + 1) = f(n + 1, s) + f(n, s)`. -/
theorem minRadonPartitions_succ_succ (n s : ℕ) :
    minRadonPartitions (n + 1) (s + 1) =
      minRadonPartitions (n + 1) s + minRadonPartitions n s := by
  by_cases h : s ≤ n + 1
  · rw [minRadonPartitions_of_le (by lia), minRadonPartitions_of_le (by lia),
      minRadonPartitions_of_le h]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + n + 2 := ⟨s - n - 2, by lia⟩
  simp only [minRadonPartitions]
  rw [show k + n + 2 + 1 - (n + 1) - 1 = k + 1 by lia, show k + n + 2 - (n + 1) - 1 = k by lia,
    show k + n + 2 - n - 1 = k + 1 by lia, show k + n + 2 + 1 - 1 = (k + n + 1) + 1 by lia,
    show k + n + 2 - 1 = k + n + 1 by lia, sum_range_succ', sum_range_succ' _ k]
  simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right]
  ring

/-- The complementary sums of binomial coefficients. -/
theorem sum_add_minRadonPartitions {n s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ range (n + 1), (s - 1).choose i + minRadonPartitions n s = 2 ^ (s - 1) := by
  by_cases h : s ≤ n + 1
  · rw [minRadonPartitions_of_le h, add_zero, ← Nat.sum_range_choose, Nat.sub_add_cancel hs]
    symm
    refine sum_subset (range_subset_range.2 h) fun i _ hi ↦ Nat.choose_eq_zero_of_lt ?_
    rw [mem_range] at hi
    lia
  obtain ⟨k, rfl⟩ : ∃ k, s = n + 1 + k + 1 := ⟨s - n - 2, by lia⟩
  rw [Nat.add_sub_cancel, ← Nat.sum_range_choose, minRadonPartitions,
    show n + 1 + k + 1 - n - 1 = k + 1 by lia, Nat.add_sub_cancel,
    show n + 1 + k + 1 = n + 1 + (k + 1) by lia, sum_range_add _ (n + 1), Nat.add_left_cancel_iff,
    ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [← Nat.choose_symm (by lia)]
  congr 1
  lia

/-- **Complementary dimensions** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
formula (8.20)): `f(n, s) + f(s - n - 2, s) = 2 ^ (s - 1)` for `s ≥ n + 2`. -/
theorem minRadonPartitions_add_reflect {n s : ℕ} (hs : n + 2 ≤ s) :
    minRadonPartitions n s + minRadonPartitions (s - n - 2) s = 2 ^ (s - 1) := by
  rw [← sum_add_minRadonPartitions (n := s - n - 2) (by lia : 1 ≤ s), minRadonPartitions,
    show s - n - 2 + 1 = s - n - 1 by lia]

/-- **Points on a line** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula
(8.2)): `f(1, s) = 2 ^ (s - 1) - s` for `s ≥ 1`. -/
theorem minRadonPartitions_one {s : ℕ} (hs : 1 ≤ s) :
    minRadonPartitions 1 s = 2 ^ (s - 1) - s := by
  have h := sum_add_minRadonPartitions (n := 1) hs
  rw [sum_range_succ, sum_range_one, Nat.choose_zero_right, Nat.choose_one_right] at h
  lia

/-- **Radon's theorem in general position** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, formula (8.2)): `f(n, n + 2) = 1`. -/
theorem minRadonPartitions_add_two (n : ℕ) : minRadonPartitions n (n + 2) = 1 := by
  simp [minRadonPartitions]

/-- J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula (8.23):
`f(n, n + 3) = n + 3`. -/
theorem minRadonPartitions_add_three (n : ℕ) : minRadonPartitions n (n + 3) = n + 3 := by
  rw [minRadonPartitions, show n + 3 - n - 1 = 2 by lia, sum_range_succ, sum_range_one,
    Nat.choose_zero_right, Nat.choose_one_right]
  lia

/-- J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula (8.21):
`f(n, 2 n + 2) = 2 ^ (2 n)`. -/
theorem minRadonPartitions_two_mul_add_two (n : ℕ) :
    minRadonPartitions n (2 * n + 2) = 2 ^ (2 * n) := by
  have h := minRadonPartitions_add_reflect (n := n) (s := 2 * n + 2) (by lia)
  rw [show 2 * n + 2 - n - 2 = n by lia, show 2 * n + 2 - 1 = 2 * n + 1 by lia, pow_succ] at h
  lia

/-- **Points in the plane** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
formula (8.23)): `f(2, s) = 2 ^ (s - 1) - s (s - 1) / 2 - 1` for `s ≥ 1`. -/
theorem minRadonPartitions_two {s : ℕ} (hs : 1 ≤ s) :
    minRadonPartitions 2 s = 2 ^ (s - 1) - s * (s - 1) / 2 - 1 := by
  have h := sum_add_minRadonPartitions (n := 2) hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by lia⟩
  rw [sum_range_succ, sum_range_succ, sum_range_one, Nat.add_sub_cancel, Nat.choose_zero_right,
    Nat.choose_one_right] at h
  have h2 := Nat.choose_two_right (t + 1)
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at h2
  rw [← h2, Nat.add_sub_cancel]
  lia

/-- J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula (8.22):
`∑_{i = 1}^{s - 3} f(i, s) = (s - 3) 2 ^ (s - 2)` for `s ≥ 3`. -/
theorem sum_minRadonPartitions {s : ℕ} (hs : 3 ≤ s) :
    ∑ i ∈ range (s - 3), minRadonPartitions (i + 1) s = (s - 3) * 2 ^ (s - 2) := by
  have h : ∑ i ∈ range (s - 3), minRadonPartitions (i + 1) s +
      ∑ i ∈ range (s - 3), minRadonPartitions (i + 1) s = (s - 3) * 2 ^ (s - 1) := by
    conv_lhs => rw [← sum_range_reflect (fun i ↦ minRadonPartitions (i + 1) s)]
    conv_lhs => rw [sum_range_reflect (fun i ↦ minRadonPartitions (i + 1) s)]
    nth_rewrite 2 [← sum_range_reflect]
    rw [← sum_add_distrib, sum_congr rfl fun i hi ↦ ?_, sum_const, card_range, smul_eq_mul]
    rw [mem_range] at hi
    rw [← minRadonPartitions_add_reflect (n := i + 1) (s := s) (by lia)]
    congr 2
    lia
  rw [show s - 1 = s - 2 + 1 by lia, pow_succ] at h
  lia

/-! ### Radon partitions and sign patterns -/

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The sets `A` and `Aᶜ` form a Radon partition of the family `p`: the convex hulls of the
corresponding points intersect. In particular both sets are nonempty. -/
def IsRadonPart (p : ι → E) (A : Finset ι) : Prop :=
  (convexHull ℝ (p '' (A : Set ι)) ∩ convexHull ℝ (p '' (A : Set ι)ᶜ)).Nonempty

/-- The Radon partitions `{A, Aᶜ}` of a finite family of points. -/
noncomputable def radonPartitions (p : ι → E) : Finset (Finset (Finset ι)) :=
  haveI := Classical.decPred (IsRadonPart p)
  (univ.filter (IsRadonPart p)).image fun A ↦ {A, Aᶜ}

omit [Fintype ι] [DecidableEq ι] in
theorem IsRadonPart.nonempty {p : ι → E} {A : Finset ι} (h : IsRadonPart p A) : A.Nonempty := by
  obtain ⟨x, hx, -⟩ := h
  simpa using convexHull_nonempty_iff.1 ⟨x, hx⟩

theorem isRadonPart_compl_iff {p : ι → E} {A : Finset ι} :
    IsRadonPart p Aᶜ ↔ IsRadonPart p A := by
  rw [IsRadonPart, IsRadonPart, coe_compl, compl_compl, Set.inter_comm]

/-- Every Radon partition consists of two sets. -/
theorem two_mul_card_radonPartitions (p : ι → E) [DecidablePred (IsRadonPart p)] :
    2 * #(radonPartitions p) = #(univ.filter (IsRadonPart p)) := by
  classical
  rw [radonPartitions, card_eq_sum_card_image (fun A : Finset ι ↦ ({A, Aᶜ} : Finset (Finset ι)))
    (univ.filter (IsRadonPart p)), sum_congr rfl fun P hP ↦ ?_, sum_const, smul_eq_mul, mul_comm]
  · congr!
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
  have hA := (mem_filter.1 hA).2
  have hne : A ≠ Aᶜ := fun h ↦ by
    obtain ⟨i, hi⟩ := hA.nonempty
    exact (mem_compl.1 (h ▸ hi)) hi
  rw [← card_pair hne]
  congr 1
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, hB⟩
    have : B ∈ ({A, Aᶜ} : Finset (Finset ι)) := hB ▸ mem_insert_self _ _
    simpa using this
  · rintro (rfl | rfl)
    · exact ⟨hA, rfl⟩
    · exact ⟨isRadonPart_compl_iff.2 hA, by rw [compl_compl, pair_comm]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Radon partitions do not change under injective linear maps. -/
theorem isRadonPart_comp_iff {F : Type*} [AddCommGroup F] [Module ℝ F] {p : ι → E} {A : Finset ι}
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) :
    IsRadonPart (fun i ↦ f (p i)) A ↔ IsRadonPart p A := by
  have h : ∀ S : Set ι, convexHull ℝ ((fun i ↦ f (p i)) '' S) = f '' convexHull ℝ (p '' S) := by
    intro S
    rw [f.image_convexHull, Set.image_image]
  rw [IsRadonPart, h, h, ← Set.image_inter hf, Set.image_nonempty, IsRadonPart]

/-- **Radon partitions and hyperplanes**: the sets `A` and `Aᶜ` do not form a Radon partition if and
only if a hyperplane separates the corresponding points strictly. -/
theorem not_isRadonPart_iff [FiniteDimensional ℝ E] {p : ι → E} {A : Finset ι} :
    ¬ IsRadonPart p A ↔
      IsLinearSignPattern (fun i ↦ ((1 : ℝ), p i)) (fun i ↦ decide (i ∈ A)) := by
  constructor
  · intro h
    let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    rw [← isRadonPart_comp_iff e.toLinearMap e.injective, IsRadonPart,
      Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h
    have hc : ∀ S : Set ι, IsCompact (convexHull ℝ ((fun i ↦ e.toLinearMap (p i)) '' S)) :=
      fun S ↦ (S.toFinite.image _).isCompact_convexHull ℝ
    obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
      (hc _) (convex_convexHull ℝ _) (hc _).isClosed h.symm
    refine ⟨(f.toLinearMap ∘ₗ e.toLinearMap) ∘ₗ LinearMap.snd ℝ ℝ E -
      v • LinearMap.fst ℝ ℝ E, fun i ↦ ?_⟩
    have h1 : ∀ i, ((f.toLinearMap ∘ₗ e.toLinearMap) ∘ₗ LinearMap.snd ℝ ℝ E -
      v • LinearMap.fst ℝ ℝ E) ((1 : ℝ), p i) = f (e (p i)) - v := by simp
    rw [h1]
    by_cases hi : i ∈ A
    · have := hv _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ (mem_coe.2 hi)))
      simpa [patternSign, hi] using this
    · have := hu _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _
        (show i ∈ (A : Set ι)ᶜ by simpa using hi)))
      simp only [LinearEquiv.coe_coe] at this
      simp only [patternSign, hi, decide_false, Bool.false_eq_true, ite_false]
      linarith
  · rintro ⟨φ, hφ⟩ ⟨x, hx, hx'⟩
    have h1 : ∀ y : E, φ ((1 : ℝ), y) = φ ((1 : ℝ), 0) + (φ ∘ₗ LinearMap.inr ℝ ℝ E) y := by
      intro y
      rw [LinearMap.comp_apply, LinearMap.inr_apply, ← map_add]
      simp
    have h2 : -φ ((1 : ℝ), 0) < (φ ∘ₗ LinearMap.inr ℝ ℝ E) x := by
      refine convexHull_min ?_ (convex_halfSpace_gt (φ ∘ₗ LinearMap.inr ℝ ℝ E).isLinear _) hx
      rintro _ ⟨i, hi, rfl⟩
      have := hφ i
      rw [h1] at this
      simp only [patternSign, mem_coe.1 hi, decide_true, ite_true, one_mul] at this
      rw [Set.mem_ofPred_eq]
      linarith
    have h3 : (φ ∘ₗ LinearMap.inr ℝ ℝ E) x < -φ ((1 : ℝ), 0) := by
      refine convexHull_min ?_ (convex_halfSpace_lt (φ ∘ₗ LinearMap.inr ℝ ℝ E).isLinear _) hx'
      rintro _ ⟨i, hi, rfl⟩
      have := hφ i
      rw [h1] at this
      simp only [patternSign, show i ∉ A by simpa using hi, decide_false, Bool.false_eq_true,
        ite_false] at this
      rw [Set.mem_ofPred_eq]
      linarith
    exact lt_asymm h2 h3

/-- **Radon partitions and separations**: twice the number of Radon partitions and the number of
sign patterns of affine functions at the `s` points together are `2 ^ s`. -/
theorem two_mul_card_radonPartitions_add [FiniteDimensional ℝ E] (p : ι → E) :
    2 * #(radonPartitions p) + #(linearSignPatterns fun i ↦ ((1 : ℝ), p i)) =
      2 ^ Fintype.card ι := by
  classical
  rw [two_mul_card_radonPartitions, ← Fintype.card_finset, ← card_univ,
    ← card_filter_add_card_filter_not (s := (univ : Finset (Finset ι))) (IsRadonPart p),
    Nat.add_left_cancel_iff]
  symm
  refine card_bij (fun A _ i ↦ decide (i ∈ A)) (fun A hA ↦ ?_) (fun A _ B _ h ↦ ?_) fun u hu ↦ ?_
  · exact mem_linearSignPatterns.2 (not_isRadonPart_iff.1 (mem_filter.1 hA).2)
  · ext i
    simpa using congrFun h i
  · have h1 : (fun i ↦ decide (i ∈ univ.filter fun i ↦ u i = true)) = u := by
      ext i
      simp
    refine ⟨univ.filter fun i ↦ u i = true, mem_filter.2 ⟨mem_univ _, ?_⟩, h1⟩
    rw [not_isRadonPart_iff, h1]
    exact mem_linearSignPatterns.1 hu

/-! ### The minimum -/

/-- Any at most `n + 1` of the points are affinely independent. -/
def IsAffineGeneralPosition (n : ℕ) (p : ι → E) : Prop :=
  ∀ T : Finset ι, #T ≤ n + 1 → AffineIndependent ℝ fun i : T ↦ p i

omit [Fintype ι] [DecidableEq ι] in
theorem isLinearGeneralPosition_iff {p : ι → E} :
    IsLinearGeneralPosition (n + 1) (fun i ↦ ((1 : ℝ), p i)) ↔ IsAffineGeneralPosition n p := by
  refine forall_congr' fun T ↦ imp_congr_right fun _ ↦ ?_
  rw [LinearIndepOn, Fintype.linearIndependent_iff, affineIndependent_iff_of_fintype]
  refine forall_congr' fun w ↦ ⟨fun h hw h0 ↦ h ?_, fun h h0 ↦ ?_⟩
  · rw [weightedVSub_eq_linear_combination _ hw] at h0
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using hw
    · simpa [Prod.snd_sum] using h0
  · have h1 : ∑ i, w i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst h0
    refine h h1 ?_
    rw [weightedVSub_eq_linear_combination _ h1]
    simpa [Prod.snd_sum] using congrArg Prod.snd h0

/-- **The least number of Radon partitions** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, Satz 4): `s` points in a real vector space of dimension at most `n` have at
least `f(n, s) = ∑_{j = 0}^{s - n - 2} C(s - 1, j)` Radon partitions. -/
theorem minRadonPartitions_le_card [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ n) (p : ι → E) :
    minRadonPartitions n (Fintype.card ι) ≤ #(radonPartitions p) := by
  cases isEmpty_or_nonempty ι
  · rw [minRadonPartitions_of_le (by simp)]
    exact Nat.zero_le _
  have hs : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h1 := two_mul_card_radonPartitions_add p
  have h2 := card_linearSignPatterns_le (V := ℝ × E) (d := n + 1)
    (by rw [finrank_prod, finrank_self]; lia) fun i ↦ ((1 : ℝ), p i)
  have h3 := sum_add_minRadonPartitions (n := n) hs
  have h4 : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  lia

/-- **Equality for points in general position** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, Satz 4 (8.4)): `s` points in a real vector space of dimension at most `n`
have exactly `f(n, s)` Radon partitions if and only if they are in general position, that is, any at
most `n + 1` of them are affinely independent. -/
theorem card_radonPartitions_eq_iff [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ n) (p : ι → E) :
    #(radonPartitions p) = minRadonPartitions n (Fintype.card ι) ↔
      IsAffineGeneralPosition n p := by
  cases isEmpty_or_nonempty ι
  · rw [minRadonPartitions_of_le (by simp)]
    refine ⟨fun _ T _ ↦ ?_, fun _ ↦ ?_⟩
    · have : IsEmpty T := ⟨fun i ↦ isEmptyElim (i : ι)⟩
      exact affineIndependent_of_subsingleton ℝ _
    · classical
      rw [card_eq_zero, radonPartitions, image_eq_empty, filter_eq_empty_iff]
      intro A _ hA
      obtain ⟨i, -⟩ := hA.nonempty
      exact isEmptyElim i
  have hs : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h1 := two_mul_card_radonPartitions_add p
  have h2 := card_linearSignPatterns_eq_iff (V := ℝ × E) (d := n + 1)
    (by rw [finrank_prod, finrank_self]; lia) fun i ↦ ((1 : ℝ), p i)
  have h3 := sum_add_minRadonPartitions (n := n) hs
  have h4 : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  rw [← isLinearGeneralPosition_iff, ← h2]
  lia

/-- **The minimum is attained** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
Satz 4 (8.3)): for `n ≥ 1` the least number of Radon partitions of a set of `s` points in `ℝ^n` is
`f(n, s) = ∑_{j = 0}^{s - n - 2} C(s - 1, j)`. -/
theorem isLeast_minRadonPartitions (hn : 1 ≤ n) (s : ℕ) :
    IsLeast {k | ∃ P : Finset (EuclideanSpace ℝ (Fin n)), #P = s ∧
      #(radonPartitions fun x : P ↦ (x : EuclideanSpace ℝ (Fin n))) = k}
      (minRadonPartitions n s) := by
  classical
  constructor
  · let p : Fin s → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.momentCurve n (i : ℕ)
    have hp : Function.Injective p := fun i j h ↦
      Fin.ext (by exact_mod_cast EuclideanSpace.momentCurve_injective hn h)
    have hP : #(univ.image p) = s := by rw [card_image_of_injective _ hp, card_fin]
    refine ⟨univ.image p, hP, ?_⟩
    have h1 := (card_radonPartitions_eq_iff (n := n) (by simp)
      fun x : (univ.image p : Finset _) ↦ (x : EuclideanSpace ℝ (Fin n))).2 fun T hT ↦ ?_
    · rwa [Fintype.card_coe, hP] at h1
    choose g hg using fun x : (univ.image p : Finset _) ↦ mem_image.1 x.2
    have h2 := EuclideanSpace.inGeneralPosition_momentCurve (d := n)
      (t := fun x : (univ.image p : Finset _) ↦ (((g x : Fin s) : ℕ) : ℝ)) (fun x y h ↦ ?_) T hT
    · convert h2 using 2 with x
      exact (hg x.1).2.symm
    · have h3 : g x = g y := Fin.ext (Nat.cast_injective (R := ℝ) h)
      exact Subtype.ext ((hg x).2.symm.trans ((congrArg p h3).trans (hg y).2))
  · rintro k ⟨P, hP, rfl⟩
    have := minRadonPartitions_le_card (n := n) (by simp)
      fun x : P ↦ (x : EuclideanSpace ℝ (Fin n))
    rwa [Fintype.card_coe, hP] at this

end TopComb.RadonPartitions
