module

public import Mathlib.Analysis.Convex.Caratheodory
public import TopComb.ColorfulCaratheodory.AvoidingComplex
public import TopComb.Combinatorics.SelectionsMeetingTests
public import TopComb.VCDimension.Inequalities

/-!
# Transversals that contain the origin in the convex hull of every large subfamily

Let `F i`, `i ∈ ι`, be a family of `N` sets of `r` points of a space of dimension `n`, such that `0`
lies in the convex hull of every `F i`, and let `((r - 1) / r) ^ m < ε ≤ 1`. If `N` is large, then
there are `m` transversals of the family such that for every subfamily of at least `ε N` sets the
part of one of the transversals in the subfamily contains `0` in its convex hull
(`TopComb.exists_epsilon_transversals`). For `ε > 1 - 1 / r` one transversal is sufficient.

* `TopComb.isLeast_card_epsilon_transversals`: the least number `m` with this property for all
  dimensions `n` is `⌊log (1 / ε) / log (r / (r - 1))⌋ + 1`. The example is a family of equal
  simplices, which requires `n ≥ r - 1` (`TopComb.exists_forall_zero_notMem_convexHull`).
* `TopComb.exists_epsilon_transversals_of_finrank`: for `n + 1 < r` the condition
  `(n / (n + 1)) ^ m < ε` is sufficient, since `0` lies in the convex hull of `n + 1` points of
  every `F i`.
* `TopComb.exists_epsilon_colorful_transversals`: the version for blocks of `r × r` points such that
  the convex hull of every column contains `0`. A transversal of a block has one point of every
  column and of every row. Here the condition is `(D / r!) ^ m < ε`, where `D` is the number of the
  derangements of `r` elements.

## The proof

The convex hull of finitely many vectors does not contain `0` if and only if a linear functional is
positive on the vectors. The sets of the points of the family with a positive value of a functional
have Vapnik–Chervonenkis dimension at most `n`, so there are at most `(r N + 1) ^ n` of them. In
every `F i` a functional is positive on at most `r - 1` points. So the statement follows from
`TopComb.exists_selections`.

## References

* P. Soberón, *Tverberg partitions as weak epsilon-nets*, Combinatorica 39 (2019), 447–458,
  arXiv:1711.11496.
-/

@[expose] public section

open Finset Module
open TopComb.AbstractConvexity TopComb.VCDimension

namespace TopComb

/-! ### Positive points of linear functionals -/

section Functionals

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

variable (W) in
/-- The sets `{x | 0 < φ x}` for linear functionals `φ` on a space of dimension `n` have the
Vapnik–Chervonenkis dimension at most `n`. -/
theorem vcDimLE_setOf_functional_pos :
    VCDimLE {S : Set W | ∃ φ : Dual ℝ W, S = {x | 0 < φ x}} (finrank ℝ W) := by
  let L : Dual ℝ W →ₗ[ℝ] W → ℝ :=
    { toFun := fun φ x => φ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := (vcDimLE_setOf_nonneg_add (fun _ => 0) L).compl
  rw [Subspace.dual_finrank_eq] at h
  refine h.anti ?_
  rintro _ ⟨φ, rfl⟩
  refine ⟨_, ⟨-φ, rfl⟩, ?_⟩
  ext x
  simp [L]

/-- A sum of the first binomial coefficients is at most a power. -/
theorem sum_range_choose_le_pow (m n : ℕ) :
    ∑ i ∈ range (n + 1), m.choose i ≤ (m + 1) ^ n := by
  rw [add_pow]
  refine sum_le_sum fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rcases le_or_gt i m with him | him
  · rw [one_pow, mul_one]
    refine (Nat.choose_le_pow_div (α := ℚ) i m |> fun h => ?_ : m.choose i ≤ m ^ i).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos hi))
    have h1 : (m.choose i : ℚ) ≤ (m ^ i : ℕ) := by
      rw [Nat.cast_pow]
      exact h.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i))
    exact_mod_cast h1
  · rw [Nat.choose_eq_zero_of_lt him]
    exact Nat.zero_le _

/-- **Selections of point sets such that large subfamilies contain the origin in their convex
hulls.** For every `i ∈ ι` and every `t ∈ T` let points `y i t c`, `c ∈ κ`, of a space of dimension
`n` be given. For each `i` and each linear functional let the share of the `t` for which the
functional is positive on all points `y i t c` be at most `q`, where `q ^ m < ε`. If `ι` is large,
then there are `m` selections `p k : ι → T` such that for every subset `G` of `ι` with at least
`ε |ι|` elements, `0` lies in the convex hull of the points `y i (p k i) c`, `i ∈ G`, for some `k`.
The points `y i t c` are values of a function on `ι × S`, and the bound for the size of `ι` depends
only on `q`, `ε`, `m`, `n` and the size of `S`. -/
theorem exists_selections_zero_mem_convexHull {q ε : ℝ} (hq : 0 ≤ q) {m : ℕ} (hqε : q ^ m < ε)
    (s n : ℕ) : ∃ N₀ : ℕ, ∀ {ι S T κ W : Type*} [Fintype ι] [Fintype S] [Fintype T] [Fintype κ]
      [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W], N₀ ≤ Fintype.card ι →
      Fintype.card S = s → 0 < Fintype.card T → finrank ℝ W = n →
      ∀ (x : ι → S → W) (g : T → κ → S),
      (∀ i (φ : Dual ℝ W), (#{t | ∀ c, 0 < φ (x i (g t c))} : ℝ) ≤ q * Fintype.card T) →
      ∃ p : Fin m → ι → T, ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (0 : W) ∈ convexHull ℝ {v | ∃ i ∈ G, ∃ c, x i (g (p k i) c) = v} := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_selections hq hqε s n
  refine ⟨N₀, fun {ι S T κ W} _ _ _ _ _ _ _ hι hS hT hW x g h => ?_⟩
  let z : ι × S → W := fun a => x a.1 a.2
  let 𝓕 : Set (Set W) := {S | ∃ φ : Dual ℝ W, S = {x | 0 < φ x}}
  have hJ : Fintype.card (indexTraces 𝓕 z) ≤ (s * Fintype.card ι + 1) ^ n := by
    rw [Fintype.card_coe, ← hW]
    refine (card_indexTraces_le (vcDimLE_setOf_functional_pos W) z).trans ?_
    refine (sum_range_choose_le_pow _ _).trans_eq ?_
    rw [Fintype.card_prod, hS, mul_comm]
  obtain ⟨p, hp⟩ := hN₀ hι hT hJ (fun B i => {t | ∀ c, (i, g t c) ∈ B.1}) (fun B i => by
    obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := mem_indexTraces.1 B.2
    refine le_trans (le_of_eq ?_) (h i φ)
    congr! with t - c
    exact (hφ (i, g t c)).symm)
  refine ⟨p, fun G hG => ?_⟩
  obtain ⟨k, hk⟩ := hp G hG
  refine ⟨k, by_contra fun h0 => ?_⟩
  have h1 : {v | ∃ i ∈ G, ∃ c, x i (g (p k i) c) = v} =
      (fun a : ι × κ => x a.1 (g (p k a.1) a.2)) '' ((G ×ˢ univ : Finset (ι × κ)) : Set _) := by
    ext v
    simp
  rw [h1, zero_notMem_convexHull_iff] at h0
  obtain ⟨φ, hφ⟩ := h0
  let B : Finset (ι × S) := {a | 0 < φ (z a)}
  have hB : B ∈ indexTraces 𝓕 z := mem_indexTraces.2 ⟨_, ⟨φ, rfl⟩, fun a => by simp [B]⟩
  obtain ⟨i, hi, hi'⟩ := hk ⟨B, hB⟩
  refine hi' (mem_filter.2 ⟨mem_univ _, fun c => mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
  exact hφ (i, c) (mem_product.2 ⟨hi, mem_univ c⟩)

omit [FiniteDimensional ℝ W] in
/-- If `0` lies in the convex hull of finitely many points, then no linear functional is positive on
all of them. -/
theorem exists_functional_nonpos {κ : Type*} {y : κ → W} (h : (0 : W) ∈ convexHull ℝ (Set.range y))
    (φ : Dual ℝ W) : ∃ c, φ (y c) ≤ 0 := by
  by_contra! hφ
  have h1 : (0 : W) ∈ {v | 0 < φ v} := by
    refine convexHull_min ?_ (convex_halfSpace_gt φ.isLinear 0) h
    rintro _ ⟨c, rfl⟩
    exact hφ c
  simp at h1

end Functionals

/-! ### Transversals -/

/-- **Transversals as weak nets for colorful Carathéodory sets.** Let `((r - 1) / r) ^ m < ε`. If
`N` is large, then for `N` families `F i` of `r` points in a space of dimension `n` with `0 ∈ conv
(F i)` there are `m` transversals `i ↦ F i (p k i)` such that for every set `G` of at least `ε N`
indices, `0` lies in the convex hull of `{F i (p k i) | i ∈ G}` for some `k`. This is the upper
bound in Theorem 2.3 of P. Soberón, *Tverberg partitions as weak epsilon-nets*, arXiv:1711.11496.
The points of one family may coincide. -/
theorem exists_epsilon_transversals {r m : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : (((r : ℝ) - 1) / r) ^ m < ε) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      N₀ ≤ Fintype.card ι → finrank ℝ W = n → ∀ F : ι → Fin r → W,
      (∀ i, (0 : W) ∈ convexHull ℝ (Set.range (F i))) →
      ∃ p : Fin m → ι → Fin r, ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (0 : W) ∈ convexHull ℝ ((fun i => F i (p k i)) '' G) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨N₀, hN₀⟩ := exists_selections_zero_mem_convexHull
    (div_nonneg (by linarith) hr0.le) hε r n
  refine ⟨N₀, fun {ι W} _ _ _ _ hι hW F hF => ?_⟩
  obtain ⟨p, hp⟩ := hN₀ (κ := Unit) hι (Fintype.card_fin r)
    (by rwa [Fintype.card_fin]) hW F
    (fun t _ => t) (fun i φ => by
      obtain ⟨c, hc⟩ := exists_functional_nonpos (hF i) φ
      rw [Fintype.card_fin, div_mul_cancel₀ _ hr0.ne', le_sub_iff_add_le]
      have h1 : #{t : Fin r | ∀ _ : Unit, 0 < φ (F i t)} < r := by
        refine (card_lt_card (filter_ssubset.2 ⟨c, mem_univ c, fun h => ?_⟩)).trans_eq
          (card_fin r)
        exact absurd (h ()) (not_lt.2 hc)
      exact_mod_cast h1)
  refine ⟨p, fun G hG => (hp G hG).imp fun k hk => ?_⟩
  convert hk using 2
  ext v
  simp

/-- **Transversals in low dimensions.** If `0` lies in the convex hull of every `F i` in a space of
dimension `n`, then the condition `(n / (n + 1)) ^ m < ε` is sufficient for `m` transversals as in
`TopComb.exists_epsilon_transversals`, for sets of any size `r`. -/
theorem exists_epsilon_transversals_of_finrank (r : ℕ) {m : ℕ} {ε : ℝ} (n : ℕ)
    (hε : ((n : ℝ) / (n + 1)) ^ m < ε) :
    ∃ N₀ : ℕ, ∀ {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      N₀ ≤ Fintype.card ι → finrank ℝ W = n → ∀ F : ι → Fin r → W,
      (∀ i, (0 : W) ∈ convexHull ℝ (Set.range (F i))) →
      ∃ p : Fin m → ι → Fin r, ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (0 : W) ∈ convexHull ℝ ((fun i => F i (p k i)) '' G) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_epsilon_transversals (r := n + 1) (m := m) (Nat.succ_pos n) (ε := ε)
    (by push_cast; rwa [add_sub_cancel_right]) n
  refine ⟨N₀, fun {ι W} _ _ _ _ hι hW F hF => ?_⟩
  have h1 : ∀ i, ∃ g : Fin (n + 1) → Fin r, (0 : W) ∈ convexHull ℝ (Set.range (F i ∘ g)) := by
    intro i
    have h0 := hF i
    rw [convexHull_eq_union] at h0
    simp only [Set.mem_iUnion] at h0
    obtain ⟨t, hts, hind, ht0⟩ := h0
    have ht : Fintype.card t ≤ Fintype.card (Fin (n + 1)) := by
      have h2 := hind.card_le_finrank_succ
      have h3 := (vectorSpan ℝ (Set.range ((↑) : t → W))).finrank_le
      rw [Fintype.card_fin]
      omega
    have : Nonempty t := (coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨0, ht0⟩)).to_subtype
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
    choose g hg using fun k => hts (Function.invFun e k).2
    refine ⟨g, convexHull_mono (fun v hv => ?_) ht0⟩
    obtain ⟨k, hk⟩ := Function.invFun_surjective e.injective ⟨v, hv⟩
    exact ⟨k, (hg k).trans (congrArg Subtype.val hk)⟩
  choose g hg using h1
  obtain ⟨p, hp⟩ := hN₀ hι hW (fun i => F i ∘ g i) hg
  exact ⟨fun k i => g i (p k i), hp⟩

/-- **Large subsets on which every coloring misses a color.** For `m` colorings of a set of `N`
elements with `r` colors there is a subset of at least `((r - 1) / r) ^ m N` elements on which each
of the colorings misses a color. -/
theorem exists_subset_forall_exists_color_ne {α : Type*} {r m : ℕ} (hr : 1 ≤ r) (X : Finset α)
    (c : Fin m → α → Fin r) :
    ∃ Y ⊆ X, (((r : ℝ) - 1) / r) ^ m * #X ≤ #Y ∧ ∀ k, ∃ j, ∀ x ∈ Y, c k x ≠ j := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  induction m with
  | zero => exact ⟨X, Subset.rfl, by simp, fun k => k.elim0⟩
  | succ m ih =>
    obtain ⟨Y, hYX, hY, h⟩ := ih fun k => c k.succ
    -- the smallest color class of the first coloring in `Y`
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin r)), (#{x ∈ Y | c 0 x = j} : ℝ) ≤ #Y / r := by
      refine exists_le_of_sum_le ⟨⟨0, hr⟩, mem_univ _⟩ ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr0.ne',
        ← Nat.cast_sum, card_eq_sum_card_fiberwise (f := c 0) (t := univ) fun _ _ => mem_univ _]
    refine ⟨{x ∈ Y | c 0 x ≠ j}, (filter_subset _ _).trans hYX, ?_, Fin.cases ⟨j, fun x hx =>
      (mem_filter.1 hx).2⟩ fun k => (h k).imp fun i hi x hx => hi x (mem_filter.1 hx).1⟩
    have h1 : (#{x ∈ Y | c 0 x = j} : ℝ) + #{x ∈ Y | c 0 x ≠ j} = #Y := by
      exact_mod_cast card_filter_add_card_filter_not (s := Y) fun x => c 0 x = j
    calc (((r : ℝ) - 1) / r) ^ (m + 1) * #X
        = ((r : ℝ) - 1) / r * ((((r : ℝ) - 1) / r) ^ m * #X) := by ring
      _ ≤ ((r : ℝ) - 1) / r * #Y :=
          mul_le_mul_of_nonneg_left hY (div_nonneg (by linarith) hr0.le)
      _ = #Y - #Y / r := by
          field_simp
      _ ≤ _ := by linarith

/-- **A simplex.** In a space of dimension at least `r - 1` there are `r` points such that `0` lies
in their convex hull, but not in the convex hull of all but one of the points. -/
theorem exists_simplex_zero_mem_convexHull {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {r : ℕ} (hr : 1 ≤ r) (hW : r ≤ finrank ℝ W + 1) :
    ∃ v : Fin r → W, Function.Injective v ∧ (0 : W) ∈ convexHull ℝ (Set.range v) ∧
      ∀ j, (0 : W) ∉ convexHull ℝ (v '' {i | i ≠ j}) := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by omega⟩
  let b := finBasis ℝ W
  let w : Fin l → W := fun i => b (Fin.castLE (by omega) i)
  have hw : LinearIndependent ℝ w := b.linearIndependent.comp _ (Fin.castLE_injective _)
  let v : Fin (l + 1) → W := Fin.cons (-∑ i, w i) w
  have hsum : ∑ i, v i = 0 := by simp [v, Fin.sum_univ_succ]
  -- a functional with the value `-l` at `v j` and the value `1` at the other points
  have h1 : ∀ j, ∃ φ : Dual ℝ W, ∀ i, φ (v i) = if i = j then -(l : ℝ) else 1 := by
    intro j
    let u : Fin (l + 1) → ℝ := fun i => if i = j then -(l : ℝ) else 1
    have hu : ∑ i, u i = 0 := by
      have h2 : ∀ i, u i = 1 - if i = j then (l + 1 : ℝ) else 0 := fun i => by
        simp only [u]
        split_ifs <;> ring
      simp [h2, sum_sub_distrib]
    refine ⟨b.constr ℝ fun i => if h : (i : ℕ) < l then u (Fin.succ ⟨i, h⟩) else 0, fun i => ?_⟩
    have h2 : ∀ i : Fin l, b.constr ℝ (fun i : Fin (finrank ℝ W) =>
        if h : (i : ℕ) < l then u (Fin.succ ⟨i, h⟩) else 0) (w i) = u i.succ := fun i => by
      rw [Basis.constr_basis, dite_eq_left (by simp)]
      rfl
    change _ = u i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [v, Fin.cons_zero, map_neg, map_sum, h2]
      rw [Fin.sum_univ_succ] at hu
      linarith
    · simp only [v, Fin.cons_succ, h2]
  refine ⟨v, fun i j hij => ?_, ?_, fun j hj => ?_⟩
  · obtain ⟨φ, hφ⟩ := h1 i
    by_contra hne
    have h2 := (hφ i).symm.trans ((congrArg φ hij).trans (hφ j))
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h2
    linarith [Nat.cast_nonneg (α := ℝ) l]
  · have h2 : ∑ i, (l + 1 : ℝ)⁻¹ • v i = 0 := by rw [← smul_sum, hsum, smul_zero]
    rw [← h2]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun i _ =>
      subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    exact mul_inv_cancel₀ (by positivity)
  · obtain ⟨φ, hφ⟩ := h1 j
    have h2 : (0 : W) ∈ {v | 0 < φ v} := by
      refine convexHull_min ?_ (convex_halfSpace_gt φ.isLinear 0) hj
      rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_ofPred_eq, hφ, ite_eq_right hi]
      exact one_pos
    simp at h2

/-- **The number of transversals is sufficient only if `((r - 1) / r) ^ m < ε`**, the lower bound in
Theorem 2.3 of P. Soberón, *Tverberg partitions as weak epsilon-nets*, arXiv:1711.11496. In a space
of dimension at least `r - 1` there is a set of `r` points with `0` in the convex hull such that for
any `m` transversals of `N` copies of the set, `0` is not in the convex hulls of the parts of the
transversals in some `((r - 1) / r) ^ m N` of the copies. -/
theorem exists_forall_zero_notMem_convexHull {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {r : ℕ} (hr : 1 ≤ r) (hW : r ≤ finrank ℝ W + 1) :
    ∃ v : Fin r → W, Function.Injective v ∧ (0 : W) ∈ convexHull ℝ (Set.range v) ∧
      ∀ {ι : Type*} [Fintype ι] {m : ℕ} (p : Fin m → ι → Fin r), ∃ G : Finset ι,
        (((r : ℝ) - 1) / r) ^ m * Fintype.card ι ≤ #G ∧
          ∀ k, (0 : W) ∉ convexHull ℝ ((fun i => v (p k i)) '' G) := by
  obtain ⟨v, hv, hv0, hv1⟩ := exists_simplex_zero_mem_convexHull hr hW
  refine ⟨v, hv, hv0, fun {ι} _ m p => ?_⟩
  obtain ⟨G, -, hG, h⟩ := exists_subset_forall_exists_color_ne hr univ p
  refine ⟨G, hG, fun k hk => ?_⟩
  obtain ⟨j, hj⟩ := h k
  refine hv1 j (convexHull_mono ?_ hk)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨p k i, hj i hi, rfl⟩

/-- The condition `((r - 1) / r) ^ m < ε` in terms of logarithms. For `r = 1` the denominator
`log (r / (r - 1))` has the value `0`, and so has the quotient. -/
theorem sub_one_div_pow_lt_iff {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    (((r : ℝ) - 1) / r) ^ m < ε ↔
      ⌊Real.log (1 / ε) / Real.log (r / ((r : ℝ) - 1))⌋₊ + 1 ≤ m := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [pow_lt_iff_floor_log_div_log_lt (div_nonneg (by linarith) hr0.le)
    ((div_lt_one hr0).2 (by linarith)) hε hε1, Nat.succ_le_iff, one_div, Real.log_inv,
    ← inv_div (r - 1 : ℝ), Real.log_inv, neg_div_neg_eq]

/-- **The number of transversals.** Let `r ≥ 1` and `0 < ε ≤ 1`. The number
`⌊log (1 / ε) / log (r / (r - 1))⌋ + 1` is the least `m` such that for every `n` and every large `N`
all families of `N` sets `F i` of `r` points of `ℝ^n` with `0 ∈ conv (F i)` have `m` transversals
such that for every subfamily of at least `ε N` sets the part of some transversal in the subfamily
contains `0` in its convex hull. This is Theorem 2.3 of P. Soberón, *Tverberg partitions as weak
epsilon-nets*, arXiv:1711.11496. -/
theorem isLeast_card_epsilon_transversals {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsLeast {m : ℕ | ∀ n : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : Fin N → Fin r → Fin n → ℝ,
      (∀ i, Function.Injective (F i)) →
      (∀ i, (0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range (F i))) →
      ∃ p : Fin m → Fin N → Fin r, ∀ G : Finset (Fin N), ε * N ≤ #G →
        ∃ k, (0 : Fin n → ℝ) ∈ convexHull ℝ ((fun i => F i (p k i)) '' G)}
      (⌊Real.log (1 / ε) / Real.log (r / ((r : ℝ) - 1))⌋₊ + 1) := by
  refine ⟨fun n => ?_, fun m hm => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := exists_epsilon_transversals hr
      ((sub_one_div_pow_lt_iff hr hε hε1 _).2 le_rfl) n
    refine ⟨N₀, fun N hN F _ hF => ?_⟩
    obtain ⟨p, hp⟩ := hN₀ (by rwa [Fintype.card_fin]) (finrank_fin_fun ℝ) F hF
    exact ⟨p, by simpa using hp⟩
  · rw [← sub_one_div_pow_lt_iff hr hε hε1]
    by_contra! hlt
    obtain ⟨N₀, hN₀⟩ := hm r
    obtain ⟨v, hv, hv0, h⟩ := exists_forall_zero_notMem_convexHull (W := Fin r → ℝ) hr (by simp)
    obtain ⟨p, hp⟩ := hN₀ N₀ le_rfl (fun _ => v) (fun _ => hv) fun _ => hv0
    obtain ⟨G, hG, hG0⟩ := h p
    obtain ⟨k, hk⟩ := hp G (le_trans (mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg _))
      (by simpa using hG))
    exact hG0 k hk

/-! ### Blocks -/

/-- **Colorful transversals of blocks.** Let `D` be the number of the derangements of `r` elements
and let `(D / r!) ^ m < ε`. If `N` is large, then for `N` arrays `B i` of `r × r` points of a space
of dimension `n` such that `0` lies in the convex hull of every column, there are `m` colorful
transversals `P k`, given by permutations `σ k i` of the rows, such that for every set `G` of at
least `ε N` indices, `0` lies in the convex hull of the points `B i (σ k i c) c`, `i ∈ G`, for some
`k`. This is Theorem 4.4 of P. Soberón, *Tverberg partitions as weak epsilon-nets*,
arXiv:1711.11496. -/
theorem exists_epsilon_colorful_transversals {r m : ℕ} {ε : ℝ}
    (hε : ((numDerangements r : ℝ) / r.factorial) ^ m < ε) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      N₀ ≤ Fintype.card ι → finrank ℝ W = n → ∀ B : ι → Fin r → Fin r → W,
      (∀ i c, (0 : W) ∈ convexHull ℝ (Set.range fun a => B i a c)) →
      ∃ σ : Fin m → ι → Equiv.Perm (Fin r), ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (0 : W) ∈ convexHull ℝ {v | ∃ i ∈ G, ∃ c, B i (σ k i c) c = v} := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_selections_zero_mem_convexHull (by positivity) hε (r * r) n
  refine ⟨N₀, fun {ι W} _ _ _ _ hι hW B hB => ?_⟩
  refine hN₀ (T := Equiv.Perm (Fin r)) hι (by simp) (Fintype.card_pos) hW
    (fun i (a : Fin r × Fin r) => B i a.1 a.2) (fun σ c => (σ c, c)) fun i φ => ?_
  choose f hf using fun c => exists_functional_nonpos (hB i c) φ
  rw [Fintype.card_perm, Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
  have h1 := card_forall_ne_le_numDerangements f
  rw [Fintype.card_fin] at h1
  refine Nat.cast_le.2 (le_trans (card_le_card (t := {σ | ∀ c, σ c ≠ f c}) fun σ hσ => ?_)
    (le_trans (le_of_eq (by congr!)) h1))
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  intro c hc
  have h2 := hσ c
  rw [hc] at h2
  exact absurd h2 (not_lt.2 (hf c))

end TopComb
