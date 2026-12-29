module

public import TopComb.Convex.PlanarDivisiblePoints
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Partitions whose convex hulls intersect in a set of positive dimension

A finite set `X` in a real vector space of dimension `d` is `(r, k)`-divisible if it can be
partitioned into `r` parts whose convex hulls intersect in a set of dimension at least `k`. By
Tverberg's theorem every set of `(d + 1)(r - 1) + 1` points is `(r, 0)`-divisible. This module
contains results on `(r, 1)`-divisible sets without a condition on the position of the points.

* `exists_ne_isDivisiblePoint`: a set of `2 d (r - 1) + 2` points has two different `r`-divisible
  points, that is, common points of the convex hulls of `r` disjoint subsets, for possibly different
  subsets.
* `exists_subset_ne_isDivisiblePoint`: already a subset of `(d + 1)(r - 1) + 2` points has two
  different `r`-divisible points.
* `isDivisible_one_of_card`: a set of `2 (d + 1)(r - 1) + 1` points is `(r, 1)`-divisible, `r ≥ 2`.
* `isDivisible_one_of_convex`: a set of `2 d (r - 1) + 2` points whose `r`-divisible points form a
  convex set is `(r, 1)`-divisible, and so is one of its subsets with at most `(d + 1) r` points
  (`exists_subset_isDivisible_one_of_convex`).
* `isDivisible_one_of_finrank_eq_two`: a set of `4 (r - 1) + 2` points in the plane is
  `(r, 1)`-divisible.
* `isDivisiblePoint_crossBasis_iff`, `not_isDivisible_one_crossBasis`: the `2 d (r - 1) + 1` points
  `a e_i` with integers `|a| ≤ r - 1` have the origin as the only `r`-divisible point.

## References

* J. R. Reay, *Several generalizations of Tverberg's theorem*, Israel J. Math. 34 (1979), 238–244.
* J. Eckhoff, *On a class of convex polytopes*, Israel J. Math. 23 (1976), 332–336.
-/

@[expose] public section

open Finset Module

namespace TopComb.DivisibleSets

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ} {X Y : Finset V}

/-- The set `X` is `(r, k)`-divisible: there is a partition of `X` into `r` parts, the classes of a
colouring `c`, whose convex hulls intersect in a nonempty set of dimension at least `k`. -/
def IsDivisible (r k : ℕ) (X : Finset V) : Prop :=
  ∃ c : V → Fin r, (⋂ i, convexHull ℝ {v | v ∈ X ∧ c v = i}).Nonempty ∧
    k ≤ finrank ℝ (vectorSpan ℝ (⋂ i, convexHull ℝ {v | v ∈ X ∧ c v = i}))

omit [AddCommGroup V] [Module ℝ V] in
/-- Pairwise disjoint subsets of `X` are contained in the parts of a partition of `X`. -/
theorem exists_coloring (hr : 1 ≤ r) (A : Fin r → Finset V)
    (hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l)) :
    ∃ c : V → Fin r, ∀ k, ∀ v ∈ A k, c v = k := by
  classical
  refine ⟨fun v ↦ if h : ∃ k, v ∈ A k then h.choose else ⟨0, hr⟩, fun k v hv ↦ ?_⟩
  have h : ∃ k, v ∈ A k := ⟨k, hv⟩
  simp only [h, dite_true]
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj _ _ hne) h.choose_spec hv

/-- A set is `(r, 1)`-divisible if the convex hulls of `r` disjoint subsets have two different
common points. -/
theorem isDivisible_one_of_ne [FiniteDimensional ℝ V] (hr : 1 ≤ r) {A : Fin r → Finset V}
    (hA : ∀ k, A k ⊆ X) (hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l)) {x y : V} (hxy : x ≠ y)
    (hx : ∀ k, x ∈ convexHull ℝ (A k : Set V)) (hy : ∀ k, y ∈ convexHull ℝ (A k : Set V)) :
    IsDivisible r 1 X := by
  obtain ⟨c, hc⟩ := exists_coloring hr A hdisj
  have hsub : ∀ k, convexHull ℝ (A k : Set V) ⊆ convexHull ℝ {v | v ∈ X ∧ c v = k} := fun k ↦
    convexHull_mono fun v hv ↦ ⟨hA k hv, hc k v hv⟩
  have hx' := Set.mem_iInter.2 fun k ↦ hsub k (hx k)
  have hy' := Set.mem_iInter.2 fun k ↦ hsub k (hy k)
  refine ⟨c, ⟨x, hx'⟩, ?_⟩
  have hmem := vsub_mem_vectorSpan ℝ hx' hy'
  rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
  intro h0
  rw [h0, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hmem
  exact hxy hmem

/-- An `(r, 1)`-divisible set has `r` disjoint subsets whose convex hulls have two different common
points. -/
theorem IsDivisible.exists_ne (h : IsDivisible r 1 X) :
    ∃ A : Fin r → Finset V, (∀ k, A k ⊆ X) ∧ (∀ k l, k ≠ l → Disjoint (A k) (A l)) ∧
      ∃ x y, x ≠ y ∧ ∀ k, x ∈ convexHull ℝ (A k : Set V) ∧ y ∈ convexHull ℝ (A k : Set V) := by
  classical
  obtain ⟨c, hne, hdim⟩ := h
  have hnt : (⋂ i, convexHull ℝ {v | v ∈ X ∧ c v = i}).Nontrivial := by
    rw [← Set.not_subsingleton_iff]
    intro hsub
    rw [(vectorSpan_eq_bot_iff_subsingleton ℝ).2 hsub, finrank_bot] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  refine ⟨fun k ↦ X.filter fun v ↦ c v = k, fun k ↦ filter_subset _ _, fun k l hkl ↦ ?_,
    x, y, hxy, fun k ↦ ?_⟩
  · refine Finset.disjoint_left.2 fun v hv hv' ↦ hkl ?_
    exact (mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2
  · rw [coe_filter]
    exact ⟨Set.mem_iInter.1 hx k, Set.mem_iInter.1 hy k⟩

/-- Divisible points of a subset are divisible points of the set. -/
theorem isDivisiblePoint_mono (hYX : Y ⊆ X) {x : V} (h : IsDivisiblePoint r Y x) :
    IsDivisiblePoint r X x := by
  obtain ⟨A, hA, hdisj, hx⟩ := h
  exact ⟨A, fun k ↦ (hA k).trans hYX, hdisj, hx⟩

/-- Divisibility passes to larger sets. -/
theorem IsDivisible.mono_one [FiniteDimensional ℝ V] (hr : 1 ≤ r) (hYX : Y ⊆ X)
    (h : IsDivisible r 1 Y) : IsDivisible r 1 X := by
  obtain ⟨A, hA, hdisj, x, y, hxy, hmem⟩ := h.exists_ne
  exact isDivisible_one_of_ne hr (fun k ↦ (hA k).trans hYX) hdisj hxy (fun k ↦ (hmem k).1)
    fun k ↦ (hmem k).2

/-! ### Two divisible points -/

/-- A finite set can be listed in the order of a linear functional that is injective on it. -/
theorem exists_enumeration (X : Finset V) {N : ℕ} (hN : #X = N) :
    ∃ (φ : V →ₗ[ℝ] ℝ) (e : Fin N ↪ V), (∀ i, e i ∈ X) ∧ StrictMono fun i ↦ φ (e i) := by
  classical
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : X.offDiag ↦ (p : V × V).1 - (p : V × V).2)
    fun p ↦ sub_ne_zero.2 (mem_offDiag.1 p.2).2.2
  have hinj : Set.InjOn φ X := fun x hx y hy hxy ↦ by
    by_contra hne
    exact hφ ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hne⟩⟩ (by simp [hxy])
  have hcard : #(X.image φ) = N := by rw [card_image_of_injOn hinj, hN]
  have hex : ∀ i, ∃ v ∈ X, φ v = (X.image φ).orderEmbOfFin hcard i := fun i ↦
    mem_image.1 (orderEmbOfFin_mem _ hcard i)
  choose e he hφe using hex
  have hmono : StrictMono fun i ↦ φ (e i) := by
    simp only [hφe]
    exact ((X.image φ).orderEmbOfFin hcard).strictMono
  exact ⟨φ, ⟨e, fun i j hij ↦ hmono.injective (congrArg φ hij)⟩, he, hmono⟩

/-- The points of the enumeration `e` with indices in `[a, b)`. -/
def window {N : ℕ} (e : Fin N ↪ V) (a b : ℕ) : Finset V :=
  (univ.filter fun i : Fin N ↦ a ≤ i ∧ (i : ℕ) < b).map e

omit [AddCommGroup V] [Module ℝ V] in
theorem mem_window {N : ℕ} {e : Fin N ↪ V} {a b : ℕ} {v : V} :
    v ∈ window e a b ↔ ∃ i : Fin N, (a ≤ i ∧ (i : ℕ) < b) ∧ e i = v := by
  simp [window]

omit [AddCommGroup V] [Module ℝ V] in
theorem card_window {N : ℕ} (e : Fin N ↪ V) {a b : ℕ} (hb : b ≤ N) : #(window e a b) = b - a := by
  rw [window, card_map]
  have : (univ.filter fun i : Fin N ↦ a ≤ i ∧ (i : ℕ) < b).map Fin.valEmbedding = Ico a b := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun h ↦ ⟨⟨n, by lia⟩, h, rfl⟩⟩
  rw [← card_map Fin.valEmbedding, this, Nat.card_Ico]

/-- An `r`-divisible point of the points with indices in `[a, b)` lies below the `r`-th last of
them. -/
theorem apply_le_of_isDivisiblePoint_window (hr : 1 ≤ r) {N : ℕ} {φ : V →ₗ[ℝ] ℝ} {e : Fin N ↪ V}
    (he : StrictMono fun i ↦ φ (e i)) {a b : ℕ} {x : V}
    (hx : IsDivisiblePoint r (window e a b) x) {i : Fin N} (hi : b ≤ i + r) : φ x ≤ φ (e i) := by
  by_contra! hlt
  have h1 := hx.le_card_halfspace φ le_rfl
  have h2 : #{y ∈ window e a b | φ x ≤ φ y} ≤ #(window e (i + 1) (min b N)) := by
    refine card_le_card fun y hy ↦ ?_
    obtain ⟨hy, hxy⟩ := mem_filter.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_window.1 hy
    refine mem_window.2 ⟨j, ⟨?_, lt_min hj.2 j.2⟩, rfl⟩
    exact he.lt_iff_lt.1 (hlt.trans_le hxy)
  rw [card_window e (min_le_right _ _)] at h2
  have := i.2
  lia

/-- An `r`-divisible point of the points with indices in `[a, b)` lies above the `r`-th of them. -/
theorem le_apply_of_isDivisiblePoint_window (hr : 1 ≤ r) {N : ℕ} {φ : V →ₗ[ℝ] ℝ} {e : Fin N ↪ V}
    (he : StrictMono fun i ↦ φ (e i)) {a b : ℕ} {x : V}
    (hx : IsDivisiblePoint r (window e a b) x) {i : Fin N} (hi : i < a + r) : φ (e i) ≤ φ x := by
  by_contra! hlt
  have h1 := hx.le_card_halfspace (-φ) le_rfl
  have h2 : #{y ∈ window e a b | (-φ) x ≤ (-φ) y} ≤ #(window e a i) := by
    refine card_le_card fun y hy ↦ ?_
    obtain ⟨hy, hxy⟩ := mem_filter.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_window.1 hy
    refine mem_window.2 ⟨j, ⟨hj.1, ?_⟩, rfl⟩
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at hxy
    exact he.lt_iff_lt.1 (hxy.trans_lt hlt)
  rw [card_window e i.2.le] at h2
  lia

/-- **Two divisible points of a small subset** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, Theorem 8): a set of at least `2 d (r - 1) + 2` points in a real vector space of dimension
`d` has a subset of `(d + 1)(r - 1) + 2` points with two different `r`-divisible points. -/
theorem exists_subset_ne_isDivisiblePoint [FiniteDimensional ℝ V] (hr : 1 ≤ r)
    (hX : 2 * finrank ℝ V * (r - 1) + 2 ≤ #X) :
    ∃ Y ⊆ X, #Y = (finrank ℝ V + 1) * (r - 1) + 2 ∧
      ∃ x y, x ≠ y ∧ IsDivisiblePoint r Y x ∧ IsDivisiblePoint r Y y := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by lia⟩
  rw [Nat.add_sub_cancel] at *
  obtain ⟨X', hX', hcard⟩ := exists_subset_card_eq hX
  obtain ⟨φ, e, heX, he⟩ := exists_enumeration X' hcard
  -- The dimension is positive, since there are two different points.
  have hd : 1 ≤ finrank ℝ V := by
    by_contra! h0
    have : Subsingleton V := finrank_zero_iff.1 (Nat.lt_one_iff.1 h0)
    have := e.injective.subsingleton
    have h1 := Fintype.card_le_one_iff_subsingleton.2 this
    rw [Fintype.card_fin] at h1
    lia
  set P := finrank ℝ V * s with hP
  have hPs : s ≤ P := Nat.le_mul_of_pos_left s hd
  have hN : 2 * finrank ℝ V * s + 2 = 2 * P + 2 := by rw [hP]; ring
  have hT : (finrank ℝ V + 1) * s = P + s := by rw [hP]; ring
  -- Windows of consecutive points, the first and the last of them.
  have hw : ∀ i, ∃ w, i ≤ P - s + 1 →
      IsDivisiblePoint (s + 1) (window e i (i + (P + s + 1))) w := by
    intro i
    by_cases hi : i ≤ P - s + 1
    · obtain ⟨w, hw⟩ := exists_isDivisiblePoint (r := s + 1) (X := window e i (i + (P + s + 1)))
        (by lia) (by rw [card_window e (by lia), Nat.add_sub_cancel, mul_comm, hT]; lia)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose w hw using hw
  have hlt : φ (w 0) < φ (w (P - s + 1)) := by
    refine (apply_le_of_isDivisiblePoint_window hr he (hw 0 (by lia)) (i := ⟨P, by lia⟩)
      (by simp only; lia)).trans_lt ?_
    refine lt_of_lt_of_le ?_ (le_apply_of_isDivisiblePoint_window hr he (hw _ le_rfl)
      (i := ⟨P + 1, by lia⟩) (by simp only; lia))
    exact he (by simp [Fin.lt_def])
  -- Two consecutive windows have different divisible points.
  obtain ⟨i, hi, hne⟩ : ∃ i < P - s + 1, w i ≠ w (i + 1) := by
    by_contra! hall
    have : ∀ i ≤ P - s + 1, w i = w 0 := by
      intro i
      induction i with
      | zero => exact fun _ ↦ rfl
      | succ i ih => exact fun hi ↦ (hall i (by lia)).symm.trans (ih (by lia))
    rw [this _ le_rfl] at hlt
    exact lt_irrefl _ hlt
  refine ⟨window e i (i + (P + s + 2)), fun v hv ↦ ?_, ?_, w i, w (i + 1), hne,
    isDivisiblePoint_mono (fun v hv ↦ ?_) (hw i hi.le),
    isDivisiblePoint_mono (fun v hv ↦ ?_) (hw (i + 1) hi)⟩
  · obtain ⟨j, -, rfl⟩ := mem_window.1 hv
    exact hX' (heX j)
  · rw [card_window e (by lia), hT]
    lia
  · obtain ⟨j, hj, rfl⟩ := mem_window.1 hv
    exact mem_window.2 ⟨j, by lia, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_window.1 hv
    exact mem_window.2 ⟨j, by lia, rfl⟩

/-- **Two divisible points** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Theorem 5): a set of at least `2 d (r - 1) + 2` points in a real vector space of dimension `d` has
two different `r`-divisible points. -/
theorem exists_ne_isDivisiblePoint [FiniteDimensional ℝ V] (hr : 1 ≤ r)
    (hX : 2 * finrank ℝ V * (r - 1) + 2 ≤ #X) :
    ∃ x y, x ≠ y ∧ IsDivisiblePoint r X x ∧ IsDivisiblePoint r X y := by
  obtain ⟨Y, hY, -, x, y, hxy, hx, hy⟩ := exists_subset_ne_isDivisiblePoint hr hX
  exact ⟨x, y, hxy, isDivisiblePoint_mono hY hx, isDivisiblePoint_mono hY hy⟩

/-- **A bound for `(r, 1)`-divisibility** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, Corollary 5.1): a set of at least `2 (d + 1)(r - 1) + 1` points in a real vector space of
dimension `d` is `(r, 1)`-divisible, for `r ≥ 2`. -/
theorem isDivisible_one_of_card [FiniteDimensional ℝ V] (hr : 2 ≤ r)
    (hX : 2 * (finrank ℝ V + 1) * (r - 1) + 1 ≤ #X) : IsDivisible r 1 X := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by lia⟩
  rw [Nat.add_sub_cancel] at *
  obtain ⟨X', hX', hcard⟩ := exists_subset_card_eq hX
  refine IsDivisible.mono_one (by lia) hX' ?_
  obtain ⟨φ, e, heX, he⟩ := exists_enumeration X' hcard
  set P := (finrank ℝ V + 1) * s with hP
  have hPs : s ≤ P := Nat.le_mul_of_pos_left s (by lia)
  have hN : 2 * (finrank ℝ V + 1) * s + 1 = 2 * P + 1 := by rw [hP]; ring
  -- Two sets of `P + 1` points with one common point.
  obtain ⟨x, hx⟩ := exists_isDivisiblePoint (r := s + 1) (X := window e 0 (P + 1)) (by lia)
    (by rw [card_window e (by lia), Nat.add_sub_cancel, mul_comm, ← hP]; lia)
  obtain ⟨y, hy⟩ := exists_isDivisiblePoint (r := s + 1) (X := window e P (2 * P + 1)) (by lia)
    (by rw [card_window e (by lia), Nat.add_sub_cancel, mul_comm, ← hP]; lia)
  have hxy : x ≠ y := by
    rintro rfl
    have h1 := apply_le_of_isDivisiblePoint_window (by lia) he hx (i := ⟨P - s, by lia⟩)
      (by simp only; lia)
    have h2 := le_apply_of_isDivisiblePoint_window (by lia) he hy (i := ⟨P + s, by lia⟩)
      (by simp only; lia)
    exact absurd (h2.trans h1) (not_le.2 (he (by simp only [Fin.lt_def]; lia)))
  obtain ⟨A, hA, hAd, hxA⟩ := hx
  obtain ⟨B, hB, hBd, hyB⟩ := hy
  set p := e ⟨P, by lia⟩ with hp
  have hAB : ∀ k l v, v ∈ A k → v ∈ B l → v = p := by
    intro k l v hvA hvB
    obtain ⟨i, hi, rfl⟩ := mem_window.1 (hA k hvA)
    obtain ⟨j, hj, hij⟩ := mem_window.1 (hB l hvB)
    obtain rfl := e.injective hij
    exact congrArg e (Fin.ext (by simp only; lia))
  -- Permute the second family such that the common point has the same index in both.
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (s + 1)), ∀ k l, p ∈ A k → p ∈ B (σ l) → k = l := by
    by_cases hpA : ∃ a, p ∈ A a
    · obtain ⟨a, ha⟩ := hpA
      by_cases hpB : ∃ b, p ∈ B b
      · obtain ⟨b, hb⟩ := hpB
        refine ⟨Equiv.swap a b, fun k l hk hl ↦ ?_⟩
        obtain rfl : k = a := by_contra fun h ↦ Finset.disjoint_left.1 (hAd k a h) hk ha
        have : Equiv.swap k b l = b :=
          by_contra fun h ↦ Finset.disjoint_left.1 (hBd _ b h) hl hb
        exact ((Equiv.swap k b).injective (this.trans (Equiv.swap_apply_left k b).symm)).symm
      · exact ⟨1, fun k l _ hl ↦ absurd ⟨_, hl⟩ hpB⟩
    · exact ⟨1, fun k l hk _ ↦ absurd ⟨_, hk⟩ hpA⟩
  refine isDivisible_one_of_ne (A := fun k ↦ A k ∪ B (σ k)) (by lia) (fun k v hv ↦ ?_)
    (fun k l hkl ↦ ?_) hxy (fun k ↦ convexHull_mono (by simp) (hxA k))
    fun k ↦ convexHull_mono (by simp) (hyB (σ k))
  · rcases mem_union.1 hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := mem_window.1 (hA k hv)
      exact heX i
    · obtain ⟨i, -, rfl⟩ := mem_window.1 (hB _ hv)
      exact heX i
  · refine Finset.disjoint_left.2 fun v hv hv' ↦ ?_
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hv' with hv' | hv'
    · exact Finset.disjoint_left.1 (hAd k l hkl) hv hv'
    · obtain rfl := hAB _ _ v hv hv'
      exact hkl (hσ k l hv hv')
    · obtain rfl := hAB _ _ v hv' hv
      exact hkl (hσ l k hv' hv).symm
    · exact Finset.disjoint_left.1 (hBd _ _ fun h ↦ hkl (σ.injective h)) hv hv'

/-! ### Convex sets of divisible points -/

/-- If infinitely many points are `r`-divisible, then two of them belong to the convex hulls of the
same `r` disjoint subsets, with at most `d + 1` points each. -/
theorem exists_common_of_infinite [FiniteDimensional ℝ V] {I : Set V} (hI : I.Infinite)
    (h : ∀ x ∈ I, IsDivisiblePoint r X x) :
    ∃ A : Fin r → Finset V, (∀ k, A k ⊆ X ∧ #(A k) ≤ finrank ℝ V + 1) ∧
      (∀ k l, k ≠ l → Disjoint (A k) (A l)) ∧
      ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧
        ∀ k, x ∈ convexHull ℝ (A k : Set V) ∧ y ∈ convexHull ℝ (A k : Set V) := by
  classical
  have key : ∀ x : V, ∃ A : Fin r → Finset V, x ∈ I →
      (∀ k, A k ⊆ X ∧ #(A k) ≤ finrank ℝ V + 1) ∧ (∀ k l, k ≠ l → Disjoint (A k) (A l)) ∧
      ∀ k, x ∈ convexHull ℝ (A k : Set V) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨A, hA, hdisj, hxA⟩ := h x hx
      have hex : ∀ k, ∃ T ⊆ A k, #T ≤ finrank ℝ V + 1 ∧ x ∈ convexHull ℝ (T : Set V) := by
        intro k
        have h1 := hxA k
        rw [convexHull_eq_union] at h1
        obtain ⟨T, hT, hind, hxT⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
        have h2 := hind.card_le_finrank_succ
        rw [Fintype.card_coe] at h2
        exact ⟨T, coe_subset.1 hT, h2.trans (Nat.succ_le_succ (Submodule.finrank_le _)), hxT⟩
      choose T hTA hTc hxT using hex
      exact ⟨T, fun _ ↦ ⟨fun k ↦ ⟨(hTA k).trans (hA k), hTc k⟩, fun k l hkl ↦
        (hdisj k l hkl).mono (hTA k) (hTA l), hxT⟩⟩
    · exact ⟨fun _ ↦ ∅, fun h ↦ absurd h hx⟩
  choose A hA using key
  have hfin : (Set.univ.pi fun _ : Fin r ↦ (X.powerset : Set (Finset V))).Finite :=
    Set.Finite.pi fun _ ↦ X.powerset.finite_toSet
  obtain ⟨x, hx, y, hy, hxy, hAxy⟩ := hI.exists_ne_map_eq_of_mapsTo (f := A)
    (t := Set.univ.pi fun _ : Fin r ↦ (X.powerset : Set (Finset V)))
    (fun x hx k _ ↦ mem_coe.2 (mem_powerset.2 ((hA x hx).1 k).1)) hfin
  exact ⟨A x, (hA x hx).1, (hA x hx).2.1, x, hx, y, hy, hxy, fun k ↦
    ⟨(hA x hx).2.2 k, hAxy ▸ (hA y hy).2.2 k⟩⟩

/-- **A small divisible subset** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Corollary 7.2): if the `r`-divisible points of a set of at least `2 d (r - 1) + 2` points form a
convex set, then a subset of at most `(d + 1) r` points is `(r, 1)`-divisible. -/
theorem exists_subset_isDivisible_one_of_convex [FiniteDimensional ℝ V] (hr : 1 ≤ r)
    (hX : 2 * finrank ℝ V * (r - 1) + 2 ≤ #X) (hconv : Convex ℝ {x | IsDivisiblePoint r X x}) :
    ∃ Y ⊆ X, #Y ≤ (finrank ℝ V + 1) * r ∧ IsDivisible r 1 Y := by
  classical
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_ne_isDivisiblePoint hr hX
  have hinf : (segment ℝ x y).Infinite := by
    rw [segment_eq_image_lineMap]
    exact (Set.Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hxy).injOn
  obtain ⟨A, hA, hdisj, a, -, b, -, hab, hmem⟩ :=
    exists_common_of_infinite hinf fun z hz ↦ hconv.segment_subset hx hy hz
  refine ⟨univ.biUnion A, biUnion_subset.2 fun k _ ↦ (hA k).1, ?_,
    isDivisible_one_of_ne hr (fun k ↦ subset_biUnion_of_mem A (mem_univ k)) hdisj hab
      (fun k ↦ (hmem k).1) fun k ↦ (hmem k).2⟩
  refine (card_biUnion_le_card_mul _ _ _ fun k _ ↦ (hA k).2).trans ?_
  rw [card_univ, Fintype.card_fin, mul_comm]

/-- **Sets with a convex set of divisible points** (J. R. Reay, *Several generalizations of
Tverberg's theorem*, Theorem 7): if the `r`-divisible points of a set of at least `2 d (r - 1) + 2`
points in a real vector space of dimension `d` form a convex set, then the set is
`(r, 1)`-divisible. -/
theorem isDivisible_one_of_convex [FiniteDimensional ℝ V] (hr : 1 ≤ r)
    (hX : 2 * finrank ℝ V * (r - 1) + 2 ≤ #X) (hconv : Convex ℝ {x | IsDivisiblePoint r X x}) :
    IsDivisible r 1 X := by
  obtain ⟨Y, hY, -, h⟩ := exists_subset_isDivisible_one_of_convex hr hX hconv
  exact h.mono_one hr hY

/-- In the plane, the `r`-divisible points of a set of at least `3 r` points form a convex set. -/
theorem convex_isDivisiblePoint (hV : finrank ℝ V = 2) (hX : 3 * r ≤ #X) :
    Convex ℝ {x | IsDivisiblePoint r X x} := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [Set.mem_ofPred_eq, isDivisiblePoint_iff_forall_le_card hV hX] at *
  intro φ b hb
  by_cases h : b ≤ φ x
  · exact hx φ b h
  by_cases h' : b ≤ φ y
  · exact hy φ b h'
  · push Not at h h'
    have := (convex_halfSpace_lt φ.isLinear b).segment_subset h h' hz
    exact absurd hb (not_le.2 this)

/-- **Divisible sets in the plane** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Corollary 7.1): a set of at least `4 (r - 1) + 2` points in the plane is `(r, 1)`-divisible. -/
theorem isDivisible_one_of_finrank_eq_two (hV : finrank ℝ V = 2) (hr : 1 ≤ r)
    (hX : 4 * (r - 1) + 2 ≤ #X) : IsDivisible r 1 X := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by lia)
  obtain rfl | hr2 := hr.eq_or_lt
  · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #X by lia)
    exact isDivisible_one_of_ne (A := fun _ ↦ X) le_rfl (fun _ ↦ Subset.rfl)
      (fun k l hkl ↦ absurd (Subsingleton.elim k l) hkl) hxy
      (fun _ ↦ subset_convexHull ℝ _ hx) fun _ ↦ subset_convexHull ℝ _ hy
  · exact isDivisible_one_of_convex hr (by rw [hV]; lia) (convex_isDivisiblePoint hV (by lia))

/-! ### Cross bases -/

section CrossBasis

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The multiples `a b_i` of the vectors of a basis with integers `|a| ≤ m`: the origin and `2 m`
points on each coordinate axis. -/
noncomputable def crossBasis (b : Basis ι ℝ V) (m : ℕ) : Finset V :=
  insert 0 ((univ ×ˢ (Icc (-(m : ℤ)) m).erase 0).image fun p : ι × ℤ ↦ (p.2 : ℝ) • b p.1)

theorem mem_crossBasis {b : Basis ι ℝ V} {m : ℕ} {v : V} :
    v ∈ crossBasis b m ↔
      v = 0 ∨ ∃ (i : ι) (a : ℤ), a ≠ 0 ∧ -(m : ℤ) ≤ a ∧ a ≤ m ∧ v = (a : ℝ) • b i := by
  simp [crossBasis, and_assoc, eq_comm]

/-- The cross basis has `2 d m + 1` points. -/
theorem card_crossBasis (b : Basis ι ℝ V) (m : ℕ) :
    #(crossBasis b m) = 2 * finrank ℝ V * m + 1 := by
  classical
  rw [crossBasis, card_insert_of_notMem, card_image_of_injOn, card_product, card_univ,
    ← finrank_eq_card_basis b, card_erase_of_mem (by simp), Int.card_Icc]
  · have : ((m : ℤ) + 1 - -(m : ℤ)).toNat - 1 = 2 * m := by lia
    rw [this]
    ring
  · rintro ⟨i, a⟩ hp ⟨j, a'⟩ - h
    have ha : (a : ℝ) ≠ 0 := by simpa using (mem_erase.1 (mem_product.1 hp).2).1
    have h1 := congrArg (fun v ↦ b.repr v i) h
    simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h1
    by_cases hij : j = i
    · subst hij
      simp only [Finsupp.single_eq_same, Int.cast_inj] at h1
      rw [h1]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij)] at h1
      exact absurd h1 ha
  · simp only [mem_image, mem_product, mem_univ, mem_erase, true_and, Prod.exists, not_exists,
      not_and]
    intro i a ha h
    exact (smul_ne_zero (by simpa using ha.1) (b.ne_zero i)) h

/-- **The only divisible point of a cross basis** (J. R. Reay, *Several generalizations of
Tverberg's theorem*, example before Conjecture 2): the origin is the only `r`-divisible point of the
`2 d (r - 1) + 1` points `a b_i`, `|a| ≤ r - 1`. -/
theorem isDivisiblePoint_crossBasis_iff [Nonempty ι] (b : Basis ι ℝ V) (hr : 1 ≤ r) {x : V} :
    IsDivisiblePoint r (crossBasis b (r - 1)) x ↔ x = 0 := by
  classical
  constructor
  · intro h
    by_contra hx
    obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
      by_contra! h0
      exact hx (b.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
    -- One of the two halfspaces has at most `r - 1` points, on one half of a coordinate axis.
    obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 < (ε : ℝ) * b.repr x i := by
      rcases hi.lt_or_gt with h0 | h0
      · exact ⟨-1, .inr rfl, by simpa using h0⟩
      · exact ⟨1, .inl rfl, by simpa using h0⟩
    have h1 := h.le_card_halfspace ((ε : ℝ) • b.coord i) le_rfl
    have h2 : #{y ∈ crossBasis b (r - 1) | ((ε : ℝ) • b.coord i) x ≤ ((ε : ℝ) • b.coord i) y} ≤
        #((Icc 1 (r - 1)).image fun a : ℕ ↦ (((ε * a : ℤ) : ℝ)) • b i) := by
      refine card_le_card fun y hy ↦ ?_
      obtain ⟨hy, hxy⟩ := mem_filter.1 hy
      simp only [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul] at hxy
      replace hxy := hpos.trans_le hxy
      rcases mem_crossBasis.1 hy with rfl | ⟨j, a, ha0, ha1, ha2, rfl⟩
      · simp at hxy
      obtain rfl : j = i := by
        by_contra hij
        simp [Finsupp.single_eq_of_ne (Ne.symm hij)] at hxy
      simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at hxy
      have hεa : 0 < ε * a := by exact_mod_cast hxy
      refine mem_image.2 ⟨(ε * a).toNat, mem_Icc.2 ?_, ?_⟩
      · rcases hε with rfl | rfl <;> lia
      · congr 2
        rw [Int.toNat_of_nonneg hεa.le]
        rcases hε with rfl | rfl <;> ring
    have h3 := h1.trans (h2.trans card_image_le)
    rw [Nat.card_Icc] at h3
    lia
  · rintro rfl
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨fun k ↦ {((k : ℕ) : ℝ) • b i, -((k : ℕ) : ℝ) • b i}, fun k ↦ ?_, fun k l hkl ↦ ?_,
      fun k ↦ ?_⟩
    · have hk := k.2
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0, mem_crossBasis]
      · refine insert_subset (mem_crossBasis.2 (.inr ⟨i, k, by lia, by lia, by lia, by simp⟩))
          (singleton_subset_iff.2 (mem_crossBasis.2
            (.inr ⟨i, -k, by lia, by lia, by lia, by simp⟩)))
    · have hinj : Function.Injective fun c : ℝ ↦ c • b i := smul_left_injective ℝ (b.ne_zero i)
      have hkl' : ((k : ℕ) : ℝ) ≠ (l : ℕ) := by
        exact_mod_cast fun h ↦ hkl (Fin.ext h)
      have h0 : ((k : ℕ) : ℝ) ≠ -((l : ℕ) : ℝ) := by
        intro h
        have h1 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
        exact hkl' (by linarith)
      have h0' : -((k : ℕ) : ℝ) ≠ ((l : ℕ) : ℝ) := fun h ↦ h0 (by linarith)
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨⟨hinj.ne hkl', hinj.ne h0⟩, hinj.ne h0', hinj.ne (neg_injective.ne hkl')⟩
    · rw [coe_insert, coe_singleton, convexHull_pair]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module

/-- **Sets that are not `(r, 1)`-divisible** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, example before Conjecture 2): in every dimension `d ≥ 1`, the cross basis is a set of
`2 d (r - 1) + 1` points that is not `(r, 1)`-divisible. -/
theorem not_isDivisible_one_crossBasis [Nonempty ι] (b : Basis ι ℝ V) (hr : 1 ≤ r) :
    ¬ IsDivisible r 1 (crossBasis b (r - 1)) := by
  intro h
  obtain ⟨A, hA, hdisj, x, y, hxy, hmem⟩ := h.exists_ne
  have hx := (isDivisiblePoint_crossBasis_iff b hr).1 ⟨A, hA, hdisj, fun k ↦ (hmem k).1⟩
  have hy := (isDivisiblePoint_crossBasis_iff b hr).1 ⟨A, hA, hdisj, fun k ↦ (hmem k).2⟩
  exact hxy (hx.trans hy.symm)

end CrossBasis

end TopComb.DivisibleSets
