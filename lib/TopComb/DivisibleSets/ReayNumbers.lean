module

public import TopComb.DivisibleSets.Basic
import TopComb.Convex.TverbergCenterSharp
import Mathlib.Analysis.Convex.Radon

/-!
# Partitions in which every `n` parts have intersecting convex hulls

For `r ≥ n ≥ 1` let `T(d, r, n)` be the least number `m` such that every set of at least `m` points
in `ℝ^d` has a partition into `r` parts such that the convex hulls of any `n` of the parts have a
common point. Tverberg's theorem is `T(d, r, r) = (d + 1)(r - 1) + 1`, and these numbers are at most
Tverberg's number.

* `reayNumber_le_iff`: the defining property.
* `reayNumber_le`, `reayNumber_self`, `reayNumber_eq_of_lt`: the upper bound `(d + 1)(r - 1) + 1`
  and its equality for `n = r` and for `n ≥ d + 1`.
* `reayNumber_one`, `reayNumber_dim_one`, `reayNumber_dim_mono`, `reayNumber_parts_mono`,
  `reayNumber_mono`, `le_reayNumber`: further simple values and bounds.
* `reayNumber_of_parts_eq_dim_add_one`: the numbers `T(d, d + 1, d)` are Tverberg's number or
  smaller by one.

The lower bounds come from points in strong general position.

## References

* J. R. Reay, *Several generalizations of Tverberg's theorem*, Israel J. Math. 34 (1979), 238–244.
* M. A. Perles, M. Sigron, *Strong general position*, arXiv:1409.2899.
-/

@[expose] public section

open Finset Module

namespace TopComb.DivisibleSets

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r r' n n' : ℕ} {X Y : Finset V}

/-- There is a partition of `X` into `r` parts, the classes of a colouring `c`, such that the convex
hulls of any `n` parts have a common point. -/
def IsPartlyDivisible (r n : ℕ) (X : Finset V) : Prop :=
  ∃ c : V → Fin r, ∀ J : Finset (Fin r), #J = n →
    (⋂ j ∈ J, convexHull ℝ {v | v ∈ X ∧ c v = j}).Nonempty

/-- It suffices to find `r` disjoint subsets such that the convex hulls of any `n` of them have a
common point. -/
theorem isPartlyDivisible_of_disjoint (hr : 1 ≤ r) {A : Fin r → Finset V} (hA : ∀ k, A k ⊆ X)
    (hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l))
    (h : ∀ J : Finset (Fin r), #J = n → (⋂ j ∈ J, convexHull ℝ (A j : Set V)).Nonempty) :
    IsPartlyDivisible r n X := by
  obtain ⟨c, hc⟩ := exists_coloring hr A hdisj
  refine ⟨c, fun J hJ ↦ (h J hJ).mono ?_⟩
  exact Set.iInter₂_mono fun k _ ↦ convexHull_mono fun v hv ↦ ⟨hA k hv, hc k v hv⟩

/-- A set with an `r`-divisible point has a partition into `r` parts whose convex hulls have a
common point. -/
theorem IsDivisiblePoint.isPartlyDivisible (hr : 1 ≤ r) {x : V} (h : IsDivisiblePoint r X x)
    (n : ℕ) : IsPartlyDivisible r n X := by
  obtain ⟨A, hA, hdisj, hx⟩ := h
  exact isPartlyDivisible_of_disjoint hr hA hdisj fun J _ ↦ ⟨x, Set.mem_iInter₂.2 fun k _ ↦ hx k⟩

/-- The condition is stronger for larger `n`. -/
theorem IsPartlyDivisible.mono (h : IsPartlyDivisible r n' X) (hn : n ≤ n') (hn' : n' ≤ r) :
    IsPartlyDivisible r n X := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun J hJ ↦ ?_⟩
  obtain ⟨J', hJJ', -, hJ'⟩ := exists_subsuperset_card_eq (subset_univ J) (hJ ▸ hn)
    (by rwa [card_univ, Fintype.card_fin])
  exact (hc J' hJ').mono (Set.biInter_subset_biInter_left hJJ')

/-- The number of parts can be decreased. -/
theorem IsPartlyDivisible.parts_mono (h : IsPartlyDivisible r' n X) (hr : 1 ≤ r) (hr' : r ≤ r') :
    IsPartlyDivisible r n X := by
  obtain ⟨c, hc⟩ := h
  have hr0 : 0 < r := hr
  refine ⟨fun v ↦ if h : (c v : ℕ) < r then ⟨c v, h⟩ else ⟨0, hr0⟩, fun J hJ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hc (J.map (Fin.castLEEmb hr')) (by rwa [card_map])
  refine ⟨x, Set.mem_iInter₂.2 fun j hj ↦ ?_⟩
  refine convexHull_mono ?_ (Set.mem_iInter₂.1 hx _ (mem_map_of_mem _ hj))
  rintro v ⟨hv, hcv⟩
  refine ⟨hv, ?_⟩
  simp [hcv]

end General

variable {d d' r r' n n' m : ℕ}

/-- The least number `m` such that every set of at least `m` points in `ℝ^d` has a partition into
`r` parts for which the convex hulls of any `n` parts have a common point (J. R. Reay, *Several
generalizations of Tverberg's theorem*, Section 1). -/
noncomputable def reayNumber (d r n : ℕ) : ℕ :=
  sInf {m | ∀ X : Finset (Fin d → ℝ), m ≤ #X → IsPartlyDivisible r n X}

/-- Sets of `(d + 1)(r - 1) + 1` points have the partition property, by Tverberg's theorem. -/
theorem isPartlyDivisible_of_card (hr : 1 ≤ r) {X : Finset (Fin d → ℝ)}
    (hX : (d + 1) * (r - 1) + 1 ≤ #X) : IsPartlyDivisible r n X := by
  obtain ⟨x, hx⟩ := exists_isDivisiblePoint (X := X) hr
    (by rwa [finrank_fin_fun, mul_comm])
  exact IsDivisiblePoint.isPartlyDivisible hr hx n

/-- The defining property of the numbers. -/
theorem reayNumber_le_iff (hr : 1 ≤ r) :
    reayNumber d r n ≤ m ↔ ∀ X : Finset (Fin d → ℝ), m ≤ #X → IsPartlyDivisible r n X := by
  refine ⟨fun h X hX ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact Nat.sInf_mem (s := {m | ∀ X : Finset (Fin d → ℝ), m ≤ #X → IsPartlyDivisible r n X})
    ⟨_, fun X hX ↦ isPartlyDivisible_of_card hr hX⟩ X (h.trans hX)

/-- A set without the partition property is smaller than the number. -/
theorem card_lt_reayNumber (hr : 1 ≤ r) {X : Finset (Fin d → ℝ)}
    (hX : ¬ IsPartlyDivisible r n X) : #X < reayNumber d r n := by
  by_contra! h
  exact hX ((reayNumber_le_iff hr).1 h X le_rfl)

/-- **The upper bound** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Lemma 1 (a)):
`T(d, r, n) ≤ (d + 1)(r - 1) + 1`. -/
theorem reayNumber_le (hr : 1 ≤ r) : reayNumber d r n ≤ (d + 1) * (r - 1) + 1 :=
  (reayNumber_le_iff hr).2 fun _ hX ↦ isPartlyDivisible_of_card hr hX

/-- A lower bound from points in strong general position: `r ((n - 1) d + n) ≤ n T(d, r, n)`. -/
theorem mul_le_mul_reayNumber (hd : 1 ≤ d) (hn : 1 ≤ n) (hnr : n ≤ r) :
    r * ((n - 1) * d + n) ≤ n * reayNumber d r n := by
  classical
  obtain ⟨p, hp⟩ := exists_strongGenPos d (reayNumber d r n)
  have hinj := hp.injective hd
  obtain ⟨c, hc⟩ := (reayNumber_le_iff (d := d) (n := n) (hn.trans hnr)).1 le_rfl
    (univ.map ⟨p, hinj⟩) (by simp)
  let S (j : Fin r) := univ.filter fun i ↦ c (p i) = j
  have hS : ∀ j, {v | v ∈ univ.map ⟨p, hinj⟩ ∧ c v = j} = p '' (S j : Set (Fin _)) := by
    intro j
    ext v
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, Set.mem_ofPred_eq,
      Set.mem_image, S, coe_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    Finset.disjoint_left.2 fun v hv hv' ↦ hij ((mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2)
  have hsub : ∀ K ⊆ (univ : Finset (Fin r)), #K = n → (n - 1) * d + n ≤ ∑ i ∈ K, #(S i) := by
    intro K _ hK
    obtain ⟨x, hx⟩ := hc K hK
    have hcod := hp.sum_acodim_le_of_mem (fun i : K ↦ S i)
      (fun i j hij ↦ hdisj fun h ↦ hij (Subtype.ext h)) x fun i ↦
        convexHull_subset_affineSpan _ (hS i ▸ Set.mem_iInter₂.1 hx i i.2)
    have hdim := sum_le_sum (s := K) fun i _ ↦ dim_add_one_le_card_add_acodim p (S i)
    simp only [sum_const, smul_eq_mul, sum_add_distrib, hK] at hdim
    rw [sum_coe_sort K fun j ↦ acodim d (affineSpan ℝ (p '' (S j : Set (Fin _))))] at hcod
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  have htotal : ∑ j, #(S j) = reayNumber d r n := by
    simpa [S] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (reayNumber d r n)))
      (univ : Finset (Fin r)) fun i ↦ c (p i)
  have hbound := card_mul_le_mul_sum_of_subsets (univ : Finset (Fin r))
    (fun j ↦ #(S j)) (by simpa using hnr) hsub
  simpa [htotal] using hbound

/-- **Tverberg's theorem is sharp** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Lemma 1 (a)): `T(d, r, r) = (d + 1)(r - 1) + 1`. -/
theorem reayNumber_self (hd : 1 ≤ d) (hr : 1 ≤ r) :
    reayNumber d r r = (d + 1) * (r - 1) + 1 := by
  refine le_antisymm (reayNumber_le hr) ?_
  have h := Nat.le_of_mul_le_mul_left (mul_le_mul_reayNumber hd hr le_rfl) hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by lia⟩
  rw [Nat.add_sub_cancel] at *
  nlinarith

/-- **Many intersecting hulls** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Lemma 1 (b)): `T(d, r, n) = (d + 1)(r - 1) + 1` for `d + 1 ≤ n ≤ r`, by Helly's theorem. -/
theorem reayNumber_eq_of_lt (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hnr : n ≤ r) :
    reayNumber d r n = (d + 1) * (r - 1) + 1 := by
  have hr : 1 ≤ r := by lia
  refine le_antisymm (reayNumber_le hr) ?_
  rw [← reayNumber_self hd hr, reayNumber_le_iff hr]
  intro X hX
  obtain ⟨c, hc⟩ := (reayNumber_le_iff hr).1 le_rfl X hX
  refine ⟨c, fun J _ ↦ ?_⟩
  refine Convex.helly_theorem' (𝕜 := ℝ) (fun _ _ ↦ convex_convexHull ℝ _) fun I _ hI ↦ ?_
  rw [finrank_fin_fun] at hI
  obtain ⟨I', hII', -, hI'⟩ := exists_subsuperset_card_eq (subset_univ I) (hI.trans hdn)
    (by rwa [card_univ, Fintype.card_fin])
  exact (hc I' hI').mono (Set.biInter_subset_biInter_left hII')

/-- **One hull** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Lemma 1 (c)):
`T(d, r, 1) = r`. -/
theorem reayNumber_one (hd : 1 ≤ d) (hr : 1 ≤ r) : reayNumber d r 1 = r := by
  classical
  refine le_antisymm ((reayNumber_le_iff hr).2 fun X hX ↦ ?_) ?_
  · obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hX
    let e := (Y.equivFinOfCardEq hYc).symm
    refine isPartlyDivisible_of_disjoint hr (A := fun k ↦ {(e k : Fin d → ℝ)})
      (fun k ↦ singleton_subset_iff.2 (hY (e k).2))
      (fun k l hkl ↦ disjoint_singleton.2 fun h ↦ hkl (e.injective (Subtype.ext h))) fun J hJ ↦ ?_
    obtain ⟨j, rfl⟩ := card_eq_one.1 hJ
    simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq (Fin d → ℝ) (r - 1)
    suffices h : ¬ IsPartlyDivisible r 1 X by
      have := card_lt_reayNumber hr h
      lia
    rintro ⟨c, hc⟩
    have h1 : ∀ k, ∃ v ∈ X, c v = k := fun k ↦ by
      have h0 := hc {k} (card_singleton k)
      simp only [mem_singleton, Set.iInter_iInter_eq_left] at h0
      obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 h0
      exact ⟨v, hv⟩
    have h2 : (univ : Finset (Fin r)) ⊆ X.image c := fun k _ ↦ by
      obtain ⟨v, hv, h⟩ := h1 k
      exact mem_image.2 ⟨v, hv, h⟩
    have := (card_le_card h2).trans card_image_le
    rw [card_univ, Fintype.card_fin] at this
    lia

/-- **Monotonicity in the number of intersecting hulls** (J. R. Reay, *Several generalizations of
Tverberg's theorem*, Lemma 1 (d)). -/
theorem reayNumber_mono (hr : 1 ≤ r) (hn : n ≤ n') (hn' : n' ≤ r) :
    reayNumber d r n ≤ reayNumber d r n' :=
  (reayNumber_le_iff hr).2 fun X hX ↦ ((reayNumber_le_iff hr).1 le_rfl X hX).mono hn hn'

/-- **Monotonicity in the number of parts** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, Lemma 1 (d)). -/
theorem reayNumber_parts_mono (hr : 1 ≤ r) (hr' : r ≤ r') :
    reayNumber d r n ≤ reayNumber d r' n :=
  (reayNumber_le_iff hr).2 fun X hX ↦
    ((reayNumber_le_iff (hr.trans hr')).1 le_rfl X hX).parts_mono hr hr'

/-- **Monotonicity in the dimension** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Lemma 1 (d)). -/
theorem reayNumber_dim_mono (hr : 1 ≤ r) (hd : d ≤ d') :
    reayNumber d r n ≤ reayNumber d' r n := by
  classical
  refine monotone_nat_of_le_succ (f := fun d ↦ reayNumber d r n) (fun d ↦ ?_) hd
  refine (reayNumber_le_iff hr).2 fun X hX ↦ ?_
  -- Append a coordinate zero, and project back.
  let f : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun v ↦ Fin.snoc v 0
  let g : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin d → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  have hgf : ∀ v, g (f v) = v := fun v ↦ by
    ext i
    simp [f, g, LinearMap.funLeft_apply]
  have hinj : Function.Injective f := Function.LeftInverse.injective hgf
  obtain ⟨c, hc⟩ := (reayNumber_le_iff hr).1 le_rfl (X.map ⟨f, hinj⟩) (by rwa [card_map])
  refine ⟨fun v ↦ c (f v), fun J hJ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hc J hJ
  refine ⟨g x, Set.mem_iInter₂.2 fun j hj ↦ ?_⟩
  have h1 := Set.mem_image_of_mem g (Set.mem_iInter₂.1 hx j hj)
  rw [g.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨_, ⟨hv, hcv⟩, rfl⟩
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
  simp only [Function.Embedding.coeFn_mk] at hcv ⊢
  rw [hgf]
  exact ⟨hw, hcv⟩

/-- **The line** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Lemma 1 (e)):
`T(1, r, n) = 2 r - 1` for `n > 1`. The value for `n = 1` is `r`, see `reayNumber_one`. -/
theorem reayNumber_dim_one (hn : 2 ≤ n) (hnr : n ≤ r) : reayNumber 1 r n = 2 * r - 1 := by
  rw [reayNumber_eq_of_lt le_rfl hn hnr]
  lia

/-- **A lower bound** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Lemma 1 (f)):
`T(d, r, n) ≥ n (r - 1) + 1`, Tverberg's number in dimension `n - 1`, for `2 ≤ n ≤ d`. -/
theorem le_reayNumber (hn : 2 ≤ n) (hnd : n ≤ d) (hnr : n ≤ r) :
    n * (r - 1) + 1 ≤ reayNumber d r n := by
  have h := reayNumber_eq_of_lt (d := n - 1) (n := n) (r := r) (by lia) (by lia) hnr
  rw [show n - 1 + 1 = n by lia] at h
  exact h ▸ reayNumber_dim_mono (by lia) (by lia)

/-- **As many hulls as dimensions** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Theorem 3): for `d = n = r - 1` the number `T(d, r, n)` is at most Tverberg's number
`(d + 1)(r - 1) + 1`, and at least this number minus one. -/
theorem reayNumber_of_parts_eq_dim_add_one (hd : 1 ≤ d) :
    (d + 1) * d ≤ reayNumber d (d + 1) d ∧ reayNumber d (d + 1) d ≤ (d + 1) * d + 1 := by
  refine ⟨?_, by simpa using reayNumber_le (d := d) (r := d + 1) (n := d) (by lia)⟩
  have h := mul_le_mul_reayNumber (d := d) (n := d) (r := d + 1) hd hd (by lia)
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 := ⟨d - 1, by lia⟩
  rw [Nat.add_sub_cancel] at h
  refine Nat.le_of_mul_le_mul_left (h.trans' (le_of_eq ?_)) (Nat.succ_pos s)
  ring

end TopComb.DivisibleSets
