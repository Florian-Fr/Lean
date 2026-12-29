module

public import NormedGH.JungValues
public import TopComb.Convex.EnclosingBallSupExtremal

/-!
# Relative Chebyshev radii in `ℓ_∞ⁿ`

S. V. Berdyshev, *The relative Jung constant in the space `ℓ_∞ⁿ`*, Tr. Inst. Mat. Mekh.
(Ekaterinburg) 5 (1998), 97–103, quoted in Section 2 of arXiv:2607.18447.

For a closed bounded convex set `M` with more than one point let `r_s(M)` be the least radius of a
ball with center in `M` that contains `M` (`NormedGH.relChebyshevRadius M M`), let `r(M)` be its
Chebyshev radius (`NormedGH.chebyshevRadius M`), and let `d(M)` be its diameter. In `ℓ_∞ⁿ`:

* `NormedGH.toReal_chebyshevRadius_pi` (Lemma 1): `r(M) = d(M)/2` for every bounded set `M`.
* `NormedGH.isGreatest_relChebyshevRadius_div_diam` (Theorem, first part): for `n ≥ 2` the largest
  value of `r_s(M)/d(M)` is `(n-1)/n`.
* `NormedGH.relChebyshevRadius_div_diam_eq_iff` (Theorem, second part): for `n ≥ 3` the sets with
  this value, `r_s(M) = 1` and the center `0` are those between two simplices.
* `NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius` (Corollary): for `n ≥ 2` the largest
  value of `r_s(M)/r(M)` is `2(n-1)/n`.
-/

@[expose] public section

open Metric Set Bornology TopComb TopComb.JungExtremal
open scoped ENNReal

namespace NormedGH

/-- The closed bounded convex sets with more than one point of a normed space. -/
def closedBoundedConvexSets (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Set (Set V) :=
  {M | IsClosed M ∧ IsBounded M ∧ Convex ℝ M ∧ M.Nontrivial}

/-- **Lemma 1 of S. V. Berdyshev** (1998): the Chebyshev radius of a bounded set in `ℓ_∞ⁿ` is half
its diameter. -/
theorem toReal_chebyshevRadius_pi {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsBounded X) :
    (chebyshevRadius X).toReal = diam X / 2 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp [chebyshevRadius, relChebyshevRadius]
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal (by positivity) (chebyshevRadius_pi_le hX hne))
    (le_toReal_relChebyshevRadius hX univ_nonempty fun c _ r hr ↦ ?_)
  obtain ⟨a, ha⟩ := hne
  have hr0 : 0 ≤ r := dist_nonneg.trans (hr a ha)
  have : diam X ≤ 2 * r := diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
    linarith [dist_triangle_right x y c, hr x hx, hr y hy]
  linarith

/-- The relative Chebyshev radius of a closed bounded convex set in `ℓ_∞ⁿ`, `n ≥ 2`, is at most
`(n-1)/n` times its diameter (S. V. Berdyshev, 1998). -/
theorem toReal_relChebyshevRadius_pi_le {n : ℕ} (hn : 2 ≤ n) {M : Set (Fin n → ℝ)}
    (hM : M ∈ closedBoundedConvexSets (Fin n → ℝ)) :
    (relChebyshevRadius M M).toReal ≤ (n - 1) / n * diam M := by
  obtain ⟨hc, hb, hconv, hnt⟩ := hM
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c, hcM, h⟩ := exists_mem_closure_convexHull_forall_dist_le (ι := Fin n)
    (by simpa using hn) hnt.nonempty fun x hx y hy ↦ dist_le_diam_of_mem hb hx hy
  rw [hconv.convexHull_eq, hc.closure_eq] at hcM
  rw [Fintype.card_fin] at h
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) diam_nonneg)
    (relChebyshevRadius_le hcM fun x hx ↦ ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h x hx)

/-- A closed convex set between the two simplices of
`TopComb.diam_eq_iff_exists_simplices` belongs to the class of sets considered, and its relative
Chebyshev radius is one. -/
theorem toReal_relChebyshevRadius_eq_one {n : ℕ} (hn : 2 ≤ n) {M : Set (Fin n → ℝ)}
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h1 : convexHull ℝ (range (vertex ε)) ⊆ M)
    (h2 : M ⊆ convexHull ℝ (insert (apex ε) (range (vertex ε)))) :
    (relChebyshevRadius M M).toReal = 1 := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have h0 := zero_mem hn' hε h1
  have hle : ∀ x ∈ M, ‖x‖ ≤ 1 := fun x hx ↦ JungExtremal.norm_le_one hn' hε h2 hx
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (relChebyshevRadius_le h0 fun x hx ↦ ?_)) (le_toReal_relChebyshevRadius
      (isBounded_iff_forall_norm_le.2 ⟨1, hle⟩) ⟨0, h0⟩ fun q hq r hr ↦ ?_)
  · rw [edist_dist, dist_zero_right]
    exact ENNReal.ofReal_le_ofReal (hle x hx)
  · obtain ⟨x, hx, h⟩ := exists_one_le_dist hn' hε h1 h2 hq
    exact h.trans (hr x hx)

/-- For `n ≥ 2` there is a closed bounded convex set in `ℓ_∞ⁿ`, a simplex with `n` vertices, with
relative Chebyshev radius one and diameter `n/(n-1)` (S. V. Berdyshev, 1998). -/
theorem exists_relChebyshevRadius_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ M ∈ closedBoundedConvexSets (Fin n → ℝ),
      (relChebyshevRadius M M).toReal = 1 ∧ diam M = n / (n - 1) := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : ∀ i : Fin n, (fun _ ↦ 1 : Fin n → ℝ) i = 1 ∨ (fun _ ↦ 1 : Fin n → ℝ) i = -1 :=
    fun _ ↦ Or.inl rfl
  have h2 := convexHull_mono (𝕜 := ℝ) (subset_insert (apex fun _ : Fin n ↦ (1 : ℝ))
    (range (vertex fun _ : Fin n ↦ (1 : ℝ))))
  have hd := diam_eq hn' hε subset_rfl h2
  rw [Fintype.card_fin] at hd
  have hcomp := (finite_range (vertex fun _ : Fin n ↦ (1 : ℝ))).isCompact_convexHull ℝ
  refine ⟨_, ⟨hcomp.isClosed, hcomp.isBounded, convex_convexHull ℝ _, ?_⟩,
    toReal_relChebyshevRadius_eq_one hn hε subset_rfl h2, hd⟩
  by_contra h
  rw [not_nontrivial_iff] at h
  rw [diam_subsingleton h] at hd
  exact (div_pos (by linarith) (by linarith : (0 : ℝ) < n - 1)).ne hd

/-- **The relative Jung constant of `ℓ_∞ⁿ` is attained** (S. V. Berdyshev, *The relative Jung
constant in the space `ℓ_∞ⁿ`*, 1998, first part of the Theorem): for `n ≥ 2` the largest ratio of
the relative Chebyshev radius to the diameter of a closed bounded convex set with more than one
point is `(n-1)/n`. -/
theorem isGreatest_relChebyshevRadius_div_diam {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest ((fun M : Set (Fin n → ℝ) ↦ (relChebyshevRadius M M).toReal / diam M) ''
      closedBoundedConvexSets (Fin n → ℝ)) ((n - 1) / n) := by
  constructor
  · obtain ⟨M, hM, h1, h2⟩ := exists_relChebyshevRadius_eq_one hn
    exact ⟨M, hM, by simp only [h1, h2, one_div_div]⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact (div_le_iff₀ (diam_pos hM.2.2.2 hM.2.1)).2 (toReal_relChebyshevRadius_pi_le hn hM)

/-- **Corollary of S. V. Berdyshev**, *The relative Jung constant in the space `ℓ_∞ⁿ`* (1998): for
`n ≥ 2` the largest ratio of the relative Chebyshev radius to the Chebyshev radius of a closed
bounded convex set with more than one point in `ℓ_∞ⁿ` is `2(n-1)/n`. -/
theorem isGreatest_relChebyshevRadius_div_chebyshevRadius {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest ((fun M : Set (Fin n → ℝ) ↦
      (relChebyshevRadius M M).toReal / (chebyshevRadius M).toReal) ''
        closedBoundedConvexSets (Fin n → ℝ)) (2 * (n - 1) / n) := by
  have hratio (M) (hM : M ∈ closedBoundedConvexSets (Fin n → ℝ)) :
      (relChebyshevRadius M M).toReal / (chebyshevRadius M).toReal =
        2 * ((relChebyshevRadius M M).toReal / diam M) := by
    rw [toReal_chebyshevRadius_pi hM.2.1]
    ring
  obtain ⟨⟨M, hM, h1⟩, h2⟩ := isGreatest_relChebyshevRadius_div_diam hn
  rw [mul_div_assoc]
  refine ⟨⟨M, hM, (hratio M hM).trans (congrArg (2 * ·) h1)⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact (hratio M hM).trans_le (mul_le_mul_of_nonneg_left (h2 ⟨M, hM, rfl⟩) zero_le_two)

/-- **The extremal sets of `ℓ_∞ⁿ`** (S. V. Berdyshev, *The relative Jung constant in the space
`ℓ_∞ⁿ`*, 1998, second part of the Theorem). Let `n ≥ 3`, and let `M` be a closed bounded convex set
with relative Chebyshev radius one and with a relative Chebyshev center at `0`: `0 ∈ M`, and `M`
lies in the unit ball. The ratio of its relative Chebyshev radius to its diameter is `(n-1)/n` if
and only if, for some signs `ε`, the set `M` contains the simplex with the vertices `y_k` and is
contained in the simplex with the vertices `y` and `y_k`. Here `y` has the coordinates
`-ε_j/(n-1)`, and `y_k` arises from `y` by changing the coordinate number `k` to `ε_k`. -/
theorem relChebyshevRadius_div_diam_eq_iff {n : ℕ} (hn : 3 ≤ n) {M : Set (Fin n → ℝ)}
    (hM : M ∈ closedBoundedConvexSets (Fin n → ℝ)) (hr : (relChebyshevRadius M M).toReal = 1)
    (h0 : 0 ∈ M) (h1 : ∀ x ∈ M, ‖x‖ ≤ 1) :
    (relChebyshevRadius M M).toReal / diam M = (n - 1) / n ↔
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ convexHull ℝ (range (vertex ε)) ⊆ M ∧
        M ⊆ convexHull ℝ (insert (apex ε) (range (vertex ε))) := by
  obtain ⟨hc, hb, hconv, -⟩ := hM
  have h : ∀ q ∈ M, ∃ x ∈ M, 1 ≤ dist x q := by
    intro q hq
    obtain ⟨x, hx, hmax⟩ := (isCompact_of_isClosed_isBounded hc hb).exists_isMaxOn ⟨0, h0⟩
      (f := fun x ↦ dist x q) (by fun_prop)
    refine ⟨x, hx, hr ▸ ENNReal.toReal_le_of_le_ofReal dist_nonneg
      (relChebyshevRadius_le hq fun y hy ↦ ?_)⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hmax hy)
  have hiff := diam_eq_iff_exists_simplices (ι := Fin n) (by simpa using hn) hconv hc h0 h1 h
  rw [← hiff, hr, Fintype.card_fin, ← inv_inj, one_div, inv_inv, inv_div]

end NormedGH
