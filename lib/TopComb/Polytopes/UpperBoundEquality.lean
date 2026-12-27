module

public import TopComb.FaceNumbers.CyclicFaceNumbers
public import TopComb.Polytope.Pebbles
public import TopComb.Polytopes.NeighborlyFaceNumbers
public import TopComb.Polytopes.SimplicialPerturbations
public import TopComb.Polytopes.VertexStarShellings

/-!
# The upper bound theorem: the cases of equality

Let `P` be a polytope of dimension `d ≥ 1` with `n` vertices, and let `h_k` be the h-vector of its
boundary complex if `P` is simplicial.

* `TopComb.Polytopes.forall_hNumber_eq_choose_iff_isNeighborly`: for a simplicial `P` with
  `n ≥ d + 2` **the equation `h_k = binom (n - d - 1 + k) k` holds for all `k ≤ l` if and only if
  `l ≤ d / 2` and `P` is `l`-neighborly**.
* `TopComb.Polytopes.forall_succ_mul_hNumber_succ_eq_iff`,
  `TopComb.Polytopes.forall_sum_hNumber_link_eq_iff`: the cases of equality in McMullen's inequality
  `(k + 1) h_(k+1) ≤ (n - d + k) h_k` and in the inequality `∑_v h_k(link v) ≤ n h_k`.
* `TopComb.Polytopes.ncard_isKFace_eq_cyclicFaceNumber`: the numbers of faces of a simplicial
  `⌊d/2⌋`-neighborly polytope are those of the cyclic polytope.
* `TopComb.Polytopes.isNeighborly_of_ncard_isKFace_eq`: **if a polytope has for one `k` with
  `⌊d/2⌋ ≤ k ≤ d` as many faces of dimension `k - 1` as the cyclic polytope, then it is
  `⌊d/2⌋`-neighborly**, and it is simplicial if `⌊d/2⌋ < k`.
* `TopComb.Polytopes.ncard_facets_le`, `TopComb.Polytopes.ncard_facets_le_sum`: Seidel's bounds.

## References

* P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179-184.
* R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Comput. Geom. 5 (1995), 115-116.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.4.
-/

public section

open Set Convex PreAbstractSimplicialComplex TopComb.PolytopeTverberg TopComb.Polytope
open TopComb.FaceNumbers TopComb.SimplicialPolytopes

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k l : ℕ}

omit [FiniteDimensional ℝ E] in
theorem nonempty_of_affineDim_pos (h : 1 ≤ affineDim P) : P.Nonempty := by
  by_contra hP
  rw [not_nonempty_iff_eq_empty.1 hP, affineDim_def, vectorSpan_empty, finrank_bot] at h
  omega

/-- The Dehn–Sommerville equations for the boundary complex of a simplicial polytope. -/
theorem hNumber_sub_boundaryComplex (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) :
    ∀ i ≤ d, (boundaryComplex P).hNumber d (d - i) = (boundaryComplex P).hNumber d i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact fun i hi => hNumber_sub_eq_boundaryComplex hP hs hdim hi

theorem hNumber_boundaryComplex_le_choose (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (i : ℕ) :
    (boundaryComplex P).hNumber d i ≤ ((P.extremePoints ℝ).ncard - d + i - 1).choose i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact hNumber_boundaryComplex_le hP hs hdim i

/-- The faces of dimension `k` of a simplicial polytope are counted by its boundary complex. -/
theorem ncard_isKFace_eq_augFaceCount (hP : IsPolytope P) (hs : IsSimplicial P)
    (hk : k < affineDim P) :
    {G | IsKFace P k G}.ncard = (boundaryComplex P).augFaceCount (k + 1) := by
  rw [augFaceCount_succ, faceCount_boundaryComplex_eq (d := affineDim P - 1) hP hs
    (by rw [← affineDim_def]; omega) (by omega)]

omit [FiniteDimensional ℝ E] in
theorem _root_.TopComb.PolytopeTverberg.IsNeighborly.mono' (h : IsNeighborly P k) (hl : l ≤ k) :
    IsNeighborly P l := fun S hS hc => h S hS (hc.trans hl)

/-- A simplicial polytope with `n` vertices is `l`-neighborly, `l ≤ d`, if and only if its boundary
complex has `binom n k` faces with `k` vertices for all `k ≤ l`. -/
theorem forall_augFaceCount_eq_choose_iff (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : 1 ≤ affineDim P) (hl : l ≤ affineDim P) :
    (∀ k ≤ l, (boundaryComplex P).augFaceCount k = (P.extremePoints ℝ).ncard.choose k) ↔
      IsNeighborly P l := by
  have hn := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos hd)
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · intro S _ hc
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc), Finset.coe_empty, convexHull_empty]
      exact fun h => absurd h not_nonempty_empty
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [← ncard_isKFace_eq_choose_iff hP (by omega), ncard_isKFace_eq_augFaceCount hP hs hl]
      exact h _ le_rfl
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.choose_zero_right, augFaceCount_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [← ncard_isKFace_eq_augFaceCount hP hs (by omega)]
      exact (ncard_isKFace_eq_choose_iff hP (by omega)).2 (h.mono' hk)

/-- **The case of equality in McMullen's lemma** (G. M. Ziegler, *Lectures on Polytopes*, Lemma
8.26). Let `P` be a simplicial polytope of dimension `d ≥ 1` with `n ≥ d + 2` vertices. The equation
`h_k = binom (n - d - 1 + k) k` holds for all `k ≤ l` if and only if `l ≤ d / 2` and `P` is
`l`-neighborly. For a simplex it holds for all `k ≤ d`. -/
theorem forall_hNumber_eq_choose_iff_isNeighborly (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (hn : d + 2 ≤ (P.extremePoints ℝ).ncard) :
    (∀ k ≤ l, (boundaryComplex P).hNumber d k =
        ((P.extremePoints ℝ).ncard - d + k - 1).choose k) ↔
      l ≤ d / 2 ∧ IsNeighborly P l := by
  have key : ∀ m ≤ d, (∀ k ≤ m, (boundaryComplex P).hNumber d k =
      ((P.extremePoints ℝ).ncard - d + k - 1).choose k) ↔ IsNeighborly P m := fun m hm => by
    rw [forall_hNumber_eq_choose_iff (by omega) hm,
      forall_augFaceCount_eq_choose_iff hP hs (by omega) (by omega)]
  constructor
  · intro h
    have hl : l ≤ d / 2 := by
      by_contra! hl
      have h1 := (key (d / 2 + 1) (by omega)).1 fun k hk => h k (by omega)
      have h2 := isSimplex_of_isNeighborly hP h1 (by omega)
      rw [isSimplex_iff_ncard_extremePoints hP,
        faceRank_of_nonempty (nonempty_of_affineDim_pos (by omega))] at h2
      omega
    exact ⟨hl, (key l (by omega)).1 h⟩
  · rintro ⟨hl, h⟩
    exact (key l (by omega)).2 h

/-- **The case of equality in McMullen's inequality** `(k + 1) h_(k+1) ≤ (n - d + k) h_k` (G. M.
Ziegler, *Lectures on Polytopes*, (8.27), p. 257): it holds with equality for all `k ≤ l`, `l < d`,
if and only if the polytope is `(l + 1)`-neighborly. -/
theorem forall_succ_mul_hNumber_succ_eq_iff (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hl : l < d) :
    (∀ k ≤ l, (k + 1) * (boundaryComplex P).hNumber d (k + 1) =
        ((P.extremePoints ℝ).ncard - d + k) * (boundaryComplex P).hNumber d k) ↔
      IsNeighborly P (l + 1) := by
  have hn := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [← forall_augFaceCount_eq_choose_iff hP hs (by omega) (by omega),
    ← forall_hNumber_eq_choose_iff (d := d) (by omega) hl]
  obtain ⟨m, hm⟩ : ∃ m, (P.extremePoints ℝ).ncard = d + 1 + m := ⟨_, (Nat.add_sub_of_le
    (by omega : d + 1 ≤ (P.extremePoints ℝ).ncard)).symm⟩
  rw [hm]
  have hc : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) * (m + k + 1).choose (k + 1) =
      (m + k + 1) * (m + k).choose k := fun k => by
    have h := Nat.add_one_mul_choose_eq (m + k) k
    have h1 := congrArg (Nat.cast (R := ℤ)) h
    push_cast at h1 ⊢
    linarith
  have h1 : ∀ k, d + 1 + m - d + k - 1 = m + k := fun k => by omega
  simp only [h1]
  push_cast
  constructor
  · intro h k
    induction k with
    | zero => intro _; simp [hNumber_zero]
    | succ k ih =>
      intro hk
      have h2 := h k (by omega)
      rw [ih (by omega)] at h2
      have h3 := hc k
      push_cast at h3
      refine mul_left_cancel₀ (by positivity : ((k : ℤ) + 1) ≠ 0) ?_
      rw [h2, ← add_assoc, h3]
      ring
  · intro h k hk
    have h3 := hc k
    push_cast at h3
    rw [h (k + 1) (by omega), h k (by omega), ← add_assoc, h3]
    ring

/-- **The case of equality in the inequality** `∑_v h_k(link v) ≤ n h_k` (G. M. Ziegler, *Lectures
on Polytopes*, (8.27b), p. 257): equality holds for all `k ≤ l`, `l ≤ d`, if and only if the
polytope, which has dimension `d + 1`, is `(l + 1)`-neighborly. -/
theorem forall_sum_hNumber_link_eq_iff [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) (hl : l ≤ d) :
    (∀ k ≤ l, ∑ v ∈ hP.extremePoints_finite.toFinset,
        (link (boundaryComplex P) {v}).hNumber d k =
          (P.extremePoints ℝ).ncard * (boundaryComplex P).hNumber (d + 1) k) ↔
      IsNeighborly P (l + 1) := by
  rw [← forall_succ_mul_hNumber_succ_eq_iff hP hs hdim (by omega)]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [sum_hNumber_link_boundaryComplex hP (by omega)]
  push_cast
  constructor <;> intro h <;> linarith

/-- The same condition for the single links: `h_k(link v) = h_k` holds for all vertices `v` and all
`k ≤ l` if and only if the polytope is `(l + 1)`-neighborly. -/
theorem forall_hNumber_link_eq_iff [DecidableEq E] (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) (hl : l ≤ d) :
    (∀ k ≤ l, ∀ v ∈ P.extremePoints ℝ, (link (boundaryComplex P) {v}).hNumber d k =
        (boundaryComplex P).hNumber (d + 1) k) ↔ IsNeighborly P (l + 1) := by
  rw [← forall_sum_hNumber_link_eq_iff hP hs hdim hl]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  have h1 := Finset.sum_eq_sum_iff_of_le (s := hP.extremePoints_finite.toFinset)
    (f := fun v => (link (boundaryComplex P) {v}).hNumber d k)
    (g := fun _ => (boundaryComplex P).hNumber (d + 1) k) fun v hv =>
      (hNumber_link_le hP hs hdim (hP.extremePoints_finite.mem_toFinset.1 hv) k).2
  rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ hP.extremePoints_finite] at h1
  rw [h1]
  simp only [Finite.mem_toFinset]

/-- **The numbers of faces of a neighborly simplicial polytope**: they are the numbers of faces of
the cyclic polytope of the same dimension `d` with the same number of vertices. -/
theorem ncard_isKFace_eq_cyclicFaceNumber (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (h : IsNeighborly P (d / 2)) (hk : k < d) :
    {G | IsKFace P k G}.ncard = cyclicFaceNumber (P.extremePoints ℝ).ncard d (k + 1) := by
  have hn := affineDim_lt_ncard_extremePoints hP (nonempty_of_affineDim_pos (P := P) (by omega))
  rw [← forall_augFaceCount_eq_choose_iff hP hs (by omega) (by omega),
    ← forall_hNumber_eq_choose_iff (d := d) (by omega) (by omega)] at h
  rw [ncard_isKFace_eq_augFaceCount hP hs (by omega)]
  have h1 : ((boundaryComplex P).augFaceCount (k + 1) : ℚ) =
      cyclicFaceNumber (P.extremePoints ℝ).ncard d (k + 1) := by
    rw [augFaceCount_eq_halfSum (hNumber_sub_boundaryComplex hP hs hdim (by omega)) hk,
      cyclicFaceNumber_eq_halfSum _ hk]
    refine halfSum_congr fun i hi => ?_
    rw [h i (by omega)]
    norm_cast
  exact_mod_cast h1

/-- **The case of equality in the upper bound theorem** (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 8.23). Let `P` be a polytope of dimension `d`. If `P` has for one `k` with `⌊d/2⌋ ≤ k + 1`
and `k < d` as many faces of dimension `k` as the cyclic polytope of dimension `d` with the same
number of vertices, then `P` is `⌊d/2⌋`-neighborly, and if `⌊d/2⌋ ≤ k`, then `P` is simplicial. -/
theorem isNeighborly_of_ncard_isKFace_eq (hP : IsPolytope P) (hdim : affineDim P = d)
    (hdk : d / 2 ≤ k + 1) (hk : k < d)
    (h : {G | IsKFace P k G}.ncard = cyclicFaceNumber (P.extremePoints ℝ).ncard d (k + 1)) :
    IsNeighborly P (d / 2) ∧ (d / 2 ≤ k → IsSimplicial P) := by
  have hne := nonempty_of_affineDim_pos (P := P) (by omega)
  have hn := affineDim_lt_ncard_extremePoints hP hne
  have hs : d / 2 ≤ k → IsSimplicial P := by
    intro hdk'
    by_contra hs
    obtain ⟨g, P', -, hg, -, hext, hP', hs', hspan, hf⟩ :=
      exists_simplicial_perturbation hP hne one_pos
    have h1 := (hf k (by omega)).2 hs (by omega)
    have hdim' : affineDim P' = d := by
      rw [affineDim_def, ← direction_affineSpan, hspan, direction_affineSpan, ← affineDim_def, hdim]
    have h2 := ncard_isKFace_le (d := d - 1) (j := k) hP' (by rw [← affineDim_def]; omega)
      (by omega)
    rw [hext, hg.ncard_image, show d - 1 + 1 = d by omega, ← h] at h2
    omega
  refine ⟨?_, hs⟩
  rcases hdk.eq_or_lt with hdk' | hdk'
  · rw [cyclicFaceNumber_eq_choose (by omega) (by omega)] at h
    rw [hdk']
    exact (ncard_isKFace_eq_choose_iff hP (by omega)).1 h
  · have hs := hs (by omega)
    rw [← forall_augFaceCount_eq_choose_iff hP hs (by omega) (by omega),
      ← forall_hNumber_eq_choose_iff (d := d) (by omega) (by omega)]
    rw [ncard_isKFace_eq_augFaceCount hP hs (by omega)] at h
    exact fun i hi => hNumber_eq_of_augFaceCount_eq_cyclicFaceNumber
      (hNumber_sub_boundaryComplex hP hs hdim (by omega))
      (fun i _ => hNumber_boundaryComplex_le_choose hP hs hdim (by omega) i) hdk hk h (by omega)

/-- **Seidel's bound for the number of facets** (G. M. Ziegler, *Lectures on Polytopes*, p. 258): a
polytope of dimension `d ≥ 1` with `n` vertices has at most `2 * ∑_{i ≤ d / 2} binom n i` facets. -/
theorem ncard_facets_le (hP : IsPolytope P) (hdim : affineDim P = d + 1) :
    {G | IsKFace P d G}.ncard ≤
      2 * ∑ i ∈ Finset.range ((d + 1) / 2 + 1), (P.extremePoints ℝ).ncard.choose i :=
  (ncard_isKFace_le hP hdim le_rfl).trans (cyclicFaceNumber_self_le (by omega) _)

/-- **Seidel's bound in terms of the numbers of faces**: the number of facets of a simplicial
polytope of dimension `d + 1` is at most twice the number of its proper faces with at most
`(d + 1) / 2` vertices, the empty face included. -/
theorem ncard_facets_le_sum (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d + 1) :
    {G | IsKFace P d G}.ncard ≤
      2 * ∑ i ∈ Finset.range ((d + 1) / 2 + 1), (boundaryComplex P).augFaceCount i := by
  rw [ncard_isKFace_eq_augFaceCount hP hs (by omega)]
  exact augFaceCount_self_le (hNumber_sub_boundaryComplex hP hs hdim (by omega))
    fun i => (isShellable_boundaryComplex hP hs hdim).hNumber_nonneg
      (boundaryComplex_ne_bot hP hs hdim) i

end TopComb.Polytopes
