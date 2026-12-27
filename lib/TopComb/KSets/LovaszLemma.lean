module

public import Mathlib.Analysis.Convex.Intrinsic
public import TopComb.KSets.Counting
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Analysis.Convex.OpenSimplex
import TopComb.KSets.Interleaving
import TopComb.KSets.RayCrossings

/-!
# The Lovász lemma for halving facets

Let `n` points of `ℝ^d` be in general position. A line that is not parallel to any halving facet
meets the relative interiors of at most `C(n, d - 1) / 2` halving facets, `d ≥ 2`. In the plane
these are at most `n / 2` halving edges.

For the proof the line is first moved a little, so that it is in general position with respect to
the points and meets the same halving facets. The space is projected along the line. The line
becomes a point `a`, and the halving facets become simplices of dimension `d - 1`. A generic ray
from `a` leaves each of the simplices that contain `a` through one facet, and the numbers of exits
and entries agree for every other simplex. If the ray crosses the convex hull of a set `R` of
`d - 1` points, then by the interleaving lemma the numbers of the exits and of the entries for the
halving facets that contain `R` differ by one. So the number of the halving facets that the line
meets is at most the number of the sets `R` that the ray crosses. The opposite ray crosses other
sets, and there are `C(n, d - 1)` sets of `d - 1` points.

## Main results

* `TopComb.KSets.two_mul_ncard_halvingFacets_line_le`: **the Lovász lemma**, for the points on the
  line that are combinations of the vertices with positive coefficients.
* `TopComb.KSets.two_mul_ncard_halvingFacets_intrinsicInterior_le`: the same for the relative
  interiors of the convex hulls.
* `TopComb.KSets.ncard_halvingFacets_intrinsicInterior_le`: the bound `C(n, d - 1)` in all
  dimensions.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Corollary 11.3.2.
* L. Lovász, *On the number of halving lines*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 14
  (1971), 107–108.
-/

public section

open Module Finset EuclideanSpace Filter Topology

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ}

private theorem apply_add_smul (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : g (x + t • w) = g x + t * g.linear w := by
  rw [add_comm x, ← vadd_eq_add, g.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, add_comm]

/-! ### Lines in general position -/

section Generic

variable {p : ι → EuclideanSpace ℝ (Fin d)}
  {L : Finset ι → ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} {v a w : EuclideanSpace ℝ (Fin d)}

/-- The functions `L T i` are the barycentric coordinates of the points of `T` after the projection
along `v`, for all sets `T` of `d` points. -/
private structure IsCoordinates (p : ι → EuclideanSpace ℝ (Fin d))
    (L : Finset ι → ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Prop where
  one : ∀ T, #T = d → ∀ i ∈ T, L T i (p i) = 1
  zero : ∀ T, #T = d → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → L T i (p j) = 0
  linear : ∀ T, #T = d → ∀ i ∈ T, (L T i).linear v = 0
  sum : ∀ T, #T = d → ∀ x, ∑ i ∈ T, L T i x = 1
  comb : ∀ T, #T = d → ∀ x, ∃ t : ℝ, x + t • v = ∑ i ∈ T, L T i x • p i

/-- The ray from `a` in the direction `w`, translated along `v`, meets the relative interior of the
convex hull of the points of `R`. -/
private def Crossed (p : ι → EuclideanSpace ℝ (Fin d)) (v a w : EuclideanSpace ℝ (Fin d))
    (R : Finset ι) : Prop :=
  ∃ s > (0 : ℝ), ∃ (t : ℝ) (c : ι → ℝ), (∀ i ∈ R, 0 < c i) ∧ ∑ i ∈ R, c i = 1 ∧
    a + s • w + t • v = ∑ i ∈ R, c i • p i

variable [DecidableEq ι]

private theorem crossesFacet_iff (hL : IsCoordinates p L v) {T : Finset ι} (hT : #T = d) {x : ι}
    (hx : x ∈ T) : CrossesFacet T (fun i => L T i a) (fun i => (L T i).linear w) x ↔
      Crossed p v a w (T.erase x) := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨t, ht⟩ := hL.comb T hT (a + s • w)
    have h3 := hL.sum T hT (a + s • w)
    have h4 : L T x (a + s • w) = 0 := by rw [apply_add_smul, h1]
    rw [← add_sum_erase _ _ hx, h4] at h3 ht
    rw [zero_add] at h3
    rw [zero_smul, zero_add] at ht
    exact ⟨s, hs, t, fun i => L T i (a + s • w), fun i hi => by
      beta_reduce
      rw [apply_add_smul]
      exact h2 i (mem_of_mem_erase hi) (ne_of_mem_erase hi), h3, ht⟩
  · rintro ⟨s, hs, t, c, hc, hc1, h1⟩
    have h2 : ∀ i ∈ T, L T i a + s * (L T i).linear w =
        ∑ j ∈ T.erase x, c j * L T i (p j) := fun i hi => by
      rw [← apply_sum_smul _ hc1, ← h1, apply_add_smul, apply_add_smul, hL.linear T hT i hi]
      ring
    refine ⟨s, hs, (h2 x hx).trans (sum_eq_zero fun j hj => ?_), fun i hi hix => ?_⟩
    · rw [hL.zero T hT x hx j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm, mul_zero]
    · simp only [h2 i hi]
      have hi' : i ∈ T.erase x := mem_erase.2 ⟨hix, hi⟩
      rw [sum_eq_single_of_mem i hi' fun j hj hji => by
        rw [hL.zero T hT i hi j (mem_of_mem_erase hj) hji.symm, mul_zero], hL.one T hT i hi,
        mul_one]
      exact hc i hi'

variable [Fintype ι]

/-- If the ray crosses the hull of a set `R` of `d - 1` points, then the exits and the entries for
the halving facets that contain `R` differ by one. -/
private theorem sum_sign_insert_le (hp : InGeneralPosition p) (hL : IsCoordinates p L v)
    (ha : ∀ T, #T = d → ∀ i ∈ T, L T i a ≠ 0) [DecidablePred (· ∈ halvingFacets p)]
    {R : Finset ι} (hR : #R + 1 = d) :
    ∑ x with insert x R ∈ halvingFacets p,
      ((SignType.sign (L (insert x R) x a) : SignType) : ℤ) ≤ 1 := by
  by_cases h : ∃ x₀, insert x₀ R ∈ halvingFacets p
  swap
  · rw [filter_false_of_mem fun x _ hx => h ⟨x, hx⟩, sum_empty]
    exact zero_le_one
  obtain ⟨x₀, hx₀⟩ := h
  have hnot : ∀ x, insert x R ∈ halvingFacets p → x ∉ R := fun x hx hxR => by
    have h1 := hx.1
    rw [insert_eq_of_mem hxR, finrank_euclideanSpace_fin] at h1
    omega
  have hcard : ∀ x ∉ R, #(insert x R) = d := fun x hx => (card_insert_of_notMem hx).trans hR
  have hc₀ := hcard x₀ (hnot x₀ hx₀)
  set h := L (insert x₀ R) x₀ with hh
  have h0 : ∀ i ∈ R, h (p i) = 0 := fun i hi =>
    hL.zero _ hc₀ x₀ (mem_insert_self _ _) i (mem_insert_of_mem hi) fun h1 =>
      hnot x₀ hx₀ (h1 ▸ hi)
  have key : ∀ x ∉ R, ∀ y, h y = L (insert x R) x y * h (p x) := fun x hx y => by
    obtain ⟨t, ht⟩ := hL.comb _ (hcard x hx) y
    have h1 := congrArg h ht
    rw [apply_add_smul, hL.linear _ hc₀ x₀ (mem_insert_self _ _), mul_zero, add_zero,
      apply_sum_smul h (hL.sum _ (hcard x hx) y), sum_insert hx,
      sum_eq_zero fun i hi => by rw [h0 i hi, mul_zero], add_zero] at h1
    exact h1
  have h1 : ∀ x ∉ R, h (p x) ≠ 0 := fun x hx h1 => by
    have h2 := key x hx (p x₀)
    rw [h1, mul_zero, hh, hL.one _ hc₀ x₀ (mem_insert_self _ _)] at h2
    exact one_ne_zero h2
  have hn : Even (Nat.card ι + d) := by
    obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets hp hx₀
    exact ⟨k + d, by omega⟩
  have h2 := sum_sign_halvingFacets hp hR hn h0 h1
  have h3 : ∑ x with insert x R ∈ halvingFacets p,
      ((SignType.sign (L (insert x R) x a) : SignType) : ℤ) =
      ((SignType.sign (h a) : SignType) : ℤ) *
        ∑ x with insert x R ∈ halvingFacets p, ((SignType.sign (h (p x)) : SignType) : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' := hnot x (mem_filter.1 hx).2
    rw [key x hx' a, sign_mul]
    rcases (h1 x hx').lt_or_gt with h4 | h4 <;> simp [h4]
  rw [h3, h2]
  have h4 : h a ≠ 0 := ha _ hc₀ x₀ (mem_insert_self _ _)
  rcases h4.lt_or_gt with h4 | h4 <;> split_ifs <;> simp [h4]

open scoped Classical in
/-- The number of the halving facets whose projections contain `a` is at most the number of sets of
`d - 1` points that are crossed by a generic ray from `a`. -/
private theorem card_halvingFacets_le_card_crossed (hd : 2 ≤ d) (hp : InGeneralPosition p)
    (hL : IsCoordinates p L v) (ha : ∀ T, #T = d → ∀ i ∈ T, L T i a ≠ 0)
    (hw : ∀ T, #T = d → ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      L T i a * (L T j).linear w ≠ L T j a * (L T i).linear w) :
    #{T | T ∈ halvingFacets p ∧ ∀ i ∈ T, 0 < L T i a} ≤
      #{R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a w R} := by
  have hcard : ∀ T ∈ halvingFacets p, #T = d := fun T hT => hT.1.trans finrank_euclideanSpace_fin
  have h1 : ∀ T ∈ halvingFacets p, (if ∀ i ∈ T, 0 < L T i a then 1 else 0 : ℤ) =
      ∑ x ∈ T with Crossed p v a w (T.erase x), ((SignType.sign (L T x a) : SignType) : ℤ) := by
    intro T hT
    have hT := hcard T hT
    refine (?_ : _ = _).trans ((ite_forall_pos_eq_sum_sign (T := T) (c := fun i => L T i a)
      (μ := fun i => (L T i).linear w) ?_ ?_ (hw T hT) (ha T hT)).trans
        (sum_congr (filter_congr fun x hx => crossesFacet_iff hL hT hx) fun _ _ => rfl))
    · congr
    · have h2 : ∀ i, (L T i).linear w = L T i (a + (1 : ℝ) • w) - L T i a := fun i => by
        rw [apply_add_smul]
        ring
      rw [sum_congr rfl fun i _ => h2 i, sum_sub_distrib, hL.sum T hT, hL.sum T hT, sub_self]
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < #T by omega)
      by_contra! h2
      refine hw T hT i hi j hj hij ?_
      rw [h2 i hi, h2 j hj, mul_zero, mul_zero]
  have h2 : (#{T | T ∈ halvingFacets p ∧ ∀ i ∈ T, 0 < L T i a} : ℤ) =
      ∑ R ∈ (univ : Finset ι).powersetCard (d - 1) with Crossed p v a w R,
        ∑ x with insert x R ∈ halvingFacets p,
          ((SignType.sign (L (insert x R) x a) : SignType) : ℤ) := by
    rw [← filter_filter, card_filter]
    push_cast
    rw [sum_congr rfl fun T hT => h1 T (mem_filter.1 hT).2, sum_sigma', sum_sigma']
    refine sum_bij' (fun q _ => ⟨q.1.erase q.2, q.2⟩) (fun q _ => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨T, x⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h ⊢
      obtain ⟨hT, hx, h⟩ := h
      rw [insert_erase hx, card_erase_of_mem hx, hcard T hT]
      exact ⟨⟨rfl, h⟩, hT⟩
    · rintro ⟨R, x⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h ⊢
      obtain ⟨⟨hR, h⟩, hT⟩ := h
      have hx : x ∉ R := fun hx => by
        have h3 := hcard _ hT
        rw [insert_eq_of_mem hx] at h3
        omega
      rw [erase_insert hx]
      exact ⟨hT, mem_insert_self _ _, h⟩
    · rintro ⟨T, x⟩ h
      simp only [mem_sigma, mem_filter] at h
      simp only [insert_erase h.2.1]
    · rintro ⟨R, x⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h
      have hx : x ∉ R := fun hx => by
        have h3 := hcard _ h.2
        rw [insert_eq_of_mem hx] at h3
        omega
      simp only [erase_insert hx]
    · rintro ⟨T, x⟩ h
      simp only [mem_sigma, mem_filter] at h
      simp only [insert_erase h.2.1]
  have h3 : (#{T | T ∈ halvingFacets p ∧ ∀ i ∈ T, 0 < L T i a} : ℤ) ≤
      #{R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a w R} := by
    rw [h2]
    refine (sum_le_card_nsmul _ _ 1 fun R hR => ?_).trans (by simp)
    have h4 := (mem_powersetCard.1 (mem_filter.1 hR).1).2
    exact sum_sign_insert_le hp hL ha (by omega)
  exact_mod_cast h3

open scoped Classical in
/-- **The Lovász lemma for lines in general position.** -/
private theorem two_mul_card_le_of_generic (hd : 2 ≤ d) (hp : InGeneralPosition p)
    (hL : IsCoordinates p L v) (ha : ∀ T, #T = d → ∀ i ∈ T, L T i a ≠ 0)
    (hw : ∀ T, #T = d → ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      L T i a * (L T j).linear w ≠ L T j a * (L T i).linear w) :
    2 * #{T | T ∈ halvingFacets p ∧ ∀ i ∈ T, 0 < L T i a} ≤ (Fintype.card ι).choose (d - 1) := by
  rcases Finset.eq_empty_or_nonempty
    ({T | T ∈ halvingFacets p ∧ ∀ i ∈ T, 0 < L T i a} : Finset (Finset ι)) with h | ⟨S, hS⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have hS' : #S = d := (mem_filter.1 hS).2.1.1.trans finrank_euclideanSpace_fin
  have h1 := card_halvingFacets_le_card_crossed hd hp hL ha hw
  have h2 := card_halvingFacets_le_card_crossed (w := -w) hd hp hL ha
    fun T hT i hi j hj hij h => hw T hT i hi j hj hij (by simpa using h)
  have h3 : Disjoint
      ({R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a w R} : Finset (Finset ι))
      {R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a (-w) R} := by
    refine disjoint_left.2 fun R hR hR' => ?_
    obtain ⟨hR, s, hs, t, c, -, hc, h3⟩ := mem_filter.1 hR
    obtain ⟨-, s', hs', t', c', -, hc', h4⟩ := mem_filter.1 hR'
    have hR := (mem_powersetCard.1 hR).2
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := R) (t := S) (by omega)
    have hT : #(insert x R) = d := by rw [card_insert_of_notMem hx]; omega
    set h := L (insert x R) x with hh
    have h5 : ∀ c : ι → ℝ, ∑ i ∈ R, c i = 1 → h (∑ i ∈ R, c i • p i) = 0 := fun c hc => by
      rw [apply_sum_smul h hc]
      refine sum_eq_zero fun i hi => ?_
      rw [hL.zero _ hT x (mem_insert_self _ _) i (mem_insert_of_mem hi) fun h1 => hx (h1 ▸ hi),
        mul_zero]
    have h6 : h.linear v = 0 := hL.linear _ hT x (mem_insert_self _ _)
    have h7 := h5 c hc
    have h8 := h5 c' hc'
    rw [← h3, apply_add_smul, apply_add_smul, h6] at h7
    rw [← h4, apply_add_smul, apply_add_smul, h6, map_neg] at h8
    have h9 : (s + s') * h a = 0 := by linear_combination s' * h7 + s * h8
    exact ha _ hT x (mem_insert_self _ _) ((mul_eq_zero.1 h9).resolve_left (by positivity))
  have h4 : #({R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a w R} ∪
      {R ∈ (univ : Finset ι).powersetCard (d - 1) | Crossed p v a (-w) R}) ≤
        (Fintype.card ι).choose (d - 1) := by
    refine (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans ?_
    rw [card_powersetCard, card_univ]
  rw [card_union_of_disjoint h3] at h4
  omega

end Generic

/-! ### A small motion of a line -/

private theorem eventually_pos {A : ℝ} (B : ℝ) (hA : 0 < A) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, 0 < A + ε * B := by
  have h : Tendsto (fun ε : ℝ => A + ε * B) (𝓝 0) (𝓝 (A + 0 * B)) :=
    (by fun_prop : Continuous fun ε : ℝ => A + ε * B).tendsto 0
  rw [zero_mul, add_zero] at h
  exact (h.eventually_const_lt hA).filter_mono nhdsWithin_le_nhds

private theorem eventually_ne (A : ℝ) {B : ℝ} (hB : B ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, A + ε * B ≠ 0 := by
  rcases eq_or_ne A 0 with rfl | hA
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [zero_add]
    exact mul_ne_zero hε hB
  · have h : Tendsto (fun ε : ℝ => A + ε * B) (𝓝 0) (𝓝 (A + 0 * B)) :=
      (by fun_prop : Continuous fun ε : ℝ => A + ε * B).tendsto 0
    rw [zero_mul, add_zero] at h
    exact (h.eventually_ne hA).filter_mono nhdsWithin_le_nhds

private theorem exists_linear_ne_zero {g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : g x ≠ g y) : ∃ u, g.linear u ≠ 0 :=
  ⟨x -ᵥ y, by rw [AffineMap.linear_apply_vsub]; exact vsub_ne_zero.2 h⟩

variable [Finite ι]

/-- **The Lovász lemma**, for points with positive coordinates. Let `n` points of `ℝ^d`, `d ≥ 2`, be
in general position, and let the line `{a + t v}` not be parallel to any halving facet. Then at most
`C(n, d - 1) / 2` halving facets `T` are such that a point of the line is a combination of the
points of `T` with positive coefficients of sum `1`. -/
theorem two_mul_ncard_halvingFacets_line_le (hd : 2 ≤ d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (a : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ T ∈ halvingFacets p, v ∉ vectorSpan ℝ (p '' T)) :
    2 * {T ∈ halvingFacets p | ∃ (t : ℝ) (c : ι → ℝ), (∀ i ∈ T, 0 < c i) ∧ ∑ i ∈ T, c i = 1 ∧
      a + t • v = ∑ i ∈ T, c i • p i}.ncard ≤ (Nat.card ι).choose (d - 1) := by
  classical
  have := Fintype.ofFinite ι
  have hcard : ∀ T ∈ halvingFacets p, #T = d := fun T hT => hT.1.trans finrank_euclideanSpace_fin
  choose! f κ hf hf0 hκ1 hκ0 hspan hκ using fun (T : Finset ι) (hT : #T = d) =>
    exists_simplexForms (by omega : 0 < d) hp hT
  have hfv : ∀ T ∈ halvingFacets p, (f T).linear v ≠ 0 := fun T hT h => by
    have hT' := hcard T hT
    obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #T by omega)
    have h1 : f T (p i + (1 : ℝ) • v) = 0 := by rw [apply_add_smul, h, hf0 T hT' i hi]; ring
    have h2 := AffineSubspace.vsub_mem_direction (hspan T hT' _ h1)
      (mem_affineSpan ℝ (Set.mem_image_of_mem p (mem_coe.2 hi)))
    rw [direction_affineSpan] at h2
    exact hv T hT (by simpa using h2)
  -- the direction is moved
  obtain ⟨u, hu⟩ : ∃ u, ∀ T : {T : Finset ι // #T = d}, (f T.1).linear u ≠ 0 :=
    Dual.exists_forall_ne_zero_of_forall_exists (fun T : {T : Finset ι // #T = d} =>
      (f T.1).linear) fun T => by
        by_contra! h1
        exact hf T.1 T.2 (LinearMap.ext h1)
  have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ T : {T : Finset ι // #T = d},
      (f T.1).linear v + ε * (f T.1).linear u ≠ 0 :=
    eventually_all.2 fun T => eventually_ne _ (hu T)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ q : Finset ι × ι, q.1 ∈ halvingFacets p →
      0 < projectedCoord (f q.1) (κ q.1 q.2) v a →
        0 < projectedCoord (f q.1) (κ q.1 q.2) (v + ε • u) a := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q.1 ∈ halvingFacets p ∧ 0 < projectedCoord (f q.1) (κ q.1 q.2) v a
    swap
    · exact .of_forall fun ε h3 h4 => absurd ⟨h3, h4⟩ hq
    have h3 : ContinuousAt (fun ε : ℝ => κ q.1 q.2 a - ((κ q.1 q.2).linear v +
        ε * (κ q.1 q.2).linear u) / ((f q.1).linear v + ε * (f q.1).linear u) * f q.1 a) 0 := by
      have h4 : (f q.1).linear v + 0 * (f q.1).linear u ≠ 0 := by simpa using hfv _ hq.1
      fun_prop (disch := exact h4)
    have h4 := h3.tendsto
    simp only [zero_mul, add_zero, ← projectedCoord_apply] at h4
    filter_upwards [(h4.eventually_const_lt hq.2).filter_mono nhdsWithin_le_nhds] with ε h5 _ _
    rw [projectedCoord_apply]
    simpa using h5
  obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
  set v' := v + ε • u
  have hfv' : ∀ T, #T = d → (f T).linear v' ≠ 0 := fun T hT => by simpa [v'] using h1 ⟨T, hT⟩
  let L : Finset ι → ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := fun T i =>
    projectedCoord (f T) (κ T i) v'
  have hL : IsCoordinates p L v' :=
    { one := fun T hT i hi =>
        (projectedCoord_apply_point (hf0 T hT i hi)).trans (hκ1 T hT i hi)
      zero := fun T hT i hi j hj hij =>
        (projectedCoord_apply_point (hf0 T hT j hj)).trans (hκ0 T hT i hi j hj hij)
      linear := fun T hT i _ => linear_projectedCoord_apply_self (hfv' T hT)
      sum := fun T hT x => sum_projectedCoord (fun x hx => (hκ T hT x hx).1) (hfv' T hT) x
      comb := fun T hT x =>
        exists_add_smul_eq_sum_projectedCoord (fun x hx => (hκ T hT x hx).2) (hfv' T hT) x }
  -- the point is moved
  have hLu : ∀ q : {q : Finset ι × ι // #q.1 = d ∧ q.2 ∈ q.1}, ∃ u, (L q.1.1 q.1.2).linear u ≠ 0 :=
    fun ⟨⟨T, i⟩, hT, hi⟩ => by
      obtain ⟨j, hj, hji⟩ := exists_mem_ne (show 1 < #T by simp only at hT; omega) i
      refine exists_linear_ne_zero (x := p i) (y := p j) ?_
      rw [hL.one T hT i hi, hL.zero T hT i hi j hj hji.symm]
      exact one_ne_zero
  obtain ⟨u', hu'⟩ := Dual.exists_forall_ne_zero_of_forall_exists
    (fun q : {q : Finset ι × ι // #q.1 = d ∧ q.2 ∈ q.1} => (L q.1.1 q.1.2).linear) hLu
  have h3 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ q : {q : Finset ι × ι // #q.1 = d ∧ q.2 ∈ q.1},
      L q.1.1 q.1.2 a + ε * (L q.1.1 q.1.2).linear u' ≠ 0 :=
    eventually_all.2 fun q => eventually_ne _ (hu' q)
  have h4 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ q : Finset ι × ι, 0 < L q.1 q.2 a →
      0 < L q.1 q.2 a + ε * (L q.1 q.2).linear u' :=
    eventually_all.2 fun q => eventually_imp_distrib_left.2 fun h => eventually_pos _ h
  obtain ⟨δ, h3, h4⟩ := (h3.and h4).exists
  set a' := a + δ • u'
  have ha' : ∀ T, #T = d → ∀ i ∈ T, L T i a' ≠ 0 := fun T hT i hi => by
    rw [apply_add_smul]
    exact h3 ⟨(T, i), hT, hi⟩
  -- the direction of the ray
  obtain ⟨w, hw⟩ := Dual.exists_forall_ne_zero_of_forall_exists
    (fun q : {q : Finset ι × ι × ι // #q.1 = d ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1 ∧ q.2.1 ≠ q.2.2} =>
      (L q.1.1 q.1.2.1 a' • L q.1.1 q.1.2.2 - L q.1.1 q.1.2.2 a' • L q.1.1 q.1.2.1).linear)
    fun ⟨⟨T, i, j⟩, hT, hi, hj, hij⟩ => by
      refine exists_linear_ne_zero (x := p i) (y := a') ?_
      simp only at hT hi hj hij
      have h5 := ha' T hT j hj
      simpa [hL.one T hT i hi, hL.zero T hT j hj i hi hij.symm, mul_comm (L T i a')] using h5
  have h5 := two_mul_card_le_of_generic hd hp hL ha' (w := w) fun T hT i hi j hj hij h => by
    refine hw ⟨(T, i, j), hT, hi, hj, hij⟩ ?_
    simp [h]
  rw [Nat.card_eq_fintype_card]
  refine le_trans (Nat.mul_le_mul_left 2 ?_) h5
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro T ⟨hT, t, c, hc, hc1, h6⟩
  have hT' := hcard T hT
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ T, hT, fun i hi => ?_⟩)
  rw [apply_add_smul]
  refine h4 (T, i) (h2 (T, i) hT ?_)
  have h7 : projectedCoord (f T) (κ T i) v (a + t • v) = c i := by
    rw [h6, apply_sum_smul _ hc1, sum_eq_single_of_mem i hi fun j hj hji => by
      rw [projectedCoord_apply_point (hf0 T hT' j hj), hκ0 T hT' i hi j hj hji.symm, mul_zero],
      projectedCoord_apply_point (hf0 T hT' i hi), hκ1 T hT' i hi, mul_one]
  rw [apply_add_smul, linear_projectedCoord_apply_self (hfv T hT), mul_zero, add_zero] at h7
  rw [h7]
  exact hc i hi

/-- **The Lovász lemma.** Let `n` points of `ℝ^d`, `d ≥ 2`, be in general position, and let the line
`{a + t v}` not be parallel to any halving facet. Then the line meets the relative interiors of at
most `C(n, d - 1) / 2` halving facets. -/
theorem two_mul_ncard_halvingFacets_intrinsicInterior_le (hd : 2 ≤ d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (a : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ T ∈ halvingFacets p, v ∉ vectorSpan ℝ (p '' T)) :
    2 * {T ∈ halvingFacets p |
      ∃ t : ℝ, a + t • v ∈ intrinsicInterior ℝ (convexHull ℝ (p '' T))}.ncard ≤
        (Nat.card ι).choose (d - 1) := by
  classical
  refine (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))).trans
    (two_mul_ncard_halvingFacets_line_le hd hp a hv)
  rintro T ⟨hT, t, h⟩
  have hT' : #T = d := hT.1.trans finrank_euclideanSpace_fin
  have h1 : p '' T = Set.range fun i : T => p i := by
    ext x
    simp
  rw [h1, (hp T (by omega)).mem_intrinsicInterior_convexHull_iff] at h
  obtain ⟨c, hc, hc1, h2⟩ := h
  rw [affineCombination_eq_linear_combination _ _ _ hc1] at h2
  refine ⟨hT, t, fun i => if hi : i ∈ T then c ⟨i, hi⟩ else 0, fun i hi => ?_, ?_, ?_⟩
  · simpa [hi] using hc ⟨i, hi⟩
  · rw [← sum_coe_sort T]
    simpa using hc1
  · rw [← h2, ← sum_coe_sort T]
    simp

/-- In dimension zero there are no halving facets, and `n` points of the line have at most one. -/
theorem ncard_halvingFacets_le_one (hd : d ≤ 1) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) : (halvingFacets p).ncard ≤ 1 := by
  classical
  rcases (halvingFacets p).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · simp [h]
  have h0 : d = 1 := by
    refine le_antisymm hd (Nat.pos_of_ne_zero fun h0 => ?_)
    subst h0
    obtain ⟨-, f, hf, -⟩ := hT
    exact hf (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
  obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets hp hT
  have h1 := ncard_pos_sub_ncard_neg_halvingFacets (T := ∅) (h := AffineMap.const ℝ _ (1 : ℝ)) hp
    (by simp [h0]) ⟨k + d, by omega⟩ (by simp) (by simp)
  have h2 : {i | insert i ∅ ∈ halvingFacets p}.ncard = 1 := by
    simp only [AffineMap.const_apply, zero_lt_one, and_true, one_pos.not_gt, and_false,
      Set.ofPred_false, Set.ncard_empty] at h1
    split_ifs at h1 <;> omega
  refine (Set.ncard_le_ncard (t := (fun i => insert i ∅) '' {i | insert i ∅ ∈ halvingFacets p})
    (fun S hS => ?_) (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans h2.le)
  have h3 : #S = 1 := (hS.1.trans finrank_euclideanSpace_fin).trans h0
  obtain ⟨i, rfl⟩ := card_eq_one.1 h3
  exact ⟨i, by simpa using hS, by simp⟩

/-- **The Lovász lemma in all dimensions.** Let `n` points of `ℝ^d` be in general position, and let
the line `{a + t v}` not be parallel to any halving facet. Then the line meets the relative
interiors of at most `C(n, d - 1)` halving facets. -/
theorem ncard_halvingFacets_intrinsicInterior_le {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (a : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ T ∈ halvingFacets p, v ∉ vectorSpan ℝ (p '' T)) :
    {T ∈ halvingFacets p |
      ∃ t : ℝ, a + t • v ∈ intrinsicInterior ℝ (convexHull ℝ (p '' T))}.ncard ≤
        (Nat.card ι).choose (d - 1) := by
  rcases le_or_gt 2 d with hd | hd
  · have := two_mul_ncard_halvingFacets_intrinsicInterior_le hd hp a hv
    omega
  · rw [show d - 1 = 0 by omega, Nat.choose_zero_right]
    exact (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)).trans
      (ncard_halvingFacets_le_one (by omega) hp)

end TopComb.KSets
