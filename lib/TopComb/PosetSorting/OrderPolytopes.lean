module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Instances.Real.Lemmas
public import TopComb.PosetSorting.LinearExtensions
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic

/-!
# Order polytopes

The order polytope of an ordering `r` of a finite set `X` consists of the functions `x : X → [0, 1]`
that are monotone for `r`.

* `TopComb.PosetSorting.extremePoints_orderPolytope`: the vertices of the order polytope are the
  characteristic vectors of the up-sets.
* `TopComb.PosetSorting.orderPolytope_eq_convexHull`: the order polytope is the convex hull of these
  vectors.
* `TopComb.PosetSorting.orderPolytope_addPair`: the information that `a` precedes `b` cuts the order
  polytope with the half-space `x a ≤ x b`.
* `TopComb.PosetSorting.orderPolytope_eq_biUnion`: the order polytope of a partial ordering is the
  union of the order polytopes of its linear extensions.
* `TopComb.PosetSorting.convexHull_range_chainVertex`, `affineIndependent_chainVertex`: the order
  polytope of a linear ordering of `n` elements is a simplex with `n + 1` vertices.

For the vertices, let `x` be a point of the order polytope. The functions `t²` and `2t - t²` are
monotone on `[0, 1]`, and so `x²` and `2x - x²` belong to the order polytope. Their midpoint is `x`.
If `x` is an extreme point, then `x² = x`, and all coordinates of `x` are `0` or `1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*} {r s : X → X → Prop} {a b : X}

/-- The order polytope of the ordering `r`: the points `x ∈ [0, 1]^X` with `x a ≤ x b` whenever
`r a b`. -/
def orderPolytope (r : X → X → Prop) : Set (X → ℝ) :=
  {x | (∀ a, x a ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ a b, r a b → x a ≤ x b}

/-- An up-set of the ordering `r` contains with `a` all `b` such that `r a b`. -/
def IsUpSet (r : X → X → Prop) (U : Set X) : Prop := ∀ a b, a ∈ U → r a b → b ∈ U

theorem convex_orderPolytope (r : X → X → Prop) : Convex ℝ (orderPolytope r) := by
  intro x hx y hy c d hc hd hcd
  refine ⟨fun a => (convex_Icc (0 : ℝ) 1) (hx.1 a) (hy.1 a) hc hd hcd, fun a b h => ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 a b h) hc)
    (mul_le_mul_of_nonneg_left (hy.2 a b h) hd)

theorem isClosed_orderPolytope (r : X → X → Prop) : IsClosed (orderPolytope r) := by
  have h : orderPolytope r = (⋂ a, {x | x a ∈ Set.Icc (0 : ℝ) 1}) ∩
      ⋂ a, ⋂ b, ⋂ _ : r a b, {x | x a ≤ x b} := by
    ext x
    simp [orderPolytope]
  rw [h]
  exact (isClosed_iInter fun a => isClosed_Icc.preimage (continuous_apply a)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) (continuous_apply b))

theorem orderPolytope_subset_Icc (r : X → X → Prop) :
    orderPolytope r ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := fun _ hx a _ => hx.1 a

theorem isCompact_orderPolytope (r : X → X → Prop) : IsCompact (orderPolytope r) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_orderPolytope r)
    (orderPolytope_subset_Icc r)

/-- A larger ordering has a smaller order polytope. -/
theorem orderPolytope_anti (h : ∀ a b, r a b → s a b) : orderPolytope s ⊆ orderPolytope r :=
  fun _ hx => ⟨hx.1, fun a b hab => hx.2 a b (h a b hab)⟩

/-- The order polytope of the ordering in which different elements are not comparable is the
cube. -/
theorem orderPolytope_eq :
    orderPolytope (Eq : X → X → Prop) = Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
  refine (orderPolytope_subset_Icc _).antisymm fun x hx => ⟨fun a => hx a (Set.mem_univ a), ?_⟩
  rintro a _ rfl
  exact le_rfl

/-- The order polytope of `r + (a, b)` is the part of the order polytope of `r` in the half-space
`x a ≤ x b`. -/
theorem orderPolytope_addPair [IsPreorder X r] (a b : X) :
    orderPolytope (addPair r a b) = {x ∈ orderPolytope r | x a ≤ x b} := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨hx.1, fun c d h => hx.2 c d (Or.inl h)⟩, hx.2 a b addPair_self⟩
  · rintro ⟨hx, hab⟩
    refine ⟨hx.1, ?_⟩
    rintro c d (h | ⟨h1, h2⟩)
    · exact hx.2 c d h
    · exact (hx.2 c a h1).trans (hab.trans (hx.2 b d h2))

/-! ### Vertices -/

/-- The characteristic vectors in the order polytope are those of the up-sets. -/
theorem indicator_mem_orderPolytope {U : Set X} :
    U.indicator (1 : X → ℝ) ∈ orderPolytope r ↔ IsUpSet r U := by
  classical
  constructor
  · intro h a b ha hab
    have h1 := h.2 a b hab
    by_contra hb
    rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Pi.one_apply] at h1
    exact absurd h1 (by norm_num)
  · refine fun h => ⟨fun a => ?_, fun a b hab => ?_⟩
    · by_cases ha : a ∈ U <;> simp [ha]
    · by_cases ha : a ∈ U
      · simp [ha, h a b ha hab]
      · rw [Set.indicator_of_notMem ha]
        by_cases hb : b ∈ U <;> simp [hb]

/-- The vertices of an order polytope have the coordinates `0` and `1`. -/
theorem eq_zero_or_one_of_mem_extremePoints {x : X → ℝ}
    (hx : x ∈ (orderPolytope r).extremePoints ℝ) (a : X) : x a = 0 ∨ x a = 1 := by
  have h1 : (fun a => x a ^ 2) ∈ orderPolytope r := by
    refine ⟨fun a => ⟨sq_nonneg _, pow_le_one₀ (hx.1.1 a).1 (hx.1.1 a).2⟩, fun a b h => ?_⟩
    exact pow_le_pow_left₀ (hx.1.1 a).1 (hx.1.2 a b h) 2
  have h2 : (fun a => 2 * x a - x a ^ 2) ∈ orderPolytope r := by
    refine ⟨fun a => ?_, fun a b h => ?_⟩
    · obtain ⟨h3, h4⟩ := hx.1.1 a
      constructor <;> nlinarith
    · have h3 := hx.1.2 a b h
      have h4 := (hx.1.1 a).2
      have h5 := (hx.1.1 b).2
      simp only
      nlinarith
  have h3 : x ∈ openSegment ℝ (fun a => x a ^ 2) fun a => 2 * x a - x a ^ 2 := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : x a ^ 2 = x a := congrFun (hx.2 h1 h2 h3) a
  have h5 : x a * (x a - 1) = 0 := by linarith
  exact (mul_eq_zero.1 h5).imp id sub_eq_zero.1

/-- **The vertices of the order polytope** are the characteristic vectors of the up-sets. -/
theorem extremePoints_orderPolytope (r : X → X → Prop) :
    (orderPolytope r).extremePoints ℝ =
      (fun U : Set X => U.indicator (1 : X → ℝ)) '' {U | IsUpSet r U} := by
  ext x
  constructor
  · intro hx
    have h : x = {a | x a = 1}.indicator (1 : X → ℝ) := by
      ext a
      rcases eq_zero_or_one_of_mem_extremePoints hx a with h1 | h1 <;>
        simp [Set.indicator, h1]
    refine ⟨{a | x a = 1}, ?_, h.symm⟩
    rw [Set.mem_ofPred_eq, ← indicator_mem_orderPolytope, ← h]
    exact hx.1
  · rintro ⟨U, hU, rfl⟩
    refine ⟨indicator_mem_orderPolytope.2 hU, ?_⟩
    rintro y hy z hz ⟨c, d, hc, hd, hcd, h⟩
    ext a
    change y a = U.indicator (1 : X → ℝ) a
    have h1 : c * y a + d * z a = U.indicator (1 : X → ℝ) a := congrFun h a
    obtain ⟨h2, h3⟩ := hy.1 a
    obtain ⟨h4, h5⟩ := hz.1 a
    have h6 := mul_nonneg hc.le h2
    have h7 := mul_nonneg hd.le h4
    have h8 := mul_nonneg hc.le (sub_nonneg.2 h3)
    have h9 := mul_nonneg hd.le (sub_nonneg.2 h5)
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha, Pi.one_apply] at h1 ⊢
      have : c * (1 - y a) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hc.ne']
    · rw [Set.indicator_of_notMem ha] at h1 ⊢
      have : c * y a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hc.ne'

/-- The order polytope is the convex hull of the characteristic vectors of the up-sets. -/
theorem orderPolytope_eq_convexHull [Finite X] (r : X → X → Prop) :
    orderPolytope r =
      convexHull ℝ ((fun U : Set X => U.indicator (1 : X → ℝ)) '' {U | IsUpSet r U}) := by
  have h := closure_convexHull_extremePoints (isCompact_orderPolytope r) (convex_orderPolytope r)
  rw [extremePoints_orderPolytope, ((Set.toFinite _).isClosed_convexHull ℝ).closure_eq] at h
  exact h.symm

/-! ### The subdivision into simplices -/

section Subdivision

/-- Two different linear orderings `s` and `r` put some elements `a ≠ b` in different orders, and
then the order polytopes meet in the hyperplane `x a = x b`. -/
theorem exists_inter_subset [IsLinearOrder X r] [IsLinearOrder X s] (h : r ≠ s) :
    ∃ a b, a ≠ b ∧ orderPolytope r ∩ orderPolytope s ⊆ {x | x a = x b} := by
  have h1 : ∃ a b, r a b ∧ ¬ s a b := by
    by_contra! h1
    exact h (eq_of_forall_imp h1).symm
  obtain ⟨a, b, h1, h2⟩ := h1
  refine ⟨a, b, fun h3 => h2 (h3 ▸ refl_of s a), fun x hx => ?_⟩
  exact le_antisymm (hx.1.2 a b h1) (hx.2.2 b a ((total_of s a b).resolve_left h2))

variable [Fintype X]

/-- **The order polytope is the union of the order polytopes of the linear extensions.** The point
`x` belongs to the polytope of the ordering by the values of `x`, in which equal values are ordered
by any linear extension. -/
theorem orderPolytope_eq_biUnion (r : X → X → Prop) [IsPartialOrder X r] :
    orderPolytope r = ⋃ s ∈ linearExtensions r, orderPolytope s := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun s hs =>
    orderPolytope_anti (mem_linearExtensions.1 hs).2)
  obtain ⟨t, ht⟩ := linearExtensions_nonempty r
  obtain ⟨h1, h2⟩ := mem_linearExtensions.1 ht
  refine Set.mem_iUnion₂.2 ⟨fun a b => x a < x b ∨ x a = x b ∧ t a b, ?_, hx.1, ?_⟩
  · refine mem_linearExtensions.2 ⟨?_, fun a b h => ?_⟩
    · refine { refl := fun a => Or.inr ⟨rfl, refl_of t a⟩,
               trans := ?_, antisymm := ?_, total := ?_ }
      · rintro a b c (h3 | ⟨h3, h4⟩) (h5 | ⟨h5, h6⟩)
        · exact Or.inl (h3.trans h5)
        · exact Or.inl (h5 ▸ h3)
        · exact Or.inl (h3 ▸ h5)
        · exact Or.inr ⟨h3.trans h5, trans_of t h4 h6⟩
      · rintro a b (h3 | ⟨h3, h4⟩) (h5 | ⟨h5, h6⟩)
        · exact absurd h5 h3.le.not_gt
        · exact absurd h5.symm h3.ne
        · exact absurd h3.symm h5.ne
        · exact antisymm_of t h4 h6
      · intro a b
        rcases lt_trichotomy (x a) (x b) with h3 | h3 | h3
        · exact Or.inl (Or.inl h3)
        · exact (total_of t a b).imp (fun h => Or.inr ⟨h3, h⟩) fun h => Or.inr ⟨h3.symm, h⟩
        · exact Or.inr (Or.inl h3)
    · exact (hx.2 a b h).lt_or_eq.imp id fun h3 => ⟨h3, h2 a b h⟩
  · rintro a b (h | ⟨h, -⟩)
    exacts [h.le, h.le]

variable {n : ℕ}

omit [Fintype X] in
/-- The characteristic vector of the elements whose position in the linear ordering given by `e` is
more than `k`, where `0 ≤ k ≤ n`. -/
def chainVertex (e : X ≃ Fin n) (k : Fin (n + 1)) : X → ℝ :=
  fun a => if k ≤ (e a).castSucc then 1 else 0

omit [Fintype X] in
/-- The up-sets of a linear ordering of `n` elements are the `n + 1` final segments. -/
theorem range_chainVertex (e : X ≃ Fin n) :
    Set.range (chainVertex e) =
      (fun U : Set X => U.indicator (1 : X → ℝ)) '' {U | IsUpSet (ofEquiv e) U} := by
  classical
  have h (k : Fin (n + 1)) : chainVertex e k = {a | k ≤ (e a).castSucc}.indicator 1 := by
    ext a
    simp [chainVertex, Set.indicator]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨_, fun a b ha hab => ?_, (h k).symm⟩
    exact le_trans (α := Fin (n + 1)) ha (Fin.castSucc_le_castSucc_iff.2 hab)
  · rintro ⟨U, hU, rfl⟩
    have := Finite.of_equiv _ e.symm
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine ⟨Fin.last n, ?_⟩
      ext a
      simp [chainVertex, Fin.last_le_iff, Fin.castSucc_ne_last]
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image U e U.toFinite hne
      refine ⟨(e a).castSucc, ?_⟩
      rw [h]
      congr 1
      ext b
      rw [Set.mem_ofPred_eq, Fin.castSucc_le_castSucc_iff]
      exact ⟨fun hb => hU a b ha hb, fun hb => hmin b hb⟩

omit [Fintype X] in
/-- The `n + 1` vertices of the order polytope of a linear ordering are affinely independent. -/
theorem affineIndependent_chainVertex (e : X ≃ Fin n) : AffineIndependent ℝ (chainVertex e) := by
  classical
  refine affineIndependent_iff.2 fun s w h0 h1 => ?_
  have h2 (m : Fin (n + 1)) : ∑ k ∈ s with k ≤ m, w k = 0 := by
    induction m using Fin.lastCases with
    | last => simpa [Fin.le_last] using h0
    | cast j =>
      have h3 := congrFun h1 (e.symm j)
      rw [Finset.sum_apply, Pi.zero_apply] at h3
      rw [sum_filter]
      refine Eq.trans (sum_congr rfl fun k _ => ?_) h3
      simp [chainVertex]
  intro m
  induction m using WellFoundedLT.induction with
  | _ m ih =>
    intro hm
    rw [← h2 m]
    refine (sum_eq_single_of_mem (s := {k ∈ s | k ≤ m}) (f := w) m
      (mem_filter.2 ⟨hm, le_rfl⟩) fun k hk hkm => ?_).symm
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    exact ih k (lt_of_le_of_ne hk2 hkm) hk1

omit [Fintype X] in
/-- The order polytope of a linear ordering of `n` elements is the convex hull of `n + 1` affinely
independent points. -/
theorem convexHull_range_chainVertex (e : X ≃ Fin n) :
    convexHull ℝ (Set.range (chainVertex e)) = orderPolytope (ofEquiv e) := by
  have := Finite.of_equiv _ e.symm
  rw [range_chainVertex, orderPolytope_eq_convexHull]

end Subdivision

end TopComb.PosetSorting
