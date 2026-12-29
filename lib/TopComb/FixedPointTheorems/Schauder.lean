module

public import TopComb.FixedPointTheorems.InfiniteSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The fixed point theorems of Schauder and Tychonoff

Every continuous map from a nonempty compact convex set `X` to itself has a fixed point:

* `TopComb.exists_fixedPoint_of_isCompact_of_convex`: for a compact convex set in a locally convex
  Hausdorff space (Tychonoff's theorem);
* `TopComb.schauder_fixedPoint`: for a compact convex set in a normed space (Schauder's theorem).

Both are derived here from the fixed point theorem for the infinite-dimensional simplex
(`TopComb.exists_mem_infiniteSimplex_eq`), as proposed by D. Rizzolo and F. E. Su, *A fixed point
theorem for the infinite-dimensional simplex*, J. Math. Anal. Appl. 332 (2007), 1063–1070,
arXiv:math/0610707. The article uses a theorem of V. Klee: every infinite-dimensional compact convex
subset of a normed space is homeomorphic to the Hilbert cube, and so to the simplex. The proof here
uses Schauder projections: for a continuous seminorm `p` and `ε > 0` let `y₀, …, y_{n-1}` be points
of `X` such that every point of `X` has `p`-distance less than `ε` from one of them. The numbers
`max (ε - p (x - yᵢ)) 0`, divided by their sum, give a map `b` from `X` to the simplex, and the
convex combinations of the `yᵢ` give a map `a` from the simplex to `X` with `p (a (b x) - x) ≤ ε`.
If `t` is a fixed point of `b ∘ f ∘ a`, then `x = a t` satisfies `p (x - f x) ≤ ε`
(`TopComb.exists_seminorm_sub_apply_le`). By compactness `f` has a fixed point.
-/

@[expose] public section

open Finset Set Topology

namespace TopComb

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {X : Set E}

omit [ContinuousSMul ℝ E] in
/-- A finite net for a continuous seminorm on a nonempty compact set, as a sequence. -/
theorem exists_seminorm_net (hX : IsCompact X) (hne : X.Nonempty) {p : Seminorm ℝ E}
    (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (y : ℕ → E), (∀ i, y i ∈ X) ∧ ∀ x ∈ X, ∃ i < n, p (x - y i) < ε := by
  obtain ⟨t, ht, hcover⟩ := hX.elim_nhds_subcover (fun c => {x | p (x - c) < ε}) fun c _ =>
    (isOpen_lt (hp.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simpa using hε)
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨#t, fun i => if h : i < #t then t.equivFin.symm ⟨i, h⟩ else x₀, fun i => ?_,
    fun x hx => ?_⟩
  · dsimp only
    split_ifs
    · exact ht _ (Finset.coe_mem _)
    · exact hx₀
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover hx)
    refine ⟨t.equivFin ⟨c, hc⟩, (t.equivFin ⟨c, hc⟩).2, ?_⟩
    simpa using hxc

/-- **Approximate fixed points**: for a continuous seminorm `p` and `ε > 0` a continuous map `f`
from a nonempty compact convex set to itself has a point `x` with `p (x - f x) ≤ ε`. The proof
applies the fixed point theorem for the infinite-dimensional simplex. -/
theorem exists_seminorm_sub_apply_le (hX : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {f : E → E} (hf : ContinuousOn f X) (hmaps : MapsTo f X X) {p : Seminorm ℝ E}
    (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ X, p (x - f x) ≤ ε := by
  obtain ⟨n, y, hy, hnet⟩ := exists_seminorm_net hX hne hp hε
  let w (i : ℕ) (x : E) : ℝ := max (ε - p (x - y i)) 0
  let S (x : E) : ℝ := ∑ i ∈ range n, w i x
  have hw (i : ℕ) : Continuous (w i) :=
    (continuous_const.sub (hp.comp (continuous_id.sub continuous_const))).max continuous_const
  have hw0 (i : ℕ) (x : E) : 0 ≤ w i x := le_max_right _ _
  have hS (x : E) (hx : x ∈ X) : 0 < S x := by
    obtain ⟨i, hi, hix⟩ := hnet x hx
    exact sum_pos' (fun j _ => hw0 j x)
      ⟨i, Finset.mem_range.2 hi, lt_max_of_lt_left (sub_pos.2 hix)⟩
  -- the map from `X` to the simplex
  let b (x : E) : ℕ → ℝ := fun i => if i < n then w i x / S x else 0
  have hb : ContinuousOn b X := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases hi : i < n
    · simp only [b, ite_eq_left hi]
      exact (hw i).continuousOn.div (continuous_finsetSum _ fun j _ => hw j).continuousOn
        fun x hx => (hS x hx).ne'
    · simp only [b, ite_eq_right hi]
      exact continuousOn_const
  have hb0 (x : E) (hx : x ∈ X) (i : ℕ) : 0 ≤ b x i := by
    simp only [b]
    split_ifs
    · exact div_nonneg (hw0 i x) (hS x hx).le
    · exact le_rfl
  have hb1 (x : E) (hx : x ∈ X) : ∑ i ∈ range n, b x i = 1 := by
    have h : ∑ i ∈ range n, b x i = ∑ i ∈ range n, w i x / S x :=
      sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
    rw [h, ← sum_div]
    exact div_self (hS x hx).ne'
  have hbmem (x : E) (hx : x ∈ X) : b x ∈ infiniteSimplex := by
    refine mem_infiniteSimplex_iff_forall.2 ⟨hb0 x hx, fun m => ?_⟩
    rw [← hb1 x hx, ← sum_filter_add_sum_filter_not (range m) (· < n),
      sum_eq_zero (s := (range m).filter (¬ · < n)) fun i hi =>
        ite_eq_right (Finset.mem_filter.1 hi).2, add_zero]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun i _ _ => hb0 x hx i
  -- the map from the simplex to `X`
  let a (t : ℕ → ℝ) : E := ∑ i ∈ range n, t i • y i + (1 - ∑ i ∈ range n, t i) • y 0
  have ha : Continuous a :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).add
      ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).smul
        continuous_const)
  have hamem (t : ℕ → ℝ) (ht : t ∈ infiniteSimplex) : a t ∈ X := by
    obtain ⟨h0, h1⟩ := mem_infiniteSimplex_iff_forall.1 ht
    have h := hconv.sum_mem (t := range (n + 1))
      (w := fun i => if i < n then t i else 1 - ∑ j ∈ range n, t j)
      (z := fun i => if i < n then y i else y 0)
      (fun i _ => by
        split_ifs
        · exact h0 i
        · linarith [h1 n])
      (by
        rw [sum_range_succ, sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)]
        simp)
      (fun i _ => by
        split_ifs
        · exact hy i
        · exact hy 0)
    rw [sum_range_succ, sum_congr rfl fun i hi => by
      rw [ite_eq_left (Finset.mem_range.1 hi), ite_eq_left (Finset.mem_range.1 hi)]] at h
    simpa [a] using h
  -- the composite is the Schauder projection
  have hab (x : E) (hx : x ∈ X) : p (a (b x) - x) ≤ ε := by
    have h1 : a (b x) - x = ∑ i ∈ range n, b x i • (y i - x) := by
      simp only [a, smul_sub, sum_sub_distrib, ← sum_smul, hb1 x hx, sub_self, zero_smul, add_zero,
        one_smul]
    rw [h1]
    calc p (∑ i ∈ range n, b x i • (y i - x)) ≤ ∑ i ∈ range n, p (b x i • (y i - x)) :=
          Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ ≤ ∑ i ∈ range n, b x i * ε := by
          refine sum_le_sum fun i hi => ?_
          rw [map_smul_eq_mul, Real.norm_of_nonneg (hb0 x hx i)]
          by_cases h : p (y i - x) ≤ ε
          · exact mul_le_mul_of_nonneg_left h (hb0 x hx i)
          · have h2 : w i x = 0 := max_eq_right (by
              rw [map_sub_rev]
              linarith)
            simp [b, h2]
      _ = ε := by rw [← sum_mul, hb1 x hx, one_mul]
  obtain ⟨t, ht, hfix⟩ := exists_mem_infiniteSimplex_eq (f := fun t => b (f (a t)))
    (hb.comp (hf.comp ha.continuousOn fun t ht => hamem t ht) fun t ht => hmaps (hamem t ht))
    (fun t ht => hbmem _ (hmaps (hamem t ht)))
  refine ⟨a t, hamem t ht, ?_⟩
  have h := hab (f (a t)) (hmaps (hamem t ht))
  rwa [hfix] at h

/-- **Tychonoff's fixed point theorem**: a continuous map from a nonempty compact convex subset of a
locally convex Hausdorff space to itself has a fixed point. It is derived here from the theorem of
D. Rizzolo and F. E. Su on the infinite-dimensional simplex (arXiv:math/0610707). -/
theorem exists_fixedPoint_of_isCompact_of_convex [LocallyConvexSpace ℝ E] [T2Space E]
    (hX : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty) {f : E → E} (hf : ContinuousOn f X)
    (hmaps : MapsTo f X X) : ∃ x ∈ X, f x = x := by
  let C (p : {p : Seminorm ℝ E // Continuous p}) : Set E :=
    X ∩ (fun x => p.1 (x - f x)) ⁻¹' Iic 1
  have hC (p : {p : Seminorm ℝ E // Continuous p}) : IsClosed (C p) :=
    (p.2.comp_continuousOn (continuousOn_id.sub hf)).preimage_isClosed_of_isClosed hX.isClosed
      isClosed_Iic
  have : Nonempty {p : Seminorm ℝ E // Continuous p} := ⟨⟨0, continuous_const⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun p q => ⟨⟨p.1 ⊔ q.1, p.2.sup q.2⟩,
      fun x hx => ⟨hx.1, (le_max_left _ _).trans hx.2⟩,
      fun x hx => ⟨hx.1, (le_max_right _ _).trans hx.2⟩⟩)
    (fun p => by
      obtain ⟨x, hx, h⟩ := exists_seminorm_sub_apply_le hX hconv hne hf hmaps p.2 one_pos
      exact ⟨x, hx, h⟩)
    (fun p => hX.of_isClosed_subset (hC p) inter_subset_left) hC
  rw [mem_iInter] at hx
  refine ⟨x, (hx ⟨0, continuous_const⟩).1, ?_⟩
  by_contra hfx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 (Ne.symm hfx))
  have hc : 0 < |g (x - f x)| := abs_pos.2 hg
  have h := (hx ⟨(normSeminorm ℝ ℝ).comp ((2 / |g (x - f x)|) • g).toLinearMap,
    ((2 / |g (x - f x)|) • g).continuous.norm⟩).2
  have h2 : ‖2 / |g (x - f x)| * g (x - f x)‖ ≤ 1 := h
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_abs, abs_two, div_mul_cancel₀ _ hc.ne'] at h2
  norm_num at h2

end LocallyConvex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Schauder's fixed point theorem** (Section 5 of D. Rizzolo and F. E. Su, arXiv:math/0610707): a
continuous map from a nonempty compact convex subset of a normed space to itself has a fixed point.
It is derived here from the theorem on the infinite-dimensional simplex. -/
theorem schauder_fixedPoint {X : Set E} (hX : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {f : X → X} (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let g (x : E) : E := if hx : x ∈ X then f ⟨x, hx⟩ else 0
  have hg (x : X) : g x = f x := dite_eq_left x.2
  obtain ⟨x, hx, h⟩ := exists_fixedPoint_of_isCompact_of_convex hX hconv hne (f := g)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hf).congr fun x => (hg x).symm))
    (fun x hx => by rw [hg ⟨x, hx⟩]; exact (f _).2)
  exact ⟨⟨x, hx⟩, Subtype.ext ((hg ⟨x, hx⟩).symm.trans h)⟩

end Normed

end TopComb
