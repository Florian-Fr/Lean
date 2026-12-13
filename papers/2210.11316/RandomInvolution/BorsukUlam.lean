module

public import RandomInvolution.Cover
public import TopComb.Index.Conn
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Borsuk–Ulam for `Z̃(G)` and intersecting cliques

The deterministic halves of Theorem 3 and Corollary 5 of arXiv:2210.11316, as derived in §5 of
the paper. If `|Z̃(G)|` is `d`-connected:

* every map `|Z̃(G)| → ℝ^{d+1}` identifies some point `x` with `ι(x)`
  (`theorem_3_of_isNConnected`), by `TopComb.ConnectedCover.exists_eq_of_connectedBelow`;
* for every `f : V → ℝ^d` there are two nonempty, disjoint cliques of `G` with no edge between them
  whose images have intersecting convex hulls (`corollary_5_of_isNConnected`). The proof applies
  Theorem 3 to `x ↦ (∑ x(v⁺) − ∑ x(v⁻), ∑ x(v⁺) f(v) − ∑ x(v⁻) f(v))`, which is odd under `ι`.
-/

noncomputable section
open Finset TopComb TopologicalSpace

namespace RandomInvolution

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
/-- **Theorem 3 of arXiv:2210.11316**, deterministic half: if `|Z̃(G)|` is `d`-connected, every
map `|Z̃(G)| → ℝ^{d+1}` identifies some point `x` with `ι(x)`. -/
theorem theorem_3_of_isNConnected {d : ℕ} (h : IsNConnected d (Ztilde G))
    (f : C(Ztilde G, EuclideanSpace ℝ (Fin (d + 1)))) : ∃ x, f x = f (iota G x) :=
  ConnectedCover.exists_eq_of_connectedBelow (iota_involutive G)
    (connectedBelow_succ_iff_isNConnected.mpr h) f

omit [DecidableEq V] in
/-- **Corollary 5 of arXiv:2210.11316**, deterministic half: if `|Z̃(G)|` is `d`-connected, then
for every `f : V → ℝ^d` there are two nonempty, disjoint cliques `C₁`, `C₂` of `G` with no edge
between them such that the convex hulls of `f(C₁)` and `f(C₂)` intersect. -/
theorem corollary_5_of_isNConnected {d : ℕ} (h : IsNConnected d (Ztilde G))
    (f : V → EuclideanSpace ℝ (Fin d)) :
    ∃ C₁ C₂ : Finset V, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧
      G.IsClique (C₁ : Set V) ∧ G.IsClique (C₂ : Set V) ∧ (∀ v ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj v w) ∧
      (convexHull ℝ (f '' C₁) ∩ convexHull ℝ (f '' C₂)).Nonempty := by
  classical
  have hc (i : Signed.Label V) : Continuous fun x : Ztilde G => x.val i :=
    (continuous_apply i).comp continuous_subtype_val
  -- the test map `x ↦ (∑ x(v⁺) − ∑ x(v⁻), ∑ x(v⁺) f(v) − ∑ x(v⁻) f(v))`
  let c (x : Ztilde G) : Fin (d + 1) → ℝ :=
    Fin.cons (∑ v, (x.val (.inl v) - x.val (.inr v)))
      (fun j => ∑ v, (x.val (.inl v) - x.val (.inr v)) * f v j)
  have hcc : Continuous c := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c, Fin.cons_zero]
      exact continuous_finsetSum _ fun v _ => (hc _).sub (hc _)
    · simp only [c, Fin.cons_succ]
      exact continuous_finsetSum _ fun v _ => ((hc _).sub (hc _)).mul continuous_const
  let F : C(Ztilde G, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => WithLp.toLp 2 (c x), (PiLp.continuous_toLp 2 _).comp hcc⟩
  obtain ⟨x, hx⟩ := theorem_3_of_isNConnected G h F
  have hx' (i : Fin (d + 1)) : c x i = c (iota G x) i :=
    congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z i) hx
  -- the plus and minus parts have equal mass and equal weighted sums
  have hmass : ∑ v, x.val (.inl v) = ∑ v, x.val (.inr v) := by
    have h0 := hx' 0
    simp only [c, Fin.cons_zero, iota_inl, iota_inr, sum_sub_distrib] at h0
    linarith
  have htot : ∑ v, x.val (.inl v) + ∑ v, x.val (.inr v) = 1 := by
    rw [← Fintype.sum_sum_type]
    exact sum_eq_one x
  have hl : ∑ v, x.val (.inl v) = 1 / 2 := by linarith
  have hr : ∑ v, x.val (.inr v) = 1 / 2 := by linarith
  have hvec : ∑ v, x.val (.inl v) • f v = ∑ v, x.val (.inr v) • f v := by
    ext j
    have hj := hx' j.succ
    simp only [c, Fin.cons_succ, iota_inl, iota_inr] at hj
    have hj' : ∑ v, (x.val (.inl v) - x.val (.inr v)) * f v j = 0 := by
      have hneg : ∑ v, (x.val (.inr v) - x.val (.inl v)) * f v j =
          -∑ v, (x.val (.inl v) - x.val (.inr v)) * f v j := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun v _ => by ring
      linarith
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at hj'
    exact hj'
  let C₁ := univ.filter fun v => x.val (.inl v) ≠ 0
  let C₂ := univ.filter fun v => x.val (.inr v) ≠ 0
  have hne₁ : C₁.Nonempty := by
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hl.trans_ne (by norm_num))
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hne₂ : C₂.Nonempty := by
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hr.trans_ne (by norm_num))
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hsum₁ : ∑ v ∈ C₁, x.val (.inl v) = 1 / 2 := by
    rw [sum_filter_ne_zero]
    exact hl
  have hsum₂ : ∑ v ∈ C₂, x.val (.inr v) = 1 / 2 := by
    rw [sum_filter_ne_zero]
    exact hr
  have hw₁ : ∑ v ∈ C₁, x.val (.inl v) • f v = ∑ v, x.val (.inl v) • f v :=
    sum_filter_of_ne fun v _ hv => left_ne_zero_of_smul hv
  have hw₂ : ∑ v ∈ C₂, x.val (.inr v) • f v = ∑ v, x.val (.inr v) • f v :=
    sum_filter_of_ne fun v _ hv => left_ne_zero_of_smul hv
  refine ⟨C₁, C₂, hne₁, hne₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    rcases inl_eq_zero_or x v with h0 | h0
    · exact (mem_filter.mp hv).2 h0
    · exact (mem_filter.mp hv').2 h0
  · intro a ha b hb hab
    exact (rel_of_ne_zero x (mem_filter.mp ha).2 (mem_filter.mp hb).2).resolve_left hab
  · intro a ha b hb hab
    exact (rel_of_ne_zero x (mem_filter.mp ha).2 (mem_filter.mp hb).2).resolve_left hab
  · intro a ha b hb
    exact (rel_of_ne_zero x (mem_filter.mp ha).2 (mem_filter.mp hb).2).2
  · refine ⟨C₁.centerMass (fun v => x.val (.inl v)) f, ?_, ?_⟩
    · exact C₁.centerMass_mem_convexHull (fun v _ => nonneg x _) (by rw [hsum₁]; norm_num)
        fun v hv => Set.mem_image_of_mem f (mem_coe.mpr hv)
    · have he : C₁.centerMass (fun v => x.val (.inl v)) f =
          C₂.centerMass (fun v => x.val (.inr v)) f := by
        simp only [centerMass, hsum₁, hsum₂, hw₁, hw₂, hvec]
      rw [he]
      exact C₂.centerMass_mem_convexHull (fun v _ => nonneg x _) (by rw [hsum₂]; norm_num)
        fun v hv => Set.mem_image_of_mem f (mem_coe.mpr hv)

end RandomInvolution
