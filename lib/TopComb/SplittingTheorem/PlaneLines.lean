module

public import TopComb.SplittingTheorem.Parallel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parallel lines and pairs of parallel lines in the plane

Two lines `γ` and `σ` in a metric space are parallel in the sense of `ParallelLines` if and only if
the union of their images is isometric to the union of two parallel lines in the Euclidean plane, by
an isometry that takes each line to one of the two lines (`parallelLines_iff_plane`). This is
Definition 10.5.3 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Module

namespace TopComb.SplittingTheorem

variable {X : Type*} [MetricSpace X] {γ σ : ℝ → X}

/-- An isometric embedding of `ℝ` into a Euclidean space is a line. -/
private theorem exists_eq_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℝ → E} (hF : Isometry F) : ∃ u : E, ‖u‖ = 1 ∧ ∀ s, F s = F 0 + s • u := by
  have h (s : ℝ) : F s = F 0 + s • (F 1 - F 0) := by
    have h1 := congrFun (hF.coe_affineIsometryOfStrictConvexSpace) (AffineMap.lineMap (0 : ℝ) 1 s)
    have h2 := (hF.affineIsometryOfStrictConvexSpace).toAffineMap.apply_lineMap 0 1 s
    simp only [AffineIsometry.coe_toAffineMap, Isometry.coe_affineIsometryOfStrictConvexSpace] at h2
    have e : AffineMap.lineMap (0 : ℝ) 1 s = s := by simp [AffineMap.lineMap_apply]
    rw [e] at h2
    rw [h2, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  refine ⟨F 1 - F 0, ?_, h⟩
  rw [← dist_eq_norm, hF.dist_eq]
  simp

/-- **Parallel lines** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 10.5.3): two lines `γ` and `σ` are parallel if and only if there are two parallel lines
`L` and `M` in the Euclidean plane and an isometry from the union of the two lines to `L ∪ M` that
takes `γ` to `L` and `σ` to `M`. -/
theorem parallelLines_iff_plane : ParallelLines γ σ ↔ Isometry γ ∧ Isometry σ ∧
    ∃ (L M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (f : X → EuclideanSpace ℝ (Fin 2)),
      finrank ℝ L.direction = 1 ∧ L.Parallel M ∧
      (∀ x ∈ range γ ∪ range σ, ∀ y ∈ range γ ∪ range σ, dist (f x) (f y) = dist x y) ∧
      f '' range γ = L ∧ f '' range σ = M := by
  constructor
  · rintro ⟨hγ, hσ, ε, a, c, hε, hc, h⟩
    refine ⟨hγ, hσ, ?_⟩
    classical
    have hdist (s r s' r' : ℝ) : dist !₂[s, r] !₂[s', r'] ^ 2 = (s - s') ^ 2 + (r - r') ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [Real.dist_eq, sq_abs]
    -- The isometry of the union.
    have hex : ∃ f : X → EuclideanSpace ℝ (Fin 2), (∀ s, f (γ s) = !₂[s, 0]) ∧
        ∀ t, f (σ t) = !₂[ε * t + a, √c] := by
      refine ⟨fun x => if h : x ∈ range γ then !₂[h.choose, 0] else
        if h : x ∈ range σ then !₂[ε * h.choose + a, √c] else 0, fun s => ?_, fun t => ?_⟩
      · have hs : γ s ∈ range γ := ⟨s, rfl⟩
        simp only [hs, dite_true]
        rw [hγ.injective hs.choose_spec]
      · by_cases ht : σ t ∈ range γ
        · simp only [ht, dite_true]
          have h1 := h ht.choose t
          rw [ht.choose_spec, dist_self] at h1
          have h2 := sq_nonneg (ht.choose - (ε * t + a))
          have h3 : c = 0 := by linarith
          have h4 : ht.choose - (ε * t + a) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
          rw [h3, Real.sqrt_zero, sub_eq_zero.1 h4]
        · have ht' : σ t ∈ range σ := ⟨t, rfl⟩
          simp only [ht, ht', dite_true, dite_false]
          rw [hσ.injective ht'.choose_spec]
    obtain ⟨f, hf1, hf2⟩ := hex
    set e : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have he : e ≠ 0 := fun h => by simpa [e] using congrArg (fun v => v.ofLp 0) h
    have hmem (r t : ℝ) : !₂[t, r] ∈ AffineSubspace.mk' !₂[0, r] (ℝ ∙ e) := by
      rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
      refine ⟨t, ?_⟩
      ext i
      fin_cases i <;> simp [e]
    have hmem' (r : ℝ) (v) (hv : v ∈ AffineSubspace.mk' !₂[0, r] (ℝ ∙ e)) : ∃ t, v = !₂[t, r] := by
      rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hv
      obtain ⟨t, ht⟩ := hv
      refine ⟨t, ?_⟩
      rw [vsub_eq_sub, eq_sub_iff_add_eq] at ht
      rw [← ht]
      ext i
      fin_cases i <;> simp [e]
    refine ⟨AffineSubspace.mk' !₂[0, 0] (ℝ ∙ e), AffineSubspace.mk' !₂[0, √c] (ℝ ∙ e), f, ?_, ?_,
      ?_,
      ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton he]
    · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
      refine ⟨by simp only [AffineSubspace.direction_mk'], iff_of_false ?_ ?_⟩ <;>
        exact (AffineSubspace.nonempty_iff_ne_bot _).1 (AffineSubspace.mk'_nonempty _ _)
    · have h1 (s s' : ℝ) : dist (f (γ s)) (f (γ s')) = dist (γ s) (γ s') :=
        (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
          rw [hf1, hf1, hdist, hγ.dist_eq, Real.dist_eq, sq_abs]
          ring)
      have h2 (s t : ℝ) : dist (f (γ s)) (f (σ t)) = dist (γ s) (σ t) :=
        (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
          rw [hf1, hf2, hdist, h, zero_sub, neg_sq, Real.sq_sqrt hc])
      have h3 (t t' : ℝ) : dist (f (σ t)) (f (σ t')) = dist (σ t) (σ t') :=
        (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
          rw [hf2, hf2, hdist, hσ.dist_eq, Real.dist_eq, sq_abs]
          have : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
          linear_combination (t - t') ^ 2 * this)
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact h1 s t
      · exact h2 s t
      · rw [dist_comm, h2, dist_comm]
      · exact h3 s t
    · ext v
      simp only [mem_image, mem_range, exists_exists_eq_and, hf1, SetLike.mem_coe]
      exact ⟨fun ⟨s, hs⟩ => hs ▸ hmem 0 s, fun hv => (hmem' 0 v hv).imp fun _ => Eq.symm⟩
    · ext v
      simp only [mem_image, mem_range, exists_exists_eq_and, hf2, SetLike.mem_coe]
      refine ⟨fun ⟨s, hs⟩ => hs ▸ hmem _ _, fun hv => ?_⟩
      obtain ⟨t, rfl⟩ := hmem' _ v hv
      refine ⟨ε * (t - a), ?_⟩
      have : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      rw [← mul_assoc, this, one_mul, sub_add_cancel]
  · rintro ⟨hγ, hσ, L, M, f, hL, hLM, hf, hfγ, hfσ⟩
    refine ⟨hγ, hσ, ?_⟩
    have hF : Isometry fun s => f (γ s) := Isometry.of_dist_eq fun s t => by
      rw [hf _ (.inl ⟨s, rfl⟩) _ (.inl ⟨t, rfl⟩), hγ.dist_eq]
    have hG : Isometry fun s => f (σ s) := Isometry.of_dist_eq fun s t => by
      rw [hf _ (.inr ⟨s, rfl⟩) _ (.inr ⟨t, rfl⟩), hσ.dist_eq]
    obtain ⟨u, hu, hu'⟩ := exists_eq_add_smul hF
    obtain ⟨v, hv, hv'⟩ := exists_eq_add_smul hG
    -- The two directions are in the same subspace of dimension one.
    have huL : u ∈ L.direction := by
      have h1 (s : ℝ) : f (γ s) ∈ L := by
        rw [← SetLike.mem_coe, ← hfγ]
        exact ⟨_, ⟨s, rfl⟩, rfl⟩
      have := AffineSubspace.vsub_mem_direction (h1 1) (h1 0)
      rwa [hu' 1, vsub_eq_sub, one_smul, add_sub_cancel_left] at this
    have hvL : v ∈ L.direction := by
      have h1 (s : ℝ) : f (σ s) ∈ M := by
        rw [← SetLike.mem_coe, ← hfσ]
        exact ⟨_, ⟨s, rfl⟩, rfl⟩
      have := AffineSubspace.vsub_mem_direction (h1 1) (h1 0)
      rwa [hv' 1, vsub_eq_sub, one_smul, add_sub_cancel_left, ← hLM.direction_eq] at this
    have hu0 : (⟨u, huL⟩ : L.direction) ≠ 0 := fun h => by
      have : u = 0 := congrArg Subtype.val h
      rw [this, norm_zero] at hu
      exact zero_ne_one hu
    obtain ⟨ε, hε⟩ := exists_smul_eq_of_finrank_eq_one hL hu0 ⟨v, hvL⟩
    have hε' : ε • u = v := congrArg Subtype.val hε
    have hε1 : ε = 1 ∨ ε = -1 := by
      rw [← hε', norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
      exact eq_or_eq_neg_of_abs_eq hv
    set w := f (γ 0) - f (σ 0)
    refine ⟨ε, -inner ℝ w u, ‖w‖ ^ 2 - inner ℝ w u ^ 2, hε1, ?_, fun s t => ?_⟩
    · have := abs_real_inner_le_norm w u
      rw [hu, mul_one] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this
      linarith
    · rw [← hf _ (.inl ⟨s, rfl⟩) _ (.inr ⟨t, rfl⟩), hu' s, hv' t, ← hε', dist_eq_norm,
        show f (γ 0) + s • u - (f (σ 0) + t • ε • u) = w + (s - ε * t) • u by
          simp only [w]
          module,
        norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      ring

end TopComb.SplittingTheorem
