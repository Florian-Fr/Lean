module

public import TopComb.StiefelWhitney.CanonicalLine
public import TopComb.StiefelWhitney.Dual

/-!
# Two-regular maps

If a continuous map `f` from the sphere `S^k` to a finite dimensional space `W` takes antipodal
points to linearly independent vectors, then `dim W ≥ k + 2`
(`ProjectionBundle.finrank_ge_of_linearIndependent`). In particular a continuous map `f` from
`ℝ^d`, `d ≥ 1`, to `ℝ^N` with `f x`, `f y` linearly independent for `x ≠ y` exists only for
`N ≥ d + 1` (`ProjectionBundle.finrank_ge_of_twoRegular`). This is the case `k = 2` of the lower
bounds for `k`-regular maps; see P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*, Theorem 6.16 (1).

The proof is the one for general `k` in the simplest case. The map gives a fibrewise injective
linear map from `ℝ ⊕ σ` to `W` over `ℝP^k`, where `σ` is the canonical line bundle. The dual
Stiefel–Whitney class of `ℝ ⊕ σ` in degree `k` is `w₁(σ)^k ≠ 0`.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry

namespace TopComb.ProjectionBundle

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ}

/-- The operator `(t, v) ↦ t (f(s) + f(-s)) + ⟨s, v⟩ (f(s) - f(-s))`. -/
def twoPointOp (f : C(Sphere k, W)) :
    C(Sphere k, WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] W) where
  toFun s := (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (k + 1)))).smulRight
      (f s + f ((-1 : ℤˣ) • s)) +
    ((innerSL ℝ (sphereVec k s)).comp (WithLp.sndL 2 ℝ ℝ _)).smulRight (f s - f ((-1 : ℤˣ) • s))
  continuous_toFun := by
    refine continuous_clm_apply.2 fun v => ?_
    have h : Continuous fun s : Sphere k => (-1 : ℤˣ) • s := continuous_const_smul _
    change Continuous fun s => v.fst • (f s + f ((-1 : ℤˣ) • s)) +
      ⟪sphereVec k s, v.snd⟫ • (f s - f ((-1 : ℤˣ) • s))
    have hf := f.continuous.comp h
    exact (continuous_const.smul (f.continuous.add hf)).add
      (((sphereVec k).continuous.inner continuous_const).smul (f.continuous.sub hf))

theorem twoPointOp_apply (f : C(Sphere k, W)) (s : Sphere k)
    (v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1)))) :
    twoPointOp f s v = v.fst • (f s + f ((-1 : ℤˣ) • s)) +
      ⟪sphereVec k s, v.snd⟫ • (f s - f ((-1 : ℤˣ) • s)) := rfl

theorem twoPointOp_factorsThrough (f : C(Sphere k, W)) :
    Function.FactorsThrough (twoPointOp f) (projection k) := fun s t h => by
  rcases (apply_eq_iff (antipodal_principal k)).1 h with rfl | rfl
  · rfl
  · ext v
    rw [twoPointOp_apply, twoPointOp_apply, smul_smul, sphereVec_neg_one_smul, inner_neg_left,
      show (-1 : ℤˣ) * -1 = 1 from rfl, one_smul, neg_smul, ← smul_neg, neg_sub, add_comm (f t)]

/-- If `f(s)` and `f(-s)` are linearly independent for all `s ∈ S^k`, then `ℝ ⊕ σ` has a fibrewise
injective linear map to `W`. -/
def twoPointMap (f : C(Sphere k, W)) (hf : ∀ s, LinearIndependent ℝ ![f s, f ((-1 : ℤˣ) • s)]) :
    FiberMap (.id (RP k)) ((trivial (RP k) ℝ).sum (canonicalLine k)) (trivial (RP k) W) :=
  .toTrivial _ ((antipodal_principal k).toIsQuotientMap.lift (twoPointOp f)
      (twoPointOp_factorsThrough f)) fun x v hv h0 => by
    obtain ⟨s, rfl⟩ := (antipodal_principal k).surjective x
    have hl := DFunLike.congr_fun ((antipodal_principal k).toIsQuotientMap.lift_comp
      (twoPointOp f) (twoPointOp_factorsThrough f)) s
    rw [ContinuousMap.comp_apply] at hl
    rw [hl, twoPointOp_apply] at h0
    have hv2 := (mem_fiber_sum _).1 hv |>.2
    rw [canonicalLine, fiber_lineBundle, Submodule.mem_span_singleton] at hv2
    obtain ⟨c, hc⟩ := hv2
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, norm_sphereVec, one_pow, mul_one] at h0
    have h := LinearIndependent.pair_iff.1 (hf s) (v.fst + c) (v.fst - c) (by
      rw [← h0]; module)
    have h1 : v.fst = 0 := by linarith
    have h2 : c = 0 := by linarith
    exact WithLp.ofLp_injective 2 (Prod.ext h1 (hc.symm.trans (by rw [h2, zero_smul]; rfl)))

/-- **Maps of spheres that take antipodal points to linearly independent vectors.** If `f(s)` and
`f(-s)` are linearly independent for all `s ∈ S^k`, then the space of values has dimension at least
`k + 2`. -/
theorem finrank_ge_of_linearIndependent [FiniteDimensional ℝ W] (f : C(Sphere k, W))
    (hf : ∀ s, LinearIndependent ℝ ![f s, f ((-1 : ℤˣ) • s)]) : k + 2 ≤ finrank ℝ W := by
  by_contra! hlt
  have h1 : (trivial (RP k) ℝ).HasRank 1 := finrank_self ℝ ▸ hasRank_trivial
  have hr := h1.sum (hasRank_canonicalLine k)
  have h0 := hr.dualSW_eq_zero (twoPointMap f hf) (i := k) (by omega)
  set x := antipodalClass k
  have hz : mono x (k + 1) = 0 :=
    not_not.1 fun h => lt_irrefl k ((antipodal_power_iff k k).1 h)
  have hw : hr.totalSW * ∑ i ∈ Finset.range (k + 1), cls 1 x ^ i = 1 := by
    rw [h1.totalSW_sum (hasRank_canonicalLine k), h1.totalSW_trivial, one_mul,
      (hasRank_canonicalLine k).totalSW_line, sw_canonicalLine]
    have h := mul_neg_geom_sum (cls 1 x) (k + 1)
    rwa [sub_eq_add_neg, hRing_neg, ← cls_mono, hz, map_zero, sub_zero] at h
  rw [hr.dualSW_eq_of_mul_eq_one hw, DFinsupp.finsetSum_apply, Finset.sum_eq_single k
    (fun j _ hj => by rw [← cls_mono]; exact cls_apply_ne hj.symm _)
    (fun h => absurd (Finset.mem_range.2 k.lt_succ_self) h), ← cls_mono, cls_apply_same] at h0
  cases k with
  | zero => exact one_ne_zero h0
  | succ k => exact (antipodal_power_iff (k + 1) k).2 k.lt_succ_self h0

/-- **Two-regular maps.** If `f : ℝ^d → W`, `d ≥ 1`, is continuous and `f x`, `f y` are linearly
independent for all `x ≠ y`, then `dim W ≥ d + 1`. The map `x ↦ (1, x)` shows that this is sharp. -/
theorem finrank_ge_of_twoRegular [FiniteDimensional ℝ W] {d : ℕ} (hd : 0 < d)
    (f : C(EuclideanSpace ℝ (Fin d), W))
    (hf : ∀ x y, x ≠ y → LinearIndependent ℝ ![f x, f y]) : d + 1 ≤ finrank ℝ W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine finrank_ge_of_linearIndependent (f.comp (sphereVec k)) fun s => hf _ _ fun h => ?_
  rw [sphereVec_neg_one_smul] at h
  have h2 : (2 : ℝ) • sphereVec k s = 0 := by
    rw [two_smul]
    exact (congrArg (· + _) h).trans (neg_add_cancel _)
  simpa [(smul_eq_zero.1 h2).resolve_left two_ne_zero] using norm_sphereVec s

end TopComb.ProjectionBundle
