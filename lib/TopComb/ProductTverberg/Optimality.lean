module

public import TopComb.ProductTverberg.Main
public import PaperLib.Geometry.Convex.Tverberg

/-!
# The number of layers in the product Tverberg theorem is optimal if `m` divides `d`

If `m` divides `d` and `m n ≤ (d + m) (p - 1)`, there is a linear map to `ℝ^d` on the simplex with
vertex array `[n]^m` for which no direction has a partition into `p` parts as in the product
Tverberg theorem (`exists_linearMap_not_hasLayerPartition`). This is due to M. G. Dobbins,
A. F. Holmsen and D. Lee and is stated in Section 1.3 of arXiv:2412.16055. The map sends the vertex
`v` to `(q (v 1), …, q (v m)) ∈ (ℝ^{d/m})^m` for a map `q` from `[n]` to `ℝ^{d/m}` without Tverberg
partition into `p` parts. Here `p` is arbitrary.

For prime powers `p` the bound `(d + m) (p - 1) < m n` is therefore necessary and sufficient if `m`
divides `d` (`forall_hasLayerPartition_iff_of_dvd`).
-/

@[expose] public section

open Function Set

namespace TopComb.ProductTverberg

variable {d m n p t : ℕ}

/-- For `n ≤ (t + 1) (p - 1)` there are `n` points in `ℝ^t` such that for no map from the index set
onto `Fin p` the convex hulls of the images of the fibers have a common point. -/
theorem exists_points_convexHull_fibers_disjoint (hp : 1 ≤ p) (hn : n ≤ (p - 1) * (t + 1)) :
    ∃ q : Fin n → Fin t → ℝ, ∀ c : Fin n → Fin p, Surjective c →
      ¬ (⋂ j, convexHull ℝ (q '' (c ⁻¹' {j}))).Nonempty := by
  obtain rfl | hp2 := hp.eq_or_lt
  · obtain rfl : n = 0 := by omega
    exact ⟨0, fun c hc => ((hc 0).choose).elim0⟩
  obtain ⟨g, hg⟩ := Convex.exists_not_tverberg_partition t hp2
  let L := WithLp.linearEquiv 2 ℝ (Fin t → ℝ)
  refine ⟨fun w => L (g (Fin.castLE hn w)), fun c _ ⟨y, hy⟩ => ?_⟩
  have h := hg (fun j => Fin.castLE hn '' (c ⁻¹' {j})) fun j k hjk => by
    refine (disjoint_image_iff (Fin.castLE_injective hn)).2 (Set.disjoint_left.2 fun w hj hk => ?_)
    exact hjk (hj.symm.trans hk)
  refine (Set.eq_empty_iff_forall_notMem.1 h (L.symm y)) (mem_iInter.2 fun j => ?_)
  have h1 := mem_image_of_mem L.symm (mem_iInter.1 hy j)
  rw [← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull, image_image] at h1
  rw [image_image]
  simpa using h1

/-- **The number of layers is optimal if `m` divides `d`** (M. G. Dobbins, A. F. Holmsen, D. Lee;
stated in Section 1.3 of arXiv:2412.16055). Let `p ≥ 1` be an integer, let `m` divide `d` and let
`m n ≤ (d + m) (p - 1)`, that is `n ≤ (d / m + 1) (p - 1)`. There is a linear map to `ℝ^d` such that
for no direction and no partition of `[n]` into `p` parts the images of the `p` faces spanned by the
layers of the parts have a common point. -/
theorem exists_linearMap_not_hasLayerPartition (hp : 1 ≤ p) (hmd : m ∣ d)
    (hn : m * n ≤ (d + m) * (p - 1)) :
    ∃ f : ((Fin m → Fin n) → ℝ) →ₗ[ℝ] (Fin d → ℝ), ¬ HasLayerPartition f p := by
  obtain ⟨t, rfl⟩ := hmd
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨0, fun ⟨i, _⟩ => i.elim0⟩
  have hn' : n ≤ (p - 1) * (t + 1) := by
    refine Nat.le_of_mul_le_mul_left (hn.trans_eq ?_) hm
    ring
  obtain ⟨q, hq⟩ := exists_points_convexHull_fibers_disjoint hp hn'
  let f : ((Fin m → Fin n) → ℝ) →ₗ[ℝ] (Fin (m * t) → ℝ) :=
    LinearMap.pi fun a => ∑ v : Fin m → Fin n,
      q (v (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2 • LinearMap.proj v
  refine ⟨f, fun ⟨i, c, hc, y, hy⟩ => hq c hc ⟨fun l => y (finProdFinEquiv (i, l)), ?_⟩⟩
  refine mem_iInter.2 fun j => ?_
  obtain ⟨x, hx, rfl⟩ := mem_iInter.1 hy j
  have h : (fun l => f x (finProdFinEquiv (i, l))) = ∑ v, x v • q (v i) := by
    funext l
    simp only [f, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [h, ← Finset.sum_filter_of_ne (p := fun v => x v ≠ 0) fun v _ hv h0 => hv (by rw [h0,
    zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) ?_ fun v hv =>
    subset_convexHull ℝ _ (mem_image_of_mem q (hx.2 v (Finset.mem_filter.1 hv).2))
  rw [Finset.sum_filter_ne_zero, hx.1.2]

/-- If `m` divides `d` and `p` is a prime power, every continuous map to `ℝ^d` from the simplex with
vertex array `[n]^m` has a direction and a partition as in the product Tverberg theorem if and only
if `(d + m) (p - 1) < m n`, that is `n > (d / m + 1) (p - 1)`. -/
theorem forall_hasLayerPartition_iff_of_dvd (hp : IsPrimePow p) (hmd : m ∣ d) :
    (∀ f : ((Fin m → Fin n) → ℝ) → Fin d → ℝ, ContinuousOn f (arraySimplex m n) →
      HasLayerPartition f p) ↔ (d + m) * (p - 1) < m * n := by
  refine ⟨fun h => ?_, fun hn f hf => hasLayerPartition_of_isPrimePow hp hn hf⟩
  by_contra! hn
  obtain ⟨f, hf⟩ := exists_linearMap_not_hasLayerPartition hp.pos hmd hn
  exact hf (h f f.continuous_of_finiteDimensional.continuousOn)

end TopComb.ProductTverberg
