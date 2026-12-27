module

public import TopComb.ProductTverberg.Main
public import TopComb.Leray.TopologicalHelly
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Many layers whose images have a common point

Let `f` be a continuous map to `ℝ^d` from the simplex whose vertices form the array `[n]^(d + 1)`.

* `exists_finset_card_ge_of_isPrimePow`: if `p` is a prime power and
  `(2 d + 1) (p - 1) < (d + 1) n`, there are a direction and a set of at least `2 p - n` layers in
  this direction such that the images of the faces spanned by the single layers have a common point.
* `exists_finset_card_ge`: for every `ε > 0` and all large `n` there are such sets with at least
  `(1 / (2 d + 1) - ε) n` layers. This is Corollary 2 of arXiv:2412.16055 (A. F. Holmsen,
  G. McCourt, D. McGinnis, S. Zerbib, *A topological product Tverberg Theorem*).
* `exists_forall_layer_of_dim_one`: for `d = 1` all layers of one of the two directions have this
  property.

The prime numbers for the second statement come from the prime number theorem: for `ε > 0` and
large `x` there is a prime number in the interval `((1 - ε) x, x]`.
-/

@[expose] public section

open Function Set

namespace TopComb.ProductTverberg

variable {d m n p : ℕ}

/-- A map onto a set with `p` elements from a set with `n` elements has at least `2 p - n` points
that are alone in their fibers. -/
theorem two_mul_le_add_card_of_surjective {c : Fin n → Fin p} (hc : Surjective c) :
    2 * p ≤ n + (Finset.univ.filter fun w => ∀ w', c w' = c w → w' = w).card := by
  classical
  let F (j : Fin p) : Finset (Fin n) := Finset.univ.filter fun w => c w = j
  let T : Finset (Fin p) := Finset.univ.filter fun j => (F j).card = 1
  have hsum : ∑ j, (F j).card = n := by
    rw [← Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.2 (Finset.mem_univ (c v)),
      Finset.card_univ, Fintype.card_fin]
  have h1 (j : Fin p) : 2 ≤ (F j).card + if j ∈ T then 1 else 0 := by
    obtain ⟨w, hw⟩ := hc j
    have hpos : 0 < (F j).card := Finset.card_pos.2 ⟨w, by simpa [F] using hw⟩
    split_ifs with h
    · omega
    · have h2 : (F j).card ≠ 1 := fun h2 => h (by simpa [T] using h2)
      omega
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
    mul_comm] at h2
  refine h2.trans (Nat.add_le_add_left ?_ n)
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_image_le (f := c))
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hj).2
  have hF (w' : Fin n) : c w' = j ↔ w' = w := by
    have h := Finset.ext_iff.1 hw w'
    simpa [F] using h
  refine Finset.mem_image.2 ⟨w, ?_, (hF w).2 rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro w' hw'
  exact (hF w').1 (hw'.trans ((hF w).2 rfl))

/-- The finite form of Corollary 2 of arXiv:2412.16055: let `p` be a prime power with
`(2 d + 1) (p - 1) < (d + 1) n`. For every continuous map to `ℝ^d` from the simplex with vertex
array `[n]^(d + 1)` there are a direction `i` and a set `S` of at least `2 p - n` elements of `[n]`
such that the images of the faces spanned by the single layers of the elements of `S` have a common
point. -/
theorem exists_finset_card_ge_of_isPrimePow (hp : IsPrimePow p)
    (hn : (2 * d + 1) * (p - 1) < (d + 1) * n)
    {f : ((Fin (d + 1) → Fin n) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (arraySimplex (d + 1) n)) :
    ∃ (i : Fin (d + 1)) (S : Finset (Fin n)), 2 * p ≤ n + S.card ∧
      (⋂ w ∈ S, f '' layerFace i {w}).Nonempty := by
  obtain ⟨i, c, hc, y, hy⟩ := hasLayerPartition_of_isPrimePow hp
    (by rwa [show d + (d + 1) = 2 * d + 1 by ring]) hf
  refine ⟨i, _, two_mul_le_add_card_of_surjective hc, y, mem_iInter₂.2 fun w hw => ?_⟩
  refine image_mono (layerFace_mono i fun w' hw' => ?_) (mem_iInter.1 hy (c w))
  exact (Finset.mem_filter.1 hw).2 w' hw'

/-- **Many layers whose images have a common point** (Corollary 2 of arXiv:2412.16055). For every
`d` and `ε > 0` there is `n₀` such that for all `n ≥ n₀` and every continuous map to `ℝ^d` from the
simplex with vertex array `[n]^(d + 1)` there are a direction `i` and a set `S ⊆ [n]` with at least
`(1 / (2 d + 1) - ε) n` elements such that the images of the faces spanned by the single layers of
the elements of `S` have a common point. -/
theorem exists_finset_card_ge (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ((Fin (d + 1) → Fin n) → ℝ) → Fin d → ℝ,
      ContinuousOn f (arraySimplex (d + 1) n) →
      ∃ (i : Fin (d + 1)) (S : Finset (Fin n)), (1 / (2 * d + 1) - ε) * n ≤ S.card ∧
        (⋂ w ∈ S, f '' layerFace i {w}).Nonempty := by
  have ha : (0 : ℝ) < (d + 1) / (2 * d + 1) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => ((d : ℝ) + 1) / (2 * d + 1) * n) Filter.atTop
      Filter.atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Nat.eventually_exists_prime_mem_Ioc_sub (half_pos hε)))
  refine ⟨n₀, fun n hn f hf => ?_⟩
  obtain ⟨p, hp, hp1, hp2⟩ := hn₀ n hn
  have hd : (0 : ℝ) < 2 * d + 1 := by positivity
  have h2 : (2 * d + 1) * p ≤ (d + 1) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at hp2
    have : ((2 * d + 1) * p : ℝ) ≤ (d + 1) * n := by linarith
    exact_mod_cast this
  obtain ⟨i, S, hS, h⟩ := exists_finset_card_ge_of_isPrimePow hp.isPrimePow (by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (by omega)) h2
    have := hp.pos
    omega) hf
  refine ⟨i, S, ?_, h⟩
  have hS' : (2 * p : ℝ) ≤ n + S.card := by exact_mod_cast hS
  have ha1 : ((d : ℝ) + 1) / (2 * d + 1) ≤ 1 := by
    rw [div_le_one hd]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : ((d : ℝ) + 1) / (2 * d + 1) * n * ε ≤ n * ε :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn0 ha1) hε.le
  have h4 : 2 * (((d : ℝ) + 1) / (2 * d + 1) * n) = 1 / (2 * d + 1) * n + n := by
    field_simp
    ring
  linarith

/-! ### Maps to the line -/

theorem convex_layerFace (i : Fin m) (A : Set (Fin n)) : Convex ℝ (layerFace i A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1.1 v)) (mul_nonneg hb (hy.1.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.1.2, hy.1.2, mul_one, hab]
  · by_contra h
    have h1 : x v = 0 := by_contra fun h1 => h (hx.2 v h1)
    have h2 : y v = 0 := by_contra fun h2 => h (hy.2 v h2)
    simp [h1, h2] at hv

/-- For `d = 1` the images of all layers of one of the two directions have a common point: for every
continuous map to `ℝ^1` from the simplex with vertex array `[n]^2` there is a direction `i` such
that the images of the faces spanned by the layers of the elements of `[n]` have a common point. So
the constant in Corollary 2 of arXiv:2412.16055 is `1` for `d = 1`, as stated in Section 3 there. -/
theorem exists_forall_layer_of_dim_one {f : ((Fin 2 → Fin n) → ℝ) → Fin 1 → ℝ}
    (hf : ContinuousOn f (arraySimplex 2 n)) :
    ∃ i : Fin 2, (⋂ w, f '' layerFace i {w}).Nonempty := by
  refine Leray.colorful_helly_of_convex (F := fun (i : Fin 2) (w : Fin n) => f '' layerFace i {w})
    (by simp) (fun i w => ?_) fun a => ?_
  · let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
    have h := ((convex_layerFace i {w}).isPreconnected.image f
      (hf.mono (layerFace_subset i _))).image e e.continuous.continuousOn
    have h1 := h.ordConnected.convex.linear_preimage e.toLinearEquiv.toLinearMap
    convert h1 using 1
    exact (preimage_image_eq _ e.injective).symm
  · refine ⟨f (Pi.single a 1), mem_iInter.2 fun i => mem_image_of_mem f ⟨⟨fun v => ?_, ?_⟩, ?_⟩⟩
    · by_cases h : v = a
      · subst h
        simp
      · simp [h]
    · simp
    · intro v hv
      have : v = a := by
        by_contra h
        simp [h] at hv
      rw [this, mem_singleton_iff]

end TopComb.ProductTverberg
