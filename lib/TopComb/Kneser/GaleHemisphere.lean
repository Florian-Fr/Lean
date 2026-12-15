module

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import TopComb.BorsukUlam

/-!
# Gale's lemma as a configuration on the sphere

Lemma 3.5.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; Gale's lemma):
for `d ≥ 0` and `k ≥ 1` there are `2k + d` points of `S^d` such that every open hemisphere
contains at least `k` of them. The points are the normalized vectors
`wᵢ = (-1)^i (1, i, i², …, i^d)`, `i = 0, …, 2k + d - 1`; the polynomial argument behind
`exists_cyclicallyStable_in_open_hemisphere` (the proof of Schrijver's theorem) gives, for every
nonzero `u`, a stable `k`-set of indices with `⟪u, wᵢ⟫ > 0`. For `d ≥ 1` the points are distinct
(the ratio of the coordinates `1` and `0` of `wᵢ` is `i`); for `d = 0` they are `±1` with
repetitions, a labeled family.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Examples
open scoped RealInnerProductSpace

namespace TopComb

/-- The Gale vector `(-1)^i (1, i, …, i^d)` as a point of `ℝ^{d+1}`. -/
def galeVec (d i : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (galeMomentVec d i)

theorem galeVec_apply (d i : ℕ) (j : Fin (d + 1)) : galeVec d i j = (-1) ^ i * (i : ℝ) ^ (j : ℕ) :=
  rfl

theorem galeVec_ne_zero (d i : ℕ) : galeVec d i ≠ 0 := fun h => by
  have := galeVec_apply d i 0
  rw [h] at this
  simp only [PiLp.zero_apply, Fin.val_zero, pow_zero, mul_one] at this
  exact pow_ne_zero i (by norm_num) this.symm

/-- The normalized Gale vector, a point of `S^d`. -/
def galePoint (d i : ℕ) : Sphere d :=
  ⟨‖galeVec d i‖⁻¹ • galeVec d i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (galeVec_ne_zero d i))]⟩

theorem galePoint_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (galePoint d) := by
  intro i i' h
  have h' := congrArg (fun x : Sphere d => (x : EuclideanSpace ℝ (Fin (d + 1)))) h
  simp only [galePoint] at h'
  have hc : ∀ j, ‖galeVec d i‖⁻¹ * galeVec d i j = ‖galeVec d i'‖⁻¹ * galeVec d i' j :=
    fun j => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v j) h'
  have h0 := hc 0
  have h1 := hc ⟨1, by omega⟩
  rw [galeVec_apply, galeVec_apply] at h0 h1
  simp only [Fin.val_zero, pow_zero, mul_one, pow_one] at h0 h1
  have hn : ∀ m : ℕ, (-1 : ℝ) ^ m ≠ 0 := fun m => pow_ne_zero _ (by norm_num)
  have hp : ∀ m : ℕ, ‖galeVec d m‖⁻¹ ≠ 0 := fun m => inv_ne_zero
    (norm_ne_zero_iff.mpr (galeVec_ne_zero d m))
  have key : (i : ℝ) = i' := by
    have h1' : ‖galeVec d i‖⁻¹ * (-1) ^ i * i = ‖galeVec d i'‖⁻¹ * (-1) ^ i' * i' := by
      simpa [mul_assoc] using h1
    rw [h0] at h1'
    exact mul_left_cancel₀ (mul_ne_zero (hp i') (hn i')) h1'
  exact_mod_cast key

/-- **Gale's lemma** (Lemma 3.5.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*): for `k ≥ 1`
the `2k + d` points `galePoint d i` of `S^d` (distinct for `d ≥ 1`) have at least `k` points in
every open hemisphere `{x | ⟪u, x⟫ > 0}`, `u ≠ 0`. -/
theorem exists_gale_configuration (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : Fin (2 * k + d) → Sphere d, (1 ≤ d → Function.Injective x) ∧
      ∀ u : EuclideanSpace ℝ (Fin (d + 1)), u ≠ 0 →
        k ≤ (univ.filter fun i => 0 < ⟪u, (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫).card := by
  refine ⟨fun i => galePoint d i, fun hd i i' h => Fin.ext (galePoint_injective hd h),
    fun u hu => ?_⟩
  have hu' : (WithLp.ofLp u : Fin (d + 1) → ℝ) ≠ 0 := fun h => hu (by
    ext j
    simpa using congrFun h j)
  obtain ⟨A, hA, hpos⟩ := exists_cyclicallyStable_in_open_hemisphere (d := d) hk hu'
  have hcard := (mem_cyclicallyStableFinsets.mp hA).1
  let e : Fin (d + 2 * k) ↪ Fin (2 * k + d) := (finCongr (by omega)).toEmbedding
  calc k = (A.map e).card := by rw [card_map, hcard]
    _ ≤ _ := card_le_card fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h := hpos j hj
      simp only [galePoint, inner_smul_right]
      refine mul_pos (inv_pos.mpr (norm_pos_iff.mpr (galeVec_ne_zero d _))) ?_
      have he : ((e j : Fin (2 * k + d)) : ℕ) = j := rfl
      rw [he, galeVec, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct, mul_comm] using h
end TopComb
