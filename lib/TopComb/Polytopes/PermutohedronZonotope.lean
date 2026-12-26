module

public import TopComb.Polytopes.Permutohedron
public import TopComb.Polytopes.ZonotopeFaces
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The permutohedron is a zonotope

The permutohedron of `{0, …, n - 1}` is the sum of the point `(0, 1, …, n - 1)` and of the segments
`[0, e i - e j]` for `i < j` (`TopComb.Polytopes.permutohedron_eq_image_zonotope`). The forms
`φ ↦ φ (e i - e j)` give the braid arrangement on the dual space; thus
`TopComb.Polytopes.zonotopeFaceEquiv` compares the faces of the permutohedron with the faces of the braid
arrangement.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The pairs `i < j` in `{0, …, n - 1}`. -/
abbrev IncreasingPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The vectors `e i - e j` for `i < j`. -/
def rootVector (n : ℕ) (p : IncreasingPair n) : Fin n → ℝ :=
  Pi.single p.1.1 1 - Pi.single p.1.2 1

theorem dual_rootVector (φ : Module.Dual ℝ (Fin n → ℝ)) (p : IncreasingPair n) :
    φ (rootVector n p) = φ (Pi.single p.1.1 1) - φ (Pi.single p.1.2 1) := map_sub φ _ _

/-- The point of the permutation `σ` is the point `(0, …, n - 1)` plus the sum of the vectors
`e i - e j` for the inversions `i < j`, `σ j < σ i`. -/
theorem permPoint_eq_add_sum (σ : Equiv.Perm (Fin n)) :
    permPoint σ = permPoint 1 +
      ∑ p : IncreasingPair n, (if σ p.1.2 < σ p.1.1 then (1 : ℝ) else 0) • rootVector n p := by
  have hcard : ∀ (τ : Equiv.Perm (Fin n)) (k : Fin n),
      ((τ k : ℕ) : ℝ) = ∑ j, if τ j < τ k then (1 : ℝ) else 0 := by
    intro τ k
    rw [Equiv.sum_comp τ fun j => if j < τ k then (1 : ℝ) else 0, Finset.sum_boole]
    congr 1
    rw [show (Finset.univ.filter fun j => j < τ k) = Finset.Iio (τ k) by ext; simp, Fin.card_Iio]
  funext k
  have hsum : (∑ p : IncreasingPair n,
      (if σ p.1.2 < σ p.1.1 then (1 : ℝ) else 0) • rootVector n p) k =
      ∑ i, ∑ j, if i < j then (if σ j < σ i then (1 : ℝ) else 0) *
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) k - (Pi.single j (1 : ℝ) : Fin n → ℝ) k) else 0 := by
    rw [Finset.sum_apply, ← Fintype.sum_prod_type', ← Finset.sum_filter,
      Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) _ (by simp)]
    rfl
  have hsplit : ∑ i, ∑ j, (if i < j then (if σ j < σ i then (1 : ℝ) else 0) *
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) k - (Pi.single j (1 : ℝ) : Fin n → ℝ) k) else 0) =
      ∑ j, (if k < j then (if σ j < σ k then (1 : ℝ) else 0) else 0) -
        ∑ i, (if i < k then (if σ k < σ i then (1 : ℝ) else 0) else 0) := by
    have h1 : ∀ i j, (if i < j then (if σ j < σ i then (1 : ℝ) else 0) *
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) k - (Pi.single j (1 : ℝ) : Fin n → ℝ) k) else 0) =
        (if k = i then (if i < j then (if σ j < σ i then (1 : ℝ) else 0) else 0) else 0) -
          (if k = j then (if i < j then (if σ j < σ i then (1 : ℝ) else 0) else 0) else 0) := by
      intro i j
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
  rw [Pi.add_apply, hsum, hsplit]
  change ((σ k : ℕ) : ℝ) = (((1 : Equiv.Perm (Fin n)) k : ℕ) : ℝ) + _
  rw [hcard σ k, hcard 1 k, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.Perm.coe_one, id_eq]
  rcases lt_trichotomy j k with h | rfl | h
  · have h1 : σ j ≠ σ k := σ.injective.ne h.ne
    rcases h1.lt_or_gt with h2 | h2 <;> simp [h, h.not_gt, h2, h2.not_gt]
  · simp
  · simp [h, h.not_gt]

/-- **The permutohedron is a zonotope**: it is the sum of the point `(0, …, n - 1)` and of the segments
`[0, e i - e j]` for `i < j`. -/
theorem permutohedron_eq_image_zonotope (n : ℕ) :
    permutohedron n =
      (fun x => permPoint 1 + x) '' zonotope Finset.univ (rootVector n) := by
  have hZ := isPolytope_zonotope Finset.univ (rootVector n)
  have hbox : ∀ (σ : Equiv.Perm (Fin n)) (p : IncreasingPair n),
      0 ≤ (if σ p.1.2 < σ p.1.1 then (1 : ℝ) else 0) ∧
        (if σ p.1.2 < σ p.1.1 then (1 : ℝ) else 0) ≤ 1 := fun σ p => by
    split_ifs <;> norm_num
  refine Subset.antisymm (convexHull_min ?_ (hZ.convex.translate _)) ?_
  · rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨_, fun p _ => hbox σ p, rfl⟩, (permPoint_eq_add_sum σ).symm⟩
  · rw [image_subset_iff, hZ.convexHull_extremePoints]
    refine convexHull_min (fun x hx => ?_) ((convex_convexHull ℝ _).translate_preimage_right _)
    -- the vertex `x` maximizes `φ`; sort the coordinates of `φ`
    obtain ⟨φ, hφ⟩ := (isFace_singleton_iff hZ).2 hx (singleton_nonempty x)
    let a : Fin n → ℝ := fun i => φ (Pi.single i 1)
    let σ : Equiv.Perm (Fin n) := (Tuple.sort a).symm
    have hσ : ∀ i j, a i < a j → σ i < σ j := by
      intro i j hij
      by_contra! hcon
      have h := Tuple.monotone_sort a hcon
      simp only [Function.comp_apply, σ, Equiv.apply_symm_apply] at h
      exact h.not_gt hij
    have hmem : ∑ p : IncreasingPair n, (if σ p.1.2 < σ p.1.1 then (1 : ℝ) else 0) •
        rootVector n p ∈ zonotopeMaxFace Finset.univ (rootVector n) φ.toLinearMap := by
      rw [sum_smul_mem_zonotopeMaxFace_iff (hbox σ)]
      intro p
      rw [dual_rootVector, sub_pos, sub_neg]
      exact ⟨fun h => ite_eq_left (hσ _ _ h), fun h => ite_eq_right (hσ _ _ h).not_gt⟩
    have hx' : zonotopeMaxFace Finset.univ (rootVector n) φ.toLinearMap = {x} := hφ.symm
    rw [hx', mem_singleton_iff] at hmem
    rw [mem_preimage, ← hmem, ← permPoint_eq_add_sum]
    exact permPoint_mem σ

end TopComb.Polytopes
