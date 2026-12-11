module

public import TopComb.Tverberg.Constraints.Partition
public import PaperLib.Geometry.Convex.Tverberg

@[expose] public section

/-!
# Affine Tverberg partitions and affine constraints

The affine partition theorem holds for every positive number of parts. The
image-of-face identity turns its convex-hull statement into the same simplex
and face interface as the topological theorem.
-/

noncomputable section

open Set Finset

namespace TopComb

/-- Every convex combination of the vertex images of a face comes from a
point of that face. The argument is valid even when vertex images coincide. -/
theorem exists_mem_face_affMap_eq {N d : ℕ} (p : Fin (N + 1) → Fin d → ℝ)
    (s : Finset (Fin (N + 1))) {y : Fin d → ℝ}
    (hy : y ∈ convexHull ℝ (p '' (s : Set (Fin (N + 1))))) :
    ∃ x ∈ face s, affMap p x = y := by
  classical
  suffices H : convexHull ℝ (p '' (s : Set (Fin (N + 1)))) ⊆ affMap p '' face s from H hy
  apply convexHull_min
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨Pi.single v 1, ⟨⟨?_, by simp⟩, ?_⟩, ?_⟩
    · intro w
      by_cases hw : w = v <;> simp [hw]
    · intro w hw
      have hwv : w = v := by
        by_contra h
        exact (mem_supp.mp hw) (by simp [h])
      simpa [hwv] using hv
    · simp [affMap, Pi.single_apply]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • z, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro v
      exact add_nonneg (mul_nonneg ha (hx.1.1 v)) (mul_nonneg hb (hz.1.1 v))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.1.2, hz.1.2, hab]
    · intro v hv
      by_contra hvs
      have hxv : x v = 0 := notMem_supp.mp (fun h => hvs (hx.2 h))
      have hzv : z v = 0 := notMem_supp.mp (fun h => hvs (hz.2 h))
      exact (mem_supp.mp hv) (by simp [hxv, hzv])
    · simp [affMap, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Affine Tverberg for every positive number of parts, on any sufficiently
large simplex. No prime-power assumption is needed. -/
theorem affine_tverberg {r d N : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition (affMap p) σ := by
  classical
  obtain ⟨P, hdisj, hne, _, y, hy⟩ := Convex.tverberg_partition hr
    (I := Fin (N + 1)) (E := Fin d → ℝ) (by simpa using Nat.succ_le_succ hN) p
  refine ⟨fun i => (P i).toFinset, ?_, ?_, y, ?_⟩
  · intro i
    simpa using hne i
  · intro i j hij
    exact Finset.disjoint_left.mpr (fun v hvi hvj =>
      Set.disjoint_left.mp (hdisj hij) (by simpa using hvi) (by simpa using hvj))
  · intro i
    apply exists_mem_face_affMap_eq p (P i).toFinset
    simpa using Set.mem_iInter.mp hy i

/-- Combining affine vertex data combines the resulting affine maps. -/
theorem affMap_append {d c N : ℕ} (p : Fin (N + 1) → Fin d → ℝ)
    (q : Fin (N + 1) → Fin c → ℝ) (x : Fin (N + 1) → ℝ) :
    affMap (fun v => Fin.append (p v) (q v)) x =
      Fin.append (affMap p x) (affMap q x) := by
  ext k
  induction k using Fin.addCases with
  | left k => simp [affMap, Finset.sum_apply]
  | right k => simp [affMap, Finset.sum_apply]

/-- Equal affine constraints at Tverberg coincidence points, for every `r ≥ 1`.
This is the affine version of the first key lemma in *Tverberg plus constraints*. -/
theorem affine_equal_constraints {r d c N : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (p : Fin (N + 1) → Fin d → ℝ) (q : Fin (N + 1) → Fin c → ℝ) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, affMap p (x i) = affMap p (x j)) ∧
      (∀ i j, affMap q (x i) = affMap q (x j)) := by
  obtain ⟨σ, hne, hdisj, y, hy⟩ := affine_tverberg hr
    (d := d + c) (by rw [show d + c + 1 = d + 1 + c by omega]; exact hN)
    (fun v => Fin.append (p v) (q v))
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  refine ⟨σ, x, hne, hdisj, hx, fun i j => funext fun k => ?_,
    fun i j => funext fun k => ?_⟩
  · have hi := congrFun (hxy i) (Fin.castAdd c k)
    have hj := congrFun (hxy j) (Fin.castAdd c k)
    simp only [affMap_append, Fin.append_left] at hi hj
    rw [hi, hj]
  · have hi := congrFun (hxy i) (Fin.natAdd d k)
    have hj := congrFun (hxy j) (Fin.natAdd d k)
    simp only [affMap_append, Fin.append_right] at hi hj
    rw [hi, hj]

end TopComb
