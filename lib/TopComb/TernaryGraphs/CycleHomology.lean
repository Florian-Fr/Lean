module

public import TopComb.TernaryGraphs.PathHomology

/-! # Reduced Betti numbers on cycles of length `3k` -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {x : ℕ → V} {n : ℕ}

theorem cycle_delete (hn : 3 ≤ n) (h : Polygon G x n True) :
    vertexDeletion (indep G (vertices x n)) (x 0) =
      indep G (vertices (fun i => x (1+i)) (n-1)) := by
  rw [indep_delete]
  congr 1
  ext w
  rw [mem_erase, mem_tail, mem_vertices]
  constructor
  · rintro ⟨he, i, hi, rfl⟩
    exact ⟨i, by have : i ≠ 0 := fun h => he (congrArg x h); omega, by omega, rfl⟩
  · rintro ⟨i, hi, hu, rfl⟩
    have ht : i < n := by omega
    exact ⟨fun he => (show i ≠ 0 by omega) ((h.inj ht (by omega)).mp he), i, ht, rfl⟩

theorem cycle_link (hn : 3 ≤ n) (h : Polygon G x n True) :
    vertexLink (indep G (vertices x n)) (x 0) =
      indep G (vertices (fun i => x (2+i)) (n-3)) := by
  have hn' : 2 ≤ n := by omega
  have h₀ : 0 < n := by omega
  apply indep_link (mem_vertices.mpr ⟨0, h₀, rfl⟩)
  intro w
  rw [mem_tail, mem_vertices]
  constructor
  · rintro ⟨i, hi, hu, rfl⟩
    have hi' : i < n := by omega
    rw [Ne, h.inj hi' h₀, h.adj hn' h₀ hi']
    exact ⟨⟨i, hi', rfl⟩, by omega, by grind⟩
  · rintro ⟨⟨i, hi, rfl⟩, he, ha⟩
    rw [Ne, h.inj hi h₀] at he
    rw [h.adj hn' h₀ hi] at ha
    exact ⟨i, by grind, by grind, rfl⟩

variable [Fintype V] (K : Type*) [Field K]

/-- A cycle on `3k` vertices has two reduced homology classes in degree `k−1`
and zero reduced homology in every other degree. -/
theorem RingSet.betti_eq_two {W : Finset V} (hw : RingSet G W) : betti K (indep G W) = 2 := by
  obtain ⟨n, hn, hd, x, h, rfl⟩ := hw
  let S := indep G (vertices x n)
  let k := n / 3 - 1
  have hn' : n = 3 * (k + 1) := by omega
  have hv : {x 0} ∈ S := by
    refine ⟨singleton_subset_iff.mpr (mem_vertices.mpr ⟨0, by omega, rfl⟩), ?_⟩
    simp [SimpleGraph.isIndepSet_iff]
  obtain ⟨hl, hwl⟩ := path_homology K (h.tail (t := 2) (m := n-3)
    (by decide) (by omega)) (by omega)
  obtain ⟨hd, hwd⟩ := path_homology K (h.tail (t := 1) (m := n-1)
    (by decide) (by omega)) (by omega)
  rw [← cycle_link hn h, show (n-3+1)/3 = k by omega] at hl hwl
  rw [← cycle_delete hn h, show (n-1+1)/3 = k+1 by omega] at hd hwd
  have ha : ∀ j, j ≠ k + 1 → Acyc K S j := by
    rintro (_ | j) hj
    · exact acyc_zero _ hv
    exact acyc_of_link _ (fun _ hs _ ht => lower_indep _ _ ht hs) (x 0)
      (hd.vanish _ (by omega)) (hl.vanish _ (by omega))
  have he : |weight S| = 2 := by
    unfold S
    rw [weight_split _ (x 0), hwd, hwl, pow_succ,
      show (-1 : ℤ) ^ k * -1 - (-1) ^ k = -2 * (-1) ^ k by ring]
    simp [abs_mul, abs_pow]
  have hr := weight_rank (lower_indep _ _) ha
  rw [he] at hr
  have hcard := card_le_univ (vertices x n)
  rw [card_vertices h] at hcard
  unfold betti
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))
    (fun i _ hi => rank_zero (ha _ (by omega)))]
  exact_mod_cast hr.symm

end TopComb.TernaryGraphs
