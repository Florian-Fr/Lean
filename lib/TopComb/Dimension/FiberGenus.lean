module

public import TopComb.Dimension.FiberCover
public import TopComb.Dimension.FreeActionGenus

@[expose] public section

/-!
# Genus and covering dimension of the image

For an invariant map from a compact group space to a low-dimensional space, a
cover of each fiber by few saturations of orbit slices gives a global genus
bound. The bound is the number of slices required per fiber times one more
than the covering dimension of the image.
-/

noncomputable section
open Set

namespace TopComb.GroupGenus

/-- Let `f : X → Y` be invariant under a continuous action of a finite group.
If each fiber is covered by the saturations of at most `t` members of a fixed
finite family of orbit slices, and `dim Y ≤ k`, the genus of `X` is at most
`t(k+1)`. -/
theorem genusLE_of_fiber_cover {G X Y : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] [TopologicalSpace Y] [T2Space Y]
    {ι : Type*} [Fintype ι] {f : X → Y} (hf : Continuous f)
    (hfi : ∀ (g : G) (x : X), f (g • x) = f x)
    {k t : ℕ} (hdim : TopComb.CoveringDimLE Y k)
    (v : ι → Set X) (hv : ∀ i, IsOpenSlice G (v i))
    (hcover : ∀ y, ∃ A : Finset ι, A.card ≤ t ∧ f ⁻¹' {y} ⊆ ⋃ i ∈ A, sat G (v i)) :
    GenusLE G X (t * (k + 1)) := by
  classical
  obtain ⟨κ, _, W, l, hWo, hWc, hWsub, hWord, hWi⟩ :=
    exists_refinement_of_fiber_cover hf hdim (fun i => sat G (v i))
      (fun i => isOpen_sat (hv i).1) hcover
  by_cases h : t * (k + 1) = 0
  · rw [h, genusLE_zero_iff]
    refine ⟨fun x => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWc ▸ mem_univ x)
    have hpos := encard_pos.mpr (show {j | x ∈ W j}.Nonempty from ⟨j, hj⟩)
    have he : (t : ℕ∞) * ((k : ℕ∞) + 1) = 0 := by exact_mod_cast h
    exact (not_lt_of_ge ((hWord x).trans_eq he)) hpos
  · obtain ⟨n, hn⟩ : ∃ n, t * (k + 1) = n + 1 := ⟨t * (k + 1) - 1, by omega⟩
    rw [hn]
    refine genusLE_of_invariant_cover (fun j => v (l j)) (fun j => hv (l j)) W hWo
      (fun j g x hx => ?_) hWsub (locallyFinite_of_finite W) hWc ?_
    · exact (hWi (g • x) x (hfi g x)
        (fun i => IsInv.smul_mem_iff (fun g _ h => smul_mem_sat g h) g) j).2 hx
    · intro x
      exact (hWord x).trans_eq (by exact_mod_cast hn)

end TopComb.GroupGenus
