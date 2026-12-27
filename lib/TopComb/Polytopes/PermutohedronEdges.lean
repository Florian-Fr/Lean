module

public import TopComb.Polytopes.FaceFigures
public import TopComb.Polytopes.Permutohedron
public import TopComb.Polytopes.Tamari

/-!
# The edges of the permutohedron

The vertices of the permutohedron are the points `(σ 0, …, σ (n - 1))` for the permutations `σ`.

* `TopComb.Polytopes.tightFace_maximalChain`: the vertex of `σ` is the face of the maximal chain of
  the sets `{a | σ a ≤ i}`.
* `TopComb.Polytopes.isEdge_segment_permPoint_iff`: **two vertices of the permutohedron are joined
  by an edge if and only if the permutations differ by an adjacent transposition**, that is, one
  point arises from the other by the exchange of two consecutive values.

Two maximal chains share all but one member if and only if the permutations are related in this way.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.10.
-/

@[expose] public section

open Set Convex TopComb.Coxeter

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The maximal chain of the sets `{a | σ a ≤ i}` for `i < n - 1`. -/
noncomputable def maximalChain (σ : Equiv.Perm (Fin n)) : Finset (ProperSubset n) := by
  classical
  exact Finset.univ.image fun i : Fin (n - 1) => permSubset i σ.symm

theorem mem_maximalChain {σ : Equiv.Perm (Fin n)} {A : ProperSubset n} :
    A ∈ maximalChain σ ↔ ∃ i, permSubset i σ.symm = A := by
  simp [maximalChain]

theorem mem_permSubset_symm {i : Fin (n - 1)} {σ : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ (permSubset i σ.symm).1 ↔ (σ a : ℕ) ≤ i := by
  rw [mem_permSubset]
  rfl

theorem card_permSubset (i : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) :
    (permSubset i σ).1.card = i + 1 := by
  rw [permSubset, Finset.card_map, card_initialSegment]

theorem isChain_maximalChain (σ : Equiv.Perm (Fin n)) :
    IsChain (· ≤ ·) (maximalChain σ : Set (ProperSubset n)) := by
  intro A hA B hB _
  obtain ⟨i, rfl⟩ := mem_maximalChain.1 (Finset.mem_coe.1 hA)
  obtain ⟨j, rfl⟩ := mem_maximalChain.1 (Finset.mem_coe.1 hB)
  exact permSubset_le_or_le _ i j

theorem permSubset_eq_iff_forall {i j : Fin (n - 1)} {σ τ : Equiv.Perm (Fin n)} :
    permSubset i σ.symm = permSubset j τ.symm ↔
      i = j ∧ ∀ a, (σ a : ℕ) ≤ i ↔ (τ a : ℕ) ≤ i := by
  constructor
  · intro h
    have h1 : i = j := by
      have := congrArg (fun A => A.1.card) h
      simp only [card_permSubset] at this
      exact Fin.ext (by omega)
    subst h1
    exact ⟨rfl, fun a => by rw [← mem_permSubset_symm, h, mem_permSubset_symm]⟩
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (Finset.ext fun a => ?_)
    rw [mem_permSubset_symm, mem_permSubset_symm, h]

/-- The vertex of the permutation `σ` is the face of the maximal chain of the sets
`{a | σ a ≤ i}`. -/
theorem tightFace_maximalChain (σ : Equiv.Perm (Fin n)) :
    tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1) (fun A => permBound A.1)
      (maximalChain σ) = {permPoint σ} := by
  classical
  have hcard : (maximalChain σ).card = n - 1 := by
    rw [maximalChain, Finset.card_image_of_injective _ fun i j h =>
      (permSubset_eq_iff_forall.1 h).1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, hv⟩ := ((tightSystem_permutohedron n).exists_eq_singleton_iff isChain_of_subset
    (isChain_maximalChain σ)).2 (hcard.trans (affineDim_permutohedron n).symm)
  have hmem : permPoint σ ∈ tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1)
      (fun A => permBound A.1) (maximalChain σ) := by
    refine ⟨permPoint_mem σ, fun A hA =>
      (permSum_apply _ _).trans ((permBound_le σ A.1).2.2 fun a => ?_)⟩
    obtain ⟨i, rfl⟩ := mem_maximalChain.1 hA
    rw [mem_permSubset_symm, card_permSubset, Nat.lt_succ_iff]
  rw [hv] at hmem ⊢
  rw [mem_singleton_iff.1 hmem]

/-- Two different permutations `σ`, `τ` have the same sets `{a | σ a ≤ i}` for all `i` but one if
and only if they differ by a transposition of two consecutive values. -/
theorem card_inter_maximalChain_iff [DecidableEq (ProperSubset n)] {σ τ : Equiv.Perm (Fin n)}
    (hστ : σ ≠ τ) : (maximalChain σ ∩ maximalChain τ).card + 1 = n - 1 ↔
      ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ τ = Equiv.swap i j * σ := by
  classical
  let D : Finset (Fin (n - 1)) := Finset.univ.filter fun i =>
    ¬∀ a, (σ a : ℕ) ≤ i ↔ (τ a : ℕ) ≤ i
  have h1 : maximalChain σ ∩ maximalChain τ = Dᶜ.image fun i => permSubset i σ.symm := by
    ext A
    simp only [Finset.mem_inter, mem_maximalChain, Finset.mem_image, D, Finset.compl_filter,
      not_not, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, j, hj⟩
      obtain ⟨rfl, h⟩ := permSubset_eq_iff_forall.1 hj.symm
      exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, i, (permSubset_eq_iff_forall.2 ⟨rfl, h⟩).symm⟩
  have h2 : (maximalChain σ ∩ maximalChain τ).card + D.card = n - 1 := by
    rw [h1, Finset.card_image_of_injective _ fun i j h => (permSubset_eq_iff_forall.1 h).1,
      Finset.card_compl_add_card, Fintype.card_fin]
  have h3 : (maximalChain σ ∩ maximalChain τ).card + 1 = n - 1 ↔ D.card = 1 := by omega
  rw [h3, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    have hD : ∀ i : Fin (n - 1), i ≠ k → ∀ a, (σ a : ℕ) ≤ i ↔ (τ a : ℕ) ≤ i := by
      intro i hi
      by_contra hcon
      have : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ i, hcon⟩
      rw [hk, Finset.mem_singleton] at this
      exact hi this
    have hkn := k.2
    let i : Fin n := ⟨k, by omega⟩
    let j : Fin n := ⟨k + 1, by omega⟩
    have hij : i ≠ j := fun h => by simpa [i, j] using congrArg Fin.val h
    -- a value is kept, or `k` and `k + 1` are exchanged
    have hcase : ∀ a, σ a = τ a ∨ σ a = i ∧ τ a = j ∨ σ a = j ∧ τ a = i := by
      intro a
      by_contra! hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hs := (σ a).2
      have ht := (τ a).2
      have c2' : (σ a : ℕ) = k → (τ a : ℕ) ≠ k + 1 := fun h h' => c2 (Fin.ext h) (Fin.ext h')
      have c3' : (σ a : ℕ) = k + 1 → (τ a : ℕ) ≠ k := fun h h' => c3 (Fin.ext h) (Fin.ext h')
      have c1' : (σ a : ℕ) ≠ τ a := fun h => c1 (Fin.ext h)
      rcases lt_or_gt_of_ne c1' with h | h
      · by_cases hk' : (σ a : ℕ) = k
        · have := (hD ⟨τ a - 1, by omega⟩ (fun h' => by
            have := congrArg Fin.val h'
            simp only at this
            omega) a).1 (by simp only; omega)
          simp only at this
          omega
        · have := (hD ⟨σ a, by omega⟩ (fun h' => hk' (congrArg Fin.val h')) a).1 le_rfl
          simp only at this
          omega
      · by_cases hk' : (τ a : ℕ) = k
        · have := (hD ⟨σ a - 1, by omega⟩ (fun h' => by
            have := congrArg Fin.val h'
            simp only at this
            omega) a).2 (by simp only; omega)
          simp only at this
          omega
        · have := (hD ⟨τ a, by omega⟩ (fun h' => hk' (congrArg Fin.val h')) a).2 le_rfl
          simp only at this
          omega
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ τ a := by
      by_contra! h
      exact hστ (Equiv.ext h)
    -- both `k` and `k + 1` are moved
    have hi : τ (σ.symm i) = j := by
      rcases hcase (σ.symm i) with h | h | h
      · rw [σ.apply_symm_apply] at h
        rcases (hcase a).resolve_left ha with h' | h'
        · have : a = σ.symm i := σ.injective (by rw [h'.1, σ.apply_symm_apply])
          rw [← this, h'.2]
        · have : a = σ.symm i := τ.injective (h'.2.trans h)
          rw [this, σ.apply_symm_apply] at h'
          exact absurd h'.1 hij
      · exact h.2
      · rw [σ.apply_symm_apply] at h
        exact absurd h.1 hij
    have hj : τ (σ.symm j) = i := by
      rcases hcase (σ.symm j) with h | h | h
      · rw [σ.apply_symm_apply] at h
        have := τ.injective (hi.trans h)
        exact absurd (σ.symm.injective this) hij
      · rw [σ.apply_symm_apply] at h
        exact absurd h.1.symm hij
      · exact h.2
    refine ⟨i, j, rfl, Equiv.ext fun b => ?_⟩
    rw [Equiv.Perm.mul_apply]
    by_cases h4 : σ b = i
    · rw [h4, Equiv.swap_apply_left, ← hi, ← h4, σ.symm_apply_apply]
    · by_cases h5 : σ b = j
      · rw [h5, Equiv.swap_apply_right, ← hj, ← h5, σ.symm_apply_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne h4 h5]
        rcases hcase b with h | h | h
        · exact h.symm
        · exact absurd h.1 h4
        · exact absurd h.1 h5
  · rintro ⟨i, j, hij, rfl⟩
    have hjn := j.2
    refine ⟨⟨i, by omega⟩, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk => ?_⟩⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have := (h (σ.symm i)).1 (by simp)
      rw [Equiv.Perm.mul_apply, σ.apply_symm_apply, Equiv.swap_apply_left] at this
      simp only at this
      omega
    · by_contra hne
      have hne' : (k : ℕ) ≠ i := fun h => hne (Fin.ext h)
      refine (Finset.mem_filter.1 hk).2 fun a => ?_
      rw [Equiv.Perm.mul_apply]
      by_cases h4 : σ a = i
      · rw [h4, Equiv.swap_apply_left]
        omega
      · by_cases h5 : σ a = j
        · rw [h5, Equiv.swap_apply_right]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h4 h5]

/-- **The edges of the permutohedron** (G. M. Ziegler, *Lectures on Polytopes*, Example 0.10): two
vertices are joined by an edge if and only if one arises from the other by the exchange of two
consecutive values. -/
theorem isEdge_segment_permPoint_iff (σ τ : Equiv.Perm (Fin n)) :
    IsEdge (permutohedron n) (segment ℝ (permPoint σ) (permPoint τ)) ↔
      ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ τ = Equiv.swap i j * σ := by
  classical
  by_cases hστ : σ = τ
  · subst hστ
    refine iff_of_false (fun h => ?_) ?_
    · have h1 := h.2.2
      rw [segment_same, affineDim_eq_zero_iff_subsingleton.2 subsingleton_singleton] at h1
      exact absurd h1 (by norm_num)
    · rintro ⟨i, j, hij, h⟩
      have h1 := Equiv.swap_eq_one_iff.1 (mul_eq_right.1 h.symm)
      rw [h1] at hij
      omega
  · have hne : maximalChain σ ≠ maximalChain τ := fun h => by
      have := (tightFace_maximalChain σ).symm.trans (h ▸ tightFace_maximalChain τ)
      exact hστ (permPoint_injective (singleton_injective this))
    have h1 := (tightSystem_permutohedron n).isFace_segment_iff isChain_of_subset
      (isChain_maximalChain σ) (isChain_maximalChain τ) hne (tightFace_maximalChain σ)
      (tightFace_maximalChain τ)
    rw [affineDim_permutohedron, card_inter_maximalChain_iff hστ] at h1
    rw [← h1]
    refine ⟨fun h => h.1, fun h => isEdge_segment ⟨?_, ?_, h⟩⟩
    · rw [extremePoints_permutohedron]
      exact ⟨τ, rfl⟩
    · exact fun h' => hστ (permPoint_injective h').symm

end TopComb.Polytopes
