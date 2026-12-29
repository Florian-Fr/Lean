module

public import TopComb.SkeletonConnectivity.Local

/-! # Vertices incident to many deleted faces lie in a common small face -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {r d k m : ℕ} {U : Set (Set E)}

/-- At least two distinct faces of rank `r` remain in each intersection step.
If a vertex outside the intersection is incident to at least `m` deleted faces,
intersect just the members containing that vertex. The rank increases strictly. -/
theorem heavy_cover (hP : IsPolytope P) (hr : 1 ≤ r) (hu : U ⊆ layer P r)
    (hnum : (r - 1) * U.ncard + 2 ≤ r * m) :
    ∃ J, IsFace P J ∧ faceRank J < r ∧
      ∀ x ∈ P.extremePoints ℝ, x ∉ J → (incident U x).ncard < m := by
  have hf := (layer_fin hP _).subset hu
  by_cases hl : U.ncard < m
  · exact ⟨∅, isFace_empty _, by simp; omega, fun x _ _ =>
      (ncard_le_ncard (incident_sub U x) hf).trans_lt hl⟩
  push Not at hl
  let F (S : Set (Set E)) := P ∩ ⋂₀ S
  have hF (S) (hs : S ⊆ U) : IsFace P (F S) := isFace_sInter hP (fun _ h => (hu (hs h)).1)
  have hsmall (i) (hi : i ≤ r) (S) (hs : S ⊆ U)
      (he : U.ncard + i * m ≤ S.ncard + i * U.ncard) : faceRank (F S) < r := by
    have h₂ : 2 ≤ S.ncard := by
      rw [Nat.sub_mul, one_mul] at hnum
      have := Nat.sub_add_cancel (show U.ncard ≤ r * U.ncard from
        le_mul_of_one_le_left (Nat.zero_le _) hr)
      nlinarith
    by_contra! hn
    have hsame (A) (ha : A ∈ S) : F S = A :=
      eq_of_rank hP (hF S hs) (hu (hs ha)).1
        (inter_subset_right.trans (sInter_subset_of_mem ha)) (by rw [(hu (hs ha)).2]; exact hn)
    have h₁ : S.ncard ≤ 1 := (ncard_le_one (hf.subset hs)).mpr
      (fun A ha B hb => (hsame A ha).symm.trans (hsame B hb))
    omega
  by_contra! h
  have hi (i : ℕ) (hi : i ≤ r) :
      ∃ S ⊆ U, U.ncard + i * m ≤ S.ncard + i * U.ncard ∧ i ≤ faceRank (F S) := by
    induction i with
    | zero => exact ⟨U, Subset.rfl, by simp⟩
    | succ i ih =>
      obtain ⟨S, hs, he, hj⟩ := ih (by omega)
      obtain ⟨x, hx, hnx, hmx⟩ := h _ (hF _ hs) (hsmall i (by omega) S hs he)
      let T := S ∩ incident U x
      have ht : T ⊆ U := inter_subset_left.trans hs
      refine ⟨T, ht, ?_, hj.trans_lt (rank_lt hP (hF _ hs) (hF _ ht) ?_)⟩
      · have hb := ncard_union_add_ncard_inter S (incident U x) (hf.subset hs)
          (hf.subset (incident_sub _ _))
        have hu' := ncard_le_ncard (union_subset hs (incident_sub U x)) hf
        unfold T
        rw [Nat.succ_mul, Nat.succ_mul]
        omega
      · exact ⟨inter_subset_inter_right P (sInter_subset_sInter inter_subset_left),
          fun hsub => hnx (hsub ⟨hx.1, mem_sInter.mpr fun _ ha => ha.2.2⟩)⟩
  obtain ⟨S, hs, he, hj⟩ := hi r le_rfl
  exact (hsmall r le_rfl S hs he).not_ge hj

/-- Arithmetic for applying the vertex-figure induction in dimensions `k+1 ≥ 2`. -/
theorem heavy_budget (hk : 1 ≤ k) (hd : k + 1 ≤ d) {n : ℕ}
    (hn : n < bound (d+1) (k+1)) : (k+2-1) * n + 2 ≤ (k+2) * bound d k := by
  unfold bound at *
  by_cases h : k + 2 = d
  · rw [ite_eq_left (show k+1+2 = d+1 by omega)] at hn
    rw [ite_eq_left h, show k+2-1 = k+1 by omega]
    nlinarith [Nat.mul_le_mul_left (k+1) (show n ≤ d by omega)]
  · rw [ite_eq_right (show ¬ k+1+2 = d+1 by omega)] at hn
    rw [ite_eq_right h, show k+2-1 = k+1 by omega]
    rw [show d+1-(k+1) = d-k by omega] at hn
    nlinarith [Nat.mul_le_mul_left (k+1) (show n+1 ≤ (k+1+1)*(d-k) from hn)]

theorem capacity_ge (hk : 1 ≤ k) (hd : k+1 ≤ d) :
    bound (d+1) (k+1) ≤ capacity (d+1) (k+2) := by
  unfold bound capacity
  rw [show d+1+1-(k+2) = d-k by omega, show d+1+1-(k+2+1) = d-k-1 by omega,
    show k+2-2 = k by omega, show k+2+1-2 = k+1 by omega,
    show d+1-(k+1) = d-k by omega]
  have h : d-k = d-k-1 + 1 := by omega
  have he : (k+2)*(d-k) ≤ (d-k)*k + 1 + ((d-k-1)*(k+1)+1) := by
    nlinarith [Nat.mul_le_mul_right (d-k-1) hk, congrArg (k * ·) h]
  split
  · rename_i h'
    exact le_trans (by nlinarith [show d-k = 2 by omega] : d+1 ≤ (k+2)*(d-k)) he
  exact he

end TopComb.SkeletonConnectivity
