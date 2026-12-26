module

public import TopComb.Billiards.Trajectories

/-!
# Trajectories from broken lines

`isTrajectoryOn_univ_of_breaks`: a curve that moves along straight lines between the times
`T 0 < ⋯ < T (N - 1)`, is reflected at a wall at these times, and stays in the table, is a billiard
trajectory in infinite time, and these are its collision times. This is a converse of
`TopComb.Billiards.IsTrajectoryOn.exists_isItinerary`.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {B : ι → Set E}
  {γ : ℝ → E}

/-- **Trajectories from broken lines.** Let `T 0 < ⋯ < T (N - 1)` be times. For `k ≤ N` let `γ` move
along the line `p k + s • u k` between the times `T (k - 1)` and `T k`, where the first and the last
interval are infinite. If `u 0` is a unit vector, `γ` is reflected at a wall at every time `T k`,
and `γ` stays in the table, then `γ` is a trajectory with the collision times `T 0, …, T (N - 1)`.
-/
theorem isTrajectoryOn_univ_of_breaks {N : ℕ} {T : ℕ → ℝ} {p u : ℕ → E}
    (hT : ∀ i j, i < j → j < N → T i < T j) (hu : ‖u 0‖ = 1)
    (hγ : ∀ k ≤ N, ∀ s, (∀ j < k, T j ≤ s) → (∀ j, k ≤ j → j < N → s ≤ T j) → γ s = p k + s • u k)
    (hr : ∀ k < N, ∃ i, ReflectsAt (B i) (γ (T k)) (u k) (u (k + 1)))
    (htab : ∀ s, γ s ∈ table B) :
    IsTrajectoryOn B γ univ ∧ collisionTimes γ univ = T '' Iio N := by
  have hu' (k : ℕ) (hk : k ≤ N) : ‖u k‖ = 1 := by
    induction k with
    | zero => exact hu
    | succ k ih =>
      obtain ⟨i, hi⟩ := hr k hk
      exact hi.norm_eq.trans (ih (by omega))
  have hNfin : (Iio N).Finite := finite_Iio N
  -- the two cases: `t` is a break point or not
  have key (t : ℝ) : (∃ k < N, t = T k ∧ (∀ᶠ s in 𝓝[<] t, γ s = γ t + (s - t) • u k) ∧
      ∀ᶠ s in 𝓝[>] t, γ s = γ t + (s - t) • u (k + 1)) ∨
      ((∀ j < N, t ≠ T j) ∧ ∃ k ≤ N, ∀ᶠ s in 𝓝 t, γ s = γ t + (s - t) • u k) := by
    classical
    obtain ⟨k, hkN, hk1, hk2⟩ : ∃ k ≤ N, (∀ j < k, T j < t) ∧ ∀ j, k ≤ j → j < N → t ≤ T j := by
      by_cases h : ∃ j, j < N ∧ t ≤ T j
      · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj ↦ ?_, fun j hj hjN ↦ ?_⟩
        · have h1 := Nat.find_min h hj
          push Not at h1
          exact h1 (hj.trans (Nat.find_spec h).1)
        · rcases hj.eq_or_lt with hj | hj
          · exact hj ▸ (Nat.find_spec h).2
          · exact (Nat.find_spec h).2.trans (hT _ _ hj hjN).le
      · push Not at h
        exact ⟨N, le_rfl, h, fun j h1 h2 ↦ absurd h1 (by omega)⟩
    -- just before `t`
    have hbefore : ∀ᶠ s in 𝓝 t, ∀ j < k, T j < s := by
      have h1 : ∀ᶠ s in 𝓝 t, ∀ j ∈ Iio k, T j < s :=
        (eventually_all_finite (finite_Iio k)).2 fun j hj ↦ lt_mem_nhds (hk1 j hj)
      exact h1
    have hγt : γ t = p k + t • u k := hγ k hkN t (fun j hj ↦ (hk1 j hj).le) hk2
    by_cases hbreak : k < N ∧ t = T k
    · left
      obtain ⟨hkN', htk⟩ := hbreak
      refine ⟨k, hkN', htk, ?_, ?_⟩
      · filter_upwards [hbefore.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
        rw [hγt, hγ k hkN s (fun j hj ↦ (hs j hj).le)
          fun j h1 h2 ↦ (le_of_lt hst).trans (hk2 j h1 h2)]
        module
      · have hafter : ∀ᶠ s in 𝓝 t, ∀ j ∈ Iio N, k < j → s < T j :=
          (eventually_all_finite hNfin).2 fun j hj ↦ by
            by_cases hkj : k < j
            · filter_upwards [gt_mem_nhds (htk ▸ hT k j hkj hj : t < T j)] with s hs _ using hs
            · exact Eventually.of_forall fun s h ↦ absurd h hkj
        have hγt' : γ t = p (k + 1) + t • u (k + 1) := by
          refine hγ (k + 1) hkN' t (fun j hj ↦ ?_) fun j h1 h2 ↦ hk2 j (by omega) h2
          rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
          · exact htk.ge
          · exact (hk1 j hj).le
        filter_upwards [hafter.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
        rw [hγt', hγ (k + 1) hkN' s (fun j hj ↦ ?_) fun j h1 h2 ↦ (hs j h2 h1).le]
        · module
        · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
          · exact htk ▸ le_of_lt hst
          · exact (hk1 j hj).le.trans (le_of_lt hst)
    · right
      have hlt (j : ℕ) (h1 : k ≤ j) (h2 : j < N) : t < T j := by
        refine (hk2 j h1 h2).lt_of_ne fun h ↦ hbreak ?_
        rcases h1.eq_or_lt with rfl | h1
        · exact ⟨h2, h⟩
        · exact absurd (hT k j h1 h2) (not_lt.2 (h ▸ hk2 k le_rfl (h1.trans h2)))
      refine ⟨fun j hj h ↦ ?_, k, hkN, ?_⟩
      · rcases lt_or_ge j k with hjk | hjk
        · exact (hk1 j hjk).ne h.symm
        · exact (hlt j hjk hj).ne h
      · have hafter : ∀ᶠ s in 𝓝 t, ∀ j ∈ Iio N, k ≤ j → s < T j :=
          (eventually_all_finite hNfin).2 fun j hj ↦ by
            by_cases hkj : k ≤ j
            · filter_upwards [gt_mem_nhds (hlt j hkj hj)] with s hs _ using hs
            · exact Eventually.of_forall fun s h ↦ absurd h hkj
        filter_upwards [hbefore, hafter] with s h1 h2
        rw [hγt, hγ k hkN s (fun j hj ↦ (h1 j hj).le) fun j h3 h4 ↦ (h2 j h4 h3).le]
        module
  have hsub (t : ℝ) {S : Set ℝ} {w : E} (h : ∀ᶠ s in 𝓝[S] t, γ s = γ t + (s - t) • w) :
      ∀ᶠ s in 𝓝[insert t S] t, γ s = γ t + (s - t) • w := by
    rw [nhdsWithin_insert]
    exact eventually_sup.2 ⟨by simp, h⟩
  refine ⟨⟨fun t _ ↦ htab t, fun t _ ↦ ?_⟩, ?_⟩
  · rcases key t with ⟨k, hk, rfl, h1, h2⟩ | ⟨-, k, hk, h⟩
    · refine ⟨u k, u (k + 1), hu' k hk.le, hu' (k + 1) hk, ⟨?_, ?_⟩, .inr (hr k hk)⟩
      · rw [univ_inter, ← insert_Iio]
        exact hsub _ h1
      · rw [univ_inter, ← insert_Ioi]
        exact hsub _ h2
    · exact ⟨u k, u k, hu' k hk, hu' k hk, ⟨h.filter_mono nhdsWithin_le_nhds,
        h.filter_mono nhdsWithin_le_nhds⟩, .inl rfl⟩
  · ext t
    rw [collisionTimes, interior_univ]
    constructor
    · rintro ⟨-, ht⟩
      rcases key t with ⟨k, hk, h, -⟩ | ⟨-, k, -, h⟩
      · exact ⟨k, hk, h.symm⟩
      · exact absurd ((differentiableAt_iff_of_eventually (h.filter_mono nhdsWithin_le_nhds)
          (h.filter_mono nhdsWithin_le_nhds)).2 rfl) ht
    · rintro ⟨j, hj, rfl⟩
      refine ⟨mem_univ _, fun hd ↦ ?_⟩
      rcases key (T j) with ⟨k, hk, h, h1, h2⟩ | ⟨h, -⟩
      · obtain ⟨i, hi⟩ := hr k hk
        exact hi.ne ((differentiableAt_iff_of_eventually h1 h2).1 hd)
      · exact h j hj rfl

end TopComb.Billiards
