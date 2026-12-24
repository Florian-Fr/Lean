module

public import TopComb.EquivariantHopf.ZeroDimensional.Assumptions
public import TopComb.EquivariantHopf.ZeroDimensional.SuspensionIso

/-!
# The assumptions II(4.10) for suspended pairs, including `n(K) = 0`

T. tom Dieck, *Transformation Groups*, p. 129: if `X` and `Y` satisfy the assumptions (4.10), then
`Σᵏ(σX)` and `Σᵏ(σY)` satisfy them, `k ≥ 2`. In `TopComb.HopfAssumptions.iteratedSuspension` this is
proved if `n(K) > 0` for the groups in `φ(G, X, Y)`. Here the groups with `n(K) = 0` are included.

* `TopComb.ZeroHopfAssumptions.iteratedSuspension`: the assumptions for the suspensions.
* `TopComb.ZeroHopfAssumptions.mem_hopfSupport_iteratedSuspension_iff`: the set
  `φ(G, Σᵏ(σX), Σᵏ(σY))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- The dimensions `n(H) + k + 2`, or `k + 1` for `X^H = ∅`, are positive. -/
theorem suspendedDimension_pos {X : Type} [MulAction G X] (n : Subgroup G → ℕ) (k : ℕ)
    (H : Subgroup G) : 0 < suspendedDimension X n (k + 1) H := by
  by_cases h : IsEmpty (MulAction.fixedPoints H X)
  · rw [suspendedDimension_of_isEmpty h]
    exact k.succ_pos
  · rw [suspendedDimension_of_nonempty (not_isEmpty_iff.1 h)]
    exact Nat.succ_pos _

variable [DiscreteTopology G] {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : Subgroup G → ℕ}
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G}

namespace ZeroHopfAssumptions

/-- **The assumptions II(4.10) for the suspensions** (tom Dieck, p. 129). If `X` and `Y` satisfy the
assumptions II(4.10), then `Σᵏ(σX)` and `Σᵏ(σY)`, `k ≥ 2`, satisfy these assumptions, with the
dimensions `n(K) + k + 1`, and `k` for `K = G` if `X^G = ∅`. The groups `K` with `n(K) = 0` are
included. -/
theorem iteratedSuspension (A : ZeroHopfAssumptions K Y n) (k : ℕ) :
    ZeroHopfAssumptions (suspendedComplex K (k + 1))
      (TopComb.iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) where
  dim_le H hH := by
    rw [suspendedComplex_skeletonLT K _ (Nat.succ_ne_zero _)]
    rcases mem_isotropyTypes_iteratedSuspension.1 hH with h1 | ⟨rfl, hX⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1)]
      have h := stabilizer_subset_iteratedSuspension K (𝔖 := {L | H ≤ L}) (m := n H + 1)
        (fun x hx ↦ A.dim_le H h1 fun g ↦ hx g.2) (k + 2)
      rw [show n H + 1 + (k + 2) + 1 = n H + (k + 2) + 1 + 1 by omega] at h
      exact fun z hz ↦ h fun g hg ↦ hz ⟨g, hg⟩
    · rw [suspendedDimension_of_isEmpty hX]
      have h := stabilizer_subset_iteratedSuspension K (𝔖 := {L | (⊤ : Subgroup G) ≤ L}) (m := 0)
        (fun x hx ↦ (hX.false ⟨x, fun g ↦ hx g.2⟩).elim) (k + 2)
      rw [Nat.zero_add] at h
      exact fun z hz ↦ h fun g hg ↦ hz ⟨g, hg⟩
  nonempty H _ := ⟨⟨_, fun g ↦ (TopComb.iteratedSuspension G Y (k + 2)).smul_base g⟩⟩
  connected H hH j hj y := by
    rcases mem_isotropyTypes_iteratedSuspension.1 hH with h1 | ⟨rfl, hX⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1)] at hj
      exact (isConnBelow_iteratedSuspension Y H (A.isConnBelow h1) (k + 2)).2 y j hj
    · rw [suspendedDimension_of_isEmpty hX] at hj
      exact (isConnBelow_iteratedSuspension_of_any Y ⊤ (k + 2)).2 y j hj
  cohomology H hH _ := by
    rcases mem_hopfSupport_iteratedSuspension A.toHopfAssumptions hH with h1 | ⟨rfl, hX, -⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
      rcases Nat.eq_zero_or_pos (n H) with h0 | h0
      · obtain ⟨o⟩ := A.cohomology_zero H h1 h0
        rw [h0, Nat.zero_add]
        exact ⟨o.iterated (k + 2)⟩
      · obtain ⟨o⟩ := A.cohomology H h1 h0
        exact ⟨o.iteratedSuspension h0 (k + 2)⟩
    · rw [suspendedDimension_of_isEmpty hX]
      exact nonempty_orientation_of_isEmpty hX k
  homotopy_equiv H hH m hm y := by
    rcases mem_hopfSupport_iteratedSuspension A.toHopfAssumptions hH with h1 | ⟨rfl, hX, hY⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)] at hm
      rcases Nat.eq_zero_or_pos (n H) with h0 | h0
      · obtain rfl : m = k + 2 := by omega
        exact nonempty_homotopyEquiv_of_card_components (A.components H h1 h0) (k + 1) y
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h0
        rw [Nat.zero_add] at hj
        obtain ⟨z⟩ := A.nonempty H h1.1
        have h2 := A.isConnBelow h1.1
        rw [hj] at h2
        obtain rfl : m = j + (k + 2) + 1 := by omega
        exact nonempty_homotopyEquiv_iteratedSuspension h2 z (A.homotopy_equiv H h1 j hj z)
          (k + 2) y
    · rw [suspendedDimension_of_isEmpty hX] at hm
      obtain rfl : m = k + 1 := by omega
      exact nonempty_homotopyEquiv_of_isEmpty hY k y
  behaviour H hH _ := by
    rcases mem_hopfSupport_iteratedSuspension A.toHopfAssumptions hH with h1 | ⟨rfl, hX, hY⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
      rcases Nat.eq_zero_or_pos (n H) with h0 | h0
      · obtain ⟨φ, hφ⟩ := A.behaviour_zero H h1 h0
        rw [h0, Nat.zero_add]
        refine ⟨((reducedIteratedIso Y H (k + 2)).symm.trans φ).trans
          (reducedIteratedIso X H (k + 2)), fun w v ↦ ?_⟩
        obtain ⟨v, rfl⟩ := (reducedIteratedIso Y H (k + 2)).surjective v
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        refine Eq.trans ?_ (reducedIteratedIso_translation X H w (k + 2) (φ v)).symm
        refine congrArg _ (Eq.trans ?_ (hφ w v))
        refine congrArg φ ?_
        rw [LinearEquiv.symm_apply_eq]
        exact reducedIteratedIso_translation Y H w (k + 2) v
      · obtain ⟨φ, hφ⟩ := A.behaviour H h1 h0
        refine ⟨((iteratedSuspensionIso Y H h0 (k + 2)).symm.trans φ).trans
          (iteratedSuspensionIso X H h0 (k + 2)), fun w v ↦ ?_⟩
        obtain ⟨v, rfl⟩ := (iteratedSuspensionIso Y H h0 (k + 2)).surjective v
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        refine Eq.trans ?_ (iteratedSuspensionIso_translation X H h0 w (k + 2) (φ v)).symm
        refine congrArg _ (Eq.trans ?_ (hφ w v))
        refine congrArg φ ?_
        rw [LinearEquiv.symm_apply_eq]
        exact iteratedSuspensionIso_translation Y H h0 w (k + 2) v
    · rw [suspendedDimension_of_isEmpty hX]
      obtain ⟨oX⟩ := nonempty_orientation_of_isEmpty hX k
      obtain ⟨oY⟩ := nonempty_orientation_of_isEmpty hY k
      refine ⟨oY.trans oX.symm, fun w v ↦ ?_⟩
      rw [translation_top, translation_top, integralPullback_id, integralPullback_id]
  cohomology_zero H _ h := absurd h (suspendedDimension_pos n (k + 1) H).ne'
  components H _ h := absurd h (suspendedDimension_pos n (k + 1) H).ne'
  behaviour_zero H _ h := absurd h (suspendedDimension_pos n (k + 1) H).ne'

/-- **The set `φ(G, Σᵏ(σX), Σᵏ(σY))`**, `k ≥ 2`, is the union of `φ(G, X, Y)` and, in the case
`X^G = Y^G = ∅`, of `{G}`. The groups `K` with `n(K) = 0` are included. -/
theorem mem_hopfSupport_iteratedSuspension_iff (A : ZeroHopfAssumptions K Y n) (k : ℕ)
    (H : Subgroup G) :
    H ∈ hopfSupport (TopComb.iteratedSuspension G X (k + 2)).carrier
        (TopComb.iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) ↔
      H ∈ hopfSupport X Y n ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X) ∧
        IsEmpty (MulAction.fixedPoints H Y)) := by
  refine ⟨mem_hopfSupport_iteratedSuspension A.toHopfAssumptions, ?_⟩
  let y : MulAction.fixedPoints H (TopComb.iteratedSuspension G Y (k + 2)).carrier :=
    ⟨_, fun g ↦ (TopComb.iteratedSuspension G Y (k + 2)).smul_base g⟩
  rintro (h1 | ⟨rfl, hX, hY⟩)
  · refine ⟨mem_isotropyTypes_iteratedSuspension.2 (.inl h1.1), y, ?_⟩
    rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
    rcases Nat.eq_zero_or_pos (n H) with h0 | h0
    · obtain ⟨e⟩ := nonempty_homotopyEquiv_of_card_components (A.components H h1 h0) (k + 1) y
      rw [h0, Nat.zero_add]
      exact e.toEquiv.nontrivial
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h0
      rw [Nat.zero_add] at hj
      obtain ⟨z⟩ := A.nonempty H h1.1
      have h2 := A.isConnBelow h1.1
      rw [hj] at h2 ⊢
      obtain ⟨e⟩ := nonempty_homotopyEquiv_iteratedSuspension h2 z
        (A.homotopy_equiv H h1 j hj z) (k + 2) y
      rw [show j + 1 + (k + 2) + 1 = j + (k + 2) + 2 by omega]
      exact e.toEquiv.nontrivial
  · refine ⟨mem_isotropyTypes_iteratedSuspension.2 (.inr ⟨rfl, hX⟩), y, ?_⟩
    rw [suspendedDimension_of_isEmpty hX]
    obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isEmpty hY k y
    exact e.toEquiv.nontrivial

end ZeroHopfAssumptions

end TopComb
