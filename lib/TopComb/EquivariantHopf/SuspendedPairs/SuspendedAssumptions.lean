module

public import TopComb.EquivariantHopf.SuspendedPairs.EmptyFixedSets
public import TopComb.EquivariantHopf.SuspendedPairs.SuspensionHomology

/-!
# The assumptions of the equivariant Hopf theorem for suspensions

T. tom Dieck, *Transformation Groups*, p. 129. Let `G` be a finite group, `X` a `G`-complex and `Y`
a `G`-space which satisfy the assumptions II(4.10) with the dimensions `n(K)`. Then the suspensions
`Σᵏ(σX)` and `Σᵏ(σY)`, `k ≥ 2`, satisfy II(4.10) again
(`TopComb.HopfAssumptions.iteratedSuspension`). The dimensions are `n(K) + k + 1`; if `X^G = ∅`,
the group `G` is a new isotropy group with dimension `k`, in accordance with `dim ∅ = -1`
(`TopComb.suspendedDimension`).

* `TopComb.mem_hopfSupport_iteratedSuspension`: the groups in `φ(G, Σᵏ(σX), Σᵏ(σY))` are those in
  `φ(G, X, Y)` and, if `X^G = Y^G = ∅`, the group `G`.
* `TopComb.iteratedSuspensionIso_translation`: the suspension isomorphism is an isomorphism of
  `WH`-modules.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopologicalSpace

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### The action of the normalizer quotient -/

section Translation

variable [DiscreteTopology G]

/-- The suspension isomorphism is compatible with the translations by elements of `WH`. -/
theorem WellPointedGSpace.fixedSuspensionIso_translation (A : WellPointedGSpace G) (H : Subgroup G)
    {k : ℕ} (hk : 0 < k) (w : NormalizerQuotient H)
    (v : integralCohomology (MulAction.fixedPoints H A.carrier) k) :
    integralPullback (translation (MulAction.fixedPoints H A.suspension.carrier) w) (k + 1)
        (A.fixedSuspensionIso H hk v) =
      A.fixedSuspensionIso H hk
        (integralPullback (translation (MulAction.fixedPoints H A.carrier) w) k v) := by
  refine (bijective_integralPullback (GSuspension.collapseEquiv A.wellPointing H) (k + 1)).1 ?_
  refine Eq.trans ?_ (A.integralPullback_fixedSuspensionIso H hk _).symm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  have h1 := GUSuspension.fixedSuspensionIso_natural (X := A.carrier) (H := H) (K := H) hk
    (translation (MulAction.fixedPoints H (GUSuspension A.carrier)) (g : NormalizerQuotient H))
    (translation (MulAction.fixedPoints H A.carrier) (g : NormalizerQuotient H))
    (fun z ↦ GUSuspension.height_smul (g : G) z.1) (fun _ _ ↦ rfl) v
  rw [← h1, ← A.integralPullback_fixedSuspensionIso H hk v]
  refine ((integralPullback_comp _ _ _ _).symm.trans ?_).trans (integralPullback_comp _ _ _ _)
  refine congrArg (fun F ↦ integralPullback F (k + 1) _) (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  exact ((GSuspension.collapse A.smul_base).2 (g : G) z.1).symm

variable (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (H : Subgroup G)

/-- **The suspension isomorphism** `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺ⁿ⁺¹((Σⁿ(σX))^H; ℤ)` is an isomorphism of
`WH`-modules. -/
theorem iteratedSuspensionIso_translation {k : ℕ} (hk : 0 < k) (w : NormalizerQuotient H) :
    ∀ (n : ℕ) (v : integralCohomology (MulAction.fixedPoints H X) k),
    integralPullback (translation
        (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) w) (k + n + 1)
        (iteratedSuspensionIso X H hk n v) =
      iteratedSuspensionIso X H hk n
        (integralPullback (translation (MulAction.fixedPoints H X) w) k v)
  | 0, v => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact GUSuspension.fixedSuspensionIso_natural (X := X) (H := H) (K := H) hk
      (translation (MulAction.fixedPoints H (GUSuspension X)) (g : NormalizerQuotient H))
      (translation (MulAction.fixedPoints H X) (g : NormalizerQuotient H))
      (fun z ↦ GUSuspension.height_smul (g : G) z.1) (fun _ _ ↦ rfl) v
  | n + 1, v => ((iteratedSuspension G X n).fixedSuspensionIso_translation H (k + n).succ_pos w
      (iteratedSuspensionIso X H hk n v)).trans
        (congrArg _ (iteratedSuspensionIso_translation hk w n v))

variable {X} in
/-- The group `WG` acts trivially on the fixed set of `G`. -/
theorem translation_top (w : NormalizerQuotient (⊤ : Subgroup G)) :
    translation (MulAction.fixedPoints (⊤ : Subgroup G) X) w = ContinuousMap.id _ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  exact ContinuousMap.ext fun x ↦ Subtype.ext (x.2 ⟨(g : G), trivial⟩)

end Translation

/-! ### The dimensions and the isotropy groups -/

section Support

variable (X : Type) [MulAction G X]

open Classical in
/-- The dimensions of the fixed sets of `Σᵏ(σX)` if those of `X` are `n(H)`: the number
`n(H) + k + 1` for `X^H ≠ ∅`, and `k` for `X^H = ∅`. -/
def suspendedDimension (n : Subgroup G → ℕ) (k : ℕ) (H : Subgroup G) : ℕ :=
  if IsEmpty (MulAction.fixedPoints H X) then k else n H + k + 1

variable {X} {n : Subgroup G → ℕ} {H : Subgroup G}

omit [TopologicalSpace G] in
theorem suspendedDimension_of_isEmpty (h : IsEmpty (MulAction.fixedPoints H X)) (k : ℕ) :
    suspendedDimension X n k H = k := ite_eq_left h

omit [TopologicalSpace G] in
theorem suspendedDimension_of_nonempty (h : Nonempty (MulAction.fixedPoints H X)) (k : ℕ) :
    suspendedDimension X n k H = n H + k + 1 := ite_eq_right (not_isEmpty_iff.2 h)

omit [TopologicalSpace G] in
theorem nonempty_fixedPoints_of_mem_isotropyTypes (h : H ∈ isotropyTypes G X) :
    Nonempty (MulAction.fixedPoints H X) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨⟨x, fun g ↦ g.2⟩⟩

variable [LocallyCompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **The isotropy groups of `Σᵏ(σX)`** (tom Dieck, p. 129): besides those of `X` there is only the
group `G`, in the case `X^G = ∅`. -/
theorem mem_isotropyTypes_iteratedSuspension {k : ℕ} :
    H ∈ isotropyTypes G (iteratedSuspension G X k).carrier ↔
      H ∈ isotropyTypes G X ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X)) := by
  rw [isotropyTypes_iteratedSuspension]
  constructor
  · rintro (rfl | h)
    · by_cases hX : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup G) X)
      · exact .inr ⟨rfl, hX⟩
      · obtain ⟨x⟩ := not_isEmpty_iff.1 hX
        exact .inl ⟨x, eq_top_iff.2 fun g hg ↦ x.2 ⟨g, hg⟩⟩
    · exact .inl h
  · rintro (h | ⟨rfl, -⟩)
    exacts [.inr h, .inl rfl]

end Support

section Assumptions

variable [DiscreteTopology G] {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : Subgroup G → ℕ}
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G}

theorem HopfAssumptions.isConnBelow (A : HopfAssumptions K Y n) (hH : H ∈ isotropyTypes G X) :
    IsConnBelow (n H) (MulAction.fixedPoints H Y) :=
  ⟨A.nonempty H hH, fun y k hk ↦ A.connected H hH k hk y⟩

/-- **The set `φ(G, Σᵏ(σX), Σᵏ(σY))`** is contained in the union of `φ(G, X, Y)` and, in the case
`X^G = Y^G = ∅`, of `{G}`. -/
theorem mem_hopfSupport_iteratedSuspension (A : HopfAssumptions K Y n) {k : ℕ}
    (h : H ∈ hopfSupport (iteratedSuspension G X k).carrier (iteratedSuspension G Y k).carrier
      (suspendedDimension X n k)) :
    H ∈ hopfSupport X Y n ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X) ∧
      IsEmpty (MulAction.fixedPoints H Y)) := by
  obtain ⟨h1, y, hy⟩ := h
  rcases mem_isotropyTypes_iteratedSuspension.1 h1 with h1 | ⟨rfl, hX⟩
  · refine .inl ⟨h1, ?_⟩
    by_contra hc
    rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1)] at hy
    have h2 : IsConnBelow (n H + 1) (MulAction.fixedPoints H Y) := by
      refine ⟨A.nonempty H h1, fun z j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact A.connected H h1 j hj z
      · exact not_nontrivial_iff_subsingleton.1 fun hz ↦ hc ⟨z, hz⟩
    have h3 := isConnBelow_iteratedSuspension Y H h2 k
    exact not_subsingleton _ (h3.2 y (n H + k + 1) (by omega))
  · refine .inr ⟨rfl, hX, ?_⟩
    by_contra hc
    rw [suspendedDimension_of_isEmpty hX] at hy
    have h3 := isConnBelow_iteratedSuspension Y ⊤
      ((isConnBelow_zero _).2 (not_isEmpty_iff.1 hc)) k
    exact not_subsingleton _ (h3.2 y k (by omega))

variable (K) in
/-- **The iterated suspension** `Σᵏ⁺¹(σX)` of a `G`-complex `X` is a `G`-complex. -/
abbrev suspendedComplex (k : ℕ) :
    RelGCWComplex.{0, 0} G (univ : Set (iteratedSuspension G X (k + 1)).carrier) ∅ :=
  GSuspension.complex (iteratedSuspension G X k).smul_base (iteratedSuspensionComplex K k)

variable (K) in
theorem suspendedComplex_skeletonLT (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (suspendedComplex K k).skeletonLT m = (iteratedSuspensionComplex K (k + 1)).skeletonLT m :=
  ite_eq_right hm

/-- **The assumptions II(4.10) for the suspensions** (tom Dieck, p. 129). If `X` and `Y` satisfy the
assumptions II(4.10), with `n(K) > 0` for the groups in `φ(G, X, Y)`, then `Σᵏ(σX)` and `Σᵏ(σY)`,
`k ≥ 2`, satisfy these assumptions, with the dimensions `n(K) + k + 1`, and `k` for `K = G` if
`X^G = ∅`. -/
theorem HopfAssumptions.iteratedSuspension (A : HopfAssumptions K Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) :
    HopfAssumptions (suspendedComplex K (k + 1)) (TopComb.iteratedSuspension G Y (k + 2)).carrier
      (suspendedDimension X n (k + 2)) where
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
    rcases mem_hopfSupport_iteratedSuspension A hH with h1 | ⟨rfl, hX, -⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
      obtain ⟨o⟩ := A.cohomology H h1 (h0 H h1)
      exact ⟨o.iteratedSuspension (h0 H h1) (k + 2)⟩
    · rw [suspendedDimension_of_isEmpty hX]
      exact nonempty_orientation_of_isEmpty hX k
  homotopy_equiv H hH m hm y := by
    rcases mem_hopfSupport_iteratedSuspension A hH with h1 | ⟨rfl, hX, hY⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)] at hm
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (h0 H h1)
      rw [Nat.zero_add] at hj
      obtain ⟨z⟩ := A.nonempty H h1.1
      have h2 := A.isConnBelow h1.1
      rw [hj] at h2
      obtain rfl : m = j + (k + 2) + 1 := by omega
      exact nonempty_homotopyEquiv_iteratedSuspension h2 z (A.homotopy_equiv H h1 j hj z) (k + 2) y
    · rw [suspendedDimension_of_isEmpty hX] at hm
      obtain rfl : m = k + 1 := by omega
      exact nonempty_homotopyEquiv_of_isEmpty hY k y
  behaviour H hH _ := by
    rcases mem_hopfSupport_iteratedSuspension A hH with h1 | ⟨rfl, hX, hY⟩
    · rw [suspendedDimension_of_nonempty (nonempty_fixedPoints_of_mem_isotropyTypes h1.1)]
      obtain ⟨φ, hφ⟩ := A.behaviour H h1 (h0 H h1)
      refine ⟨((iteratedSuspensionIso Y H (h0 H h1) (k + 2)).symm.trans φ).trans
        (iteratedSuspensionIso X H (h0 H h1) (k + 2)), fun w v ↦ ?_⟩
      obtain ⟨v, rfl⟩ := (iteratedSuspensionIso Y H (h0 H h1) (k + 2)).surjective v
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      refine Eq.trans ?_ (iteratedSuspensionIso_translation X H (h0 H h1) w (k + 2) (φ v)).symm
      refine congrArg _ (Eq.trans ?_ (hφ w v))
      refine congrArg φ ?_
      rw [LinearEquiv.symm_apply_eq]
      exact iteratedSuspensionIso_translation Y H (h0 H h1) w (k + 2) v
    · rw [suspendedDimension_of_isEmpty hX]
      obtain ⟨oX⟩ := nonempty_orientation_of_isEmpty hX k
      obtain ⟨oY⟩ := nonempty_orientation_of_isEmpty hY k
      refine ⟨oY.trans oX.symm, fun w v ↦ ?_⟩
      rw [translation_top, translation_top, integralPullback_id, integralPullback_id]

end Assumptions

end TopComb
