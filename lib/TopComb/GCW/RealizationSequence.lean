module

public import TopComb.GCW.RealizationRelative

/-!
# The exact sequence on equivariant homotopy classes

The quotient of maps on the n-skeleton by homotopy on the lower skeleton
is canonically equivalent to the range of restriction on equivariant homotopy
classes. This gives the obstruction sequence with that range as its middle term.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (Y : Type) [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- Equivariant homotopy of maps on the n-skeleton, with the homotopy free
to move on the base. -/
def skeletalSetoid (n : ℕ) : Setoid (SkeletonGMap K (Y := Y) n) where
  r a b := ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F
  iseqv := {
    refl := fun a ↦ ⟨.refl _, fun γ _ x ↦ a.map_smul γ x⟩
    symm := fun ⟨F, hF⟩ ↦ ⟨F.symm, fun γ t x ↦ hF γ (unitInterval.symm t) x⟩
    trans := by
      rintro a b c ⟨F, hF⟩ ⟨H, hH⟩
      refine ⟨F.trans H, ?_⟩
      intro γ t x
      rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      split_ifs
      exacts [hF γ _ x, hH γ _ x] }

/-- Equivariant homotopy classes of maps from the n-skeleton to Y. -/
abbrev SkeletalClasses (n : ℕ) := Quotient (K.skeletalSetoid Y n)

/-- Restriction from the next skeleton on equivariant homotopy classes. -/
def skeletalRestriction (n : ℕ) : K.SkeletalClasses Y (n + 1) → K.SkeletalClasses Y n :=
  Quotient.lift (fun a ↦ Quotient.mk (K.skeletalSetoid Y n) a.restrictSucc)
    (fun _ _ ⟨F, hF⟩ ↦ Quotient.sound (show ∃ _, _ from
      ⟨(SkeletonGMap.restrictHomotopy F hF).homotopy,
        (SkeletonGMap.restrictHomotopy F hF).map_smul⟩))

/-- View a class in the middle term as a point of the range of restriction. -/
def toRestrictionRange (n : ℕ) :
    K.RestrictionImage Y (n + 1) → range (K.skeletalRestriction Y n) :=
  Quotient.lift
    (fun a ↦ ⟨Quotient.mk (K.skeletalSetoid Y n) a.restrictSucc,
      Quotient.mk (K.skeletalSetoid Y (n + 1)) a, rfl⟩)
    (fun _ _ ⟨k⟩ ↦ Subtype.ext (Quotient.sound (show ∃ _, _ from ⟨k.homotopy, k.map_smul⟩)))

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] [ContinuousSMul G X] in
theorem toRestrictionRange_bijective (n : ℕ) : Function.Bijective (K.toRestrictionRange Y n) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro a b he
    have e : (K.skeletalSetoid Y n).r a.restrictSucc b.restrictSucc :=
      Quotient.exact (congrArg Subtype.val he)
    obtain ⟨F, hF⟩ := e
    exact Quotient.sound (show Nonempty (a.BelowHomotopy b) from ⟨⟨F, hF⟩⟩)
  · rintro ⟨_, y, rfl⟩
    refine Quotient.inductionOn y ?_
    intro a
    exact ⟨Quotient.mk _ a, rfl⟩

/-- Identify the middle term of the obstruction sequence with the literal range
of the restriction map on homotopy classes. -/
def restrictionRangeEquiv (n : ℕ) :
    K.RestrictionImage Y (n + 1) ≃ range (K.skeletalRestriction Y n) :=
  Equiv.ofBijective _ (K.toRestrictionRange_bijective Y n)

/-- Restrict twice, retaining the factorization through the intermediate skeleton. -/
def restrictionToRange (n : ℕ) :
    K.SkeletalClasses Y (n + 2) → range (K.skeletalRestriction Y n) :=
  fun q ↦ ⟨K.skeletalRestriction Y n (K.skeletalRestriction Y (n + 1) q), _, rfl⟩

/-- The homological obstruction on the range of restriction. -/
def obstructionOnRange (n : ℕ) :
    range (K.skeletalRestriction Y n) →
      K.cellularCohomology ℤ (homologyRep G ℤ Y (n + 1)) (n + 2) :=
  fun q ↦ K.obstructionOnImage ℤ Y (n + 1) ((K.restrictionRangeEquiv Y n).symm q)

/-- The value of the obstruction on the restriction of an equivariant map. -/
theorem obstructionOnRange_restriction {n : ℕ} (a : SkeletonGMap K (Y := Y) (n + 1)) :
    K.obstructionOnRange Y n
      ⟨Quotient.mk _ a.restrictSucc, Quotient.mk _ a, rfl⟩ = K.obstructionClass ℤ a := by
  change K.obstructionOnImage ℤ Y (n + 1)
    ((K.restrictionRangeEquiv Y n).symm ((K.restrictionRangeEquiv Y n)
      (Quotient.mk (K.belowSetoid Y (n + 1)) a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **II(3.10)** as a statement about the image of restriction on homotopy classes. -/
theorem obstructionOnRange_exact [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (hn : ∀ j, K.isotropy (m + 2) j = ⊥) (hs : ∀ j, K.isotropy (m + 3) j = ⊥)
    (q : range (K.skeletalRestriction Y (m + 1))) :
    K.obstructionOnRange Y (m + 1) q = 0 ↔ q ∈ range (K.restrictionToRange Y (m + 1)) := by
  unfold obstructionOnRange
  rw [obstructionOnImage_exact hY hn hs]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Quotient.mk _ b, (K.restrictionRangeEquiv Y (m + 1)).eq_symm_apply.mp hb⟩
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y ?_
    intro b
    exact ⟨b, (K.restrictionRangeEquiv Y (m + 1)).eq_symm_apply.mpr rfl⟩

end TopComb.RelGCWComplex
