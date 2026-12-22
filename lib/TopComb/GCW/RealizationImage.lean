module

public import TopComb.GCW.RealizationRestriction

/-!
# Classification on a complex with higher-dimensional cells

Use representatives on the n-skeleton extending over the (n+1)-skeleton. Their
differences are cocycles on the original complex. Restriction to the n-skeleton
detects equality of classes. Conversely, a map realizing a cocycle against an
extendable map again extends. This describes precisely which homotopy classes
on the n-skeleton are classified by the cohomology of the whole complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex.SkeletonGMap

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ} {a b : SkeletonGMap K (Y := Y) n}

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] in
/-- Passing to the n-skeleton as a relative complex preserves and reflects
relative homotopy of maps on that skeleton. -/
theorem homotopicRel_truncation_iff :
    (a.precomp (K.truncationMap n)).HomotopicRel (b.precomp (K.truncationMap n)) ↔
      a.HomotopicRel b := by
  constructor
  · rintro ⟨F, hF, hf⟩
    let g : C(K.skeletonLT (n + 1), (K.truncated n).skeletonLT (n + 1)) :=
      ⟨inclusion (K.truncated_full n), continuous_inclusion _⟩
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩
  · rintro ⟨F, hF, hf⟩
    let g := (K.truncationMap n).onSkeletonLT (n + 1)
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩

/-- A map on the n-skeleton is extendable if it extends over the next skeleton. -/
def Extendable (a : SkeletonGMap K (Y := Y) n) : Prop :=
  ∃ b : SkeletonGMap K (Y := Y) (n + 1), ∀ x : K.skeletonLT (n + 1),
    b.toFun ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩ = a.toFun x

theorem Extendable.obstruction_zero (ha : a.Extendable) : K.obstructionCochain ℤ a = 0 := by
  obtain ⟨b, hb⟩ := ha
  exact K.obstructionCochain_eq_zero_of_extends ℤ a b.toFun hb

namespace BelowHomotopy

/-- A difference between extendable maps is closed on the entire complex. -/
theorem difference_closed (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    (K.cellularCochains ℤ (homologyRep G ℤ Y n)).d n (n + 1) (k.difference ℤ) = 0 := by
  change (K.cellularChains ℤ).d (n + 1) n ≫ k.difference ℤ = 0
  rw [k.coboundary_difference ℤ, ha.obstruction_zero, hb.obstruction_zero, sub_zero]

/-- The difference class in the cohomology of the original complex. -/
def gammaExtended (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y n) n :=
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
  L.homologyπ n (L.moduleCatCyclesMk (n := n) (k.difference ℤ) (n + 1) (by simp)
    (k.difference_closed ha hb))

/-- Restriction of the class to the n-skeleton. -/
theorem gammaExtended_restrict (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    cellularCohomologyMap ℤ (K.truncationMap n) (homologyRep G ℤ Y n) n
      (k.gammaExtended ha hb) =
        (k.precomp (K.truncationMap n)).gamma (K.truncated_full n) := by
  unfold cellularCohomologyMap gammaExtended gamma
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, iCycles_cycle]
  exact (k.difference_precomp _).symm

end BelowHomotopy

/-- Homotopy classes of extensions of a given base map which are extendable
over the next skeleton, with homotopies taken on the n-skeleton. -/
def extendableSetoid (a : SkeletonGMap K (Y := Y) n) :
    Setoid {b : SkeletonGMap K (Y := Y) n // b.baseMap = a.baseMap ∧ b.Extendable} where
  r b c := b.1.HomotopicRel c.1
  iseqv := ⟨fun b ↦ .refl b.1, fun h ↦ HomotopicRel.symm h, fun h h' ↦ HomotopicRel.trans h h'⟩

abbrev ExtendableClasses (a : SkeletonGMap K (Y := Y) n) := Quotient a.extendableSetoid

section Image

variable [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b c : SkeletonGMap K (Y := Y) (m + 2)}

include hY hfree

/-- Compute the difference against a fixed extendable map by a lower homotopy
relative to the base. -/
def imageDifference (ha : a.Extendable) (hb : b.Extendable) (e : a.baseMap = b.baseMap) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2) :=
  (K.exists_belowHomotopy_rel hfree hY a b e).choose.gammaExtended ha hb

theorem imageDifference_restrict (ha : a.Extendable) (hb : b.Extendable)
    (e : a.baseMap = b.baseMap) :
    cellularCohomologyMap ℤ (K.truncationMap (m + 2)) (homologyRep G ℤ Y (m + 2)) (m + 2)
      (imageDifference hY hfree ha hb e) =
    gammaRel hY (K.truncated_free hfree (m + 2)) (K.truncated_full (m + 2))
      (a := a.precomp (K.truncationMap (m + 2))) (b := b.precomp (K.truncationMap (m + 2))) e := by
  let he := K.exists_belowHomotopy_rel hfree hY a b e
  refine (he.choose.gammaExtended_restrict ha hb).trans ?_
  exact (gammaRel_eq hY (K.truncated_free hfree _) (K.truncated_full _) _
    (he.choose.precomp (K.truncationMap (m + 2))) (fun t x ↦ he.choose_spec t x)).symm

theorem imageDifference_eq_iff (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable)
    (e : a.baseMap = b.baseMap) (e' : a.baseMap = c.baseMap) :
    imageDifference hY hfree ha hb e = imageDifference hY hfree ha hc e' ↔ b.HomotopicRel c := by
  erw [← (K.injective_truncationMap (homologyRep G ℤ Y (m + 2)) (m + 1)).eq_iff,
    imageDifference_restrict, imageDifference_restrict, gammaRel_eq_iff,
    homotopicRel_truncation_iff]

/-- Classification map from relative homotopy classes of extendable maps. -/
def imageClassification (ha : a.Extendable) :
    a.ExtendableClasses → K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2) :=
  Quotient.lift (fun b ↦ imageDifference hY hfree ha b.2.2 b.2.1.symm)
    (fun _ _ h ↦ (imageDifference_eq_iff hY hfree _ _ _ _ _).2 h)

/-- **II(3.17), extendable classes on any relative complex.** Fix an extendable
map on the n-skeleton. Its relative difference identifies the classes of extendable
maps relative to the base with the degree-n cohomology of the whole complex. -/
theorem imageClassification_bijective (ha : a.Extendable) :
    Function.Bijective (imageClassification hY hfree ha) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro b c h
    exact Quotient.sound ((imageDifference_eq_iff hY hfree ha b.2.2 c.2.2
      b.2.1.symm c.2.1.symm).1 h)
  · intro v
    let L := K.cellularCochains ℤ (homologyRep G ℤ Y (m + 2))
    obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 2) v
    obtain ⟨b, e, hd⟩ := realize_difference_right hY (K.isotropy_eq_bot_of_free hfree _) a
      (L.iCycles (m + 2) z)
    have hc : K.obstructionCochain ℤ b = 0 := by
      have hs := K.obstructionCochain_sub_eq ℤ a b e
      rw [ha.obstruction_zero, hd, zero_sub] at hs
      exact neg_eq_zero.mp (hs.trans (L.moduleCat_d_iCycles_apply _ (m + 3) z))
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hb : b.Extendable := K.exists_extend_of_obstructionCochain_eq_zero
      (y₀ := y) (fun i hi ↦ hY i hi y) (K.isotropy_eq_bot_of_free hfree _) b hc
    have eb : a.baseMap = b.baseMap := ContinuousMap.ext
      fun x ↦ e _ (K.base_subset_skeletonLT _ x.2)
    let k := BelowHomotopy.constant e
    have hk : k.gammaExtended ha hb = L.homologyπ (m + 2) z := by
      unfold BelowHomotopy.gammaExtended
      dsimp only
      congr 1
      apply L.moduleCat_iCycles_injective
      erw [L.iCycles_moduleCatCyclesMk, BelowHomotopy.difference_constant]
      exact hd
    refine ⟨Quotient.mk a.extendableSetoid ⟨b, eb.symm, hb⟩, ?_⟩
    change imageDifference hY hfree ha hb eb = _
    rw [← hk]
    apply K.injective_truncationMap _ (m + 1)
    rw [imageDifference_restrict, k.gammaExtended_restrict]
    exact gammaRel_eq hY (K.truncated_free hfree _) (K.truncated_full _) _
      (k.precomp _) (fun _ _ ↦ rfl)

end Image

end TopComb.RelGCWComplex.SkeletonGMap
