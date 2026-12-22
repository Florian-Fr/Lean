module

public import TopComb.GCW.RealizationExact
public import TopComb.GCW.DifferenceSuspension

/-!
# The class of a homotopy difference

For a relative complex of dimension at most n the difference cochain is a cocycle.
We record its class in degree n and the identities which descend directly from the
difference on cochains. The suspension formula identifies equality of these classes
with equality of obstruction classes on the cylinder.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

namespace SkeletonGMap.BelowHomotopy

variable {a b c : SkeletonGMap K (Y := Y) n}

/-- The cylinder cochain has a primitive exactly when its signed pullback does. -/
theorem coboundary_iff_suspension {M : Rep ℤ G}
    (u : (K.cylinder.cellularChains ℤ).X (n + 2) ⟶ M) :
    (∃ v : (K.cellularChains ℤ).X n ⟶ M,
      (K.cellularChains ℤ).d (n + 1) n ≫ v = -((K.cellularSuspensionIso ℤ (n + 1)).hom ≫ u)) ↔
    ∃ w : (K.cylinder.cellularChains ℤ).X (n + 1) ⟶ M,
      (K.cylinder.cellularChains ℤ).d (n + 2) (n + 1) ≫ w = u := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(K.cellularSuspensionIso ℤ n).inv ≫ v, ?_⟩
    rw [← cancel_epi (K.cellularSuspensionIso ℤ (n + 1)).hom, ← Category.assoc,
      K.cellularSuspensionIso_d, Preadditive.neg_comp, Category.assoc,
      Iso.hom_inv_id_assoc, hv, neg_neg]
  · rintro ⟨w, rfl⟩
    exact ⟨(K.cellularSuspensionIso ℤ n).hom ≫ w, by
      rw [← Category.assoc (K.cellularSuspensionIso ℤ (n + 1)).hom,
        K.cellularSuspensionIso_d, Preadditive.neg_comp, neg_neg, Category.assoc]⟩

/-- The obstruction cochain vanishes on a map defined on the whole complex. -/
theorem obstruction_eq_zero (hX : C ⊆ K.skeletonLT (n + 1))
    (a : SkeletonGMap K (Y := Y) n) : K.obstructionCochain ℤ a = 0 :=
  K.obstructionCochain_eq_zero_of_extends ℤ a
    (a.toFun.comp ⟨Set.inclusion ((K.skeletonLT_subset (n + 2)).trans hX),
      continuous_inclusion _⟩) (fun _ ↦ rfl)

/-- For a complex of dimension at most n, any difference is a cocycle. -/
theorem difference_isCycle (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    (K.cellularCochains ℤ (homologyRep G ℤ Y n)).d n (n + 1) (k.difference ℤ) = 0 := by
  change (K.cellularChains ℤ).d (n + 1) n ≫ k.difference ℤ = 0
  rw [k.coboundary_difference ℤ, obstruction_eq_zero hX a, obstruction_eq_zero hX b, sub_zero]

/-- The difference as an equivariant cellular cocycle. -/
def cycle (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    (K.cellularCochains ℤ (homologyRep G ℤ Y n)).cycles n :=
  (K.cellularCochains ℤ (homologyRep G ℤ Y n)).moduleCatCyclesMk
    (n := n) (k.difference ℤ) (n + 1) (by simp) (k.difference_isCycle hX)

theorem iCycles_cycle (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    (K.cellularCochains ℤ (homologyRep G ℤ Y n)).iCycles n (k.cycle hX) = k.difference ℤ := by
  unfold cycle
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The class of the difference. A homotopy on the lower skeleton specifies
the cochain representative of the obstruction to extending the base homotopy. -/
def gamma (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y n) n :=
  (K.cellularCochains ℤ (homologyRep G ℤ Y n)).homologyπ n (k.cycle hX)

theorem gamma_zero_of_difference_zero (k : a.BelowHomotopy b)
    (hX : C ⊆ K.skeletonLT (n + 1)) (hz : k.difference ℤ = 0) :
    k.gamma hX = 0 := by
  have he : k.cycle hX = 0 := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    erw [k.iCycles_cycle hX, hz, map_zero]
    rfl
  unfold gamma
  rw [he]
  exact map_zero _

theorem gamma_refl (a : SkeletonGMap K (Y := Y) n) (hX : C ⊆ K.skeletonLT (n + 1)) :
    (constant (a := a) (b := a) (fun _ _ ↦ rfl)).gamma hX = 0 :=
  gamma_zero_of_difference_zero _ hX (difference_refl ℤ a)

theorem gamma_symm (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    k.symm.gamma hX = -k.gamma hX := by
  have he : k.symm.cycle hX = -k.cycle hX := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    erw [map_neg, iCycles_cycle, iCycles_cycle, k.difference_symm ℤ]
    rfl
  unfold gamma
  rw [he]
  exact map_neg _ _

theorem gamma_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (hX : C ⊆ K.skeletonLT (n + 1)) :
    (k.trans l).gamma hX = k.gamma hX + l.gamma hX := by
  have he : (k.trans l).cycle hX = k.cycle hX + l.cycle hX := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    erw [map_add, iCycles_cycle, iCycles_cycle, iCycles_cycle, k.difference_trans ℤ l]
    rfl
  unfold gamma
  rw [he]
  exact map_add _ _ _

/-- **II(3.16), realization.** Fix the lower homotopy. Every degree-n
cohomology class is the difference against a second map with the same restriction. -/
theorem realize_gamma [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (hfree : ∀ j, K.isotropy (m + 2) j = ⊥)
    (hX : C ⊆ K.skeletonLT (m + 3))
    {a b : SkeletonGMap K (Y := Y) (m + 2)} (k : a.BelowHomotopy b)
    (v : K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gamma hX = v := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y (m + 2))
  obtain ⟨z, hz⟩ := L.moduleCat_homologyπ_surjective (m + 2) v
  obtain ⟨b', hb, k', he, hd⟩ := realize_difference hY hfree k (L.iCycles (m + 2) z)
  have h : k'.cycle hX = z :=
    L.moduleCat_iCycles_injective _ ((k'.iCycles_cycle hX).trans hd)
  exact ⟨b', hb, k', he, (congrArg (L.homologyπ (m + 2)) h).trans hz⟩

section Comparison

variable {a b : SkeletonGMap K (Y := Y) (n + 1)}

/-- Compare two differences with their cylinder obstruction classes. -/
theorem gamma_eq_iff_cylinder (hX : C ⊆ K.skeletonLT (n + 2))
    (k l : a.BelowHomotopy b)
    (f g : SkeletonGMap K.cylinder (Y := Y) (n + 1))
    (hf : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap (n + 1)) ≫ f.top))
    (hg : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          l.IsBoundary (TopPair.Hom.snd (K.suspPairMap (n + 1)) ≫ g.top)) :
    k.gamma hX = l.gamma hX ↔
      K.cylinder.obstructionClass ℤ f = K.cylinder.obstructionClass ℤ g := by
  unfold gamma
  erw [HomologicalComplex.moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ n),
    iCycles_cycle, iCycles_cycle, k.difference_cylinder ℤ f hf, l.difference_cylinder ℤ g hg,
    neg_sub_neg, ← neg_sub, ← Preadditive.comp_sub, K.cylinder.obstructionClass_eq_iff]
  exact coboundary_iff_suspension _

/-- A difference vanishes exactly when its cylinder obstruction class vanishes. -/
theorem gamma_zero_iff_cylinder (hX : C ⊆ K.skeletonLT (n + 2)) (k : a.BelowHomotopy b)
    (f : SkeletonGMap K.cylinder (Y := Y) (n + 1))
    (hf : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap (n + 1)) ≫ f.top)) :
    k.gamma hX = 0 ↔ K.cylinder.obstructionClass ℤ f = 0 := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y (n + 1))
  unfold gamma
  erw [← map_zero (L.homologyπ (n + 1)).hom,
    L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ n), iCycles_cycle, map_zero,
    sub_zero, k.difference_cylinder ℤ f hf, K.cylinder.obstructionClass_eq_zero_iff]
  exact coboundary_iff_suspension _

end Comparison

end SkeletonGMap.BelowHomotopy

end TopComb.RelGCWComplex
