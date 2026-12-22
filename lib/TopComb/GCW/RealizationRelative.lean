module

public import TopComb.GCW.RealizationImage

/-!
# The relative obstruction with extendable endpoints

For maps extending over the next skeleton, the difference on the lower skeleton
represents a class on the whole complex. This class depends only on the prescribed
base homotopy. It detects extension of that homotopy between the given maps on
the n-skeleton.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex.SkeletonGMap

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ} {a b c : SkeletonGMap K (Y := Y) n}

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- An extension can be pulled back along a cellular map. -/
theorem Extendable.precomp {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    (ha : a.Extendable) (f : CellularGMap K' K) : (a.precomp f).Extendable := by
  obtain ⟨a', ea⟩ := ha
  exact ⟨a'.precomp f, fun x ↦ ea (f.onSkeletonLT _ x)⟩

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- An extension can be composed with any equivariant map. -/
theorem Extendable.postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    (ha : a.Extendable) (f : C(Y, Y')) (hf : ∀ (γ : G) y, f (γ • y) = γ • f y) :
    (SkeletonGMap.postcomp K a f hf).Extendable := by
  obtain ⟨a', ea⟩ := ha
  exact ⟨SkeletonGMap.postcomp K a' f hf, fun x ↦ congrArg f (ea x)⟩

namespace BelowHomotopy

theorem gammaExtended_refl (ha : a.Extendable) :
    (constant (a := a) (b := a) (fun _ _ ↦ rfl)).gammaExtended ha ha = 0 := by
  let k := constant (a := a) (b := a) (fun _ _ ↦ rfl)
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
  have h : L.moduleCatCyclesMk (n := n) (k.difference ℤ) (n + 1) (by simp)
      (k.difference_closed ha ha) = 0 := by
    apply L.moduleCat_iCycles_injective
    erw [L.iCycles_moduleCatCyclesMk, map_zero]
    exact difference_refl ℤ a
  exact (congrArg (L.homologyπ n) h).trans (map_zero _)

theorem gammaExtended_symm (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    k.symm.gammaExtended hb ha = -k.gammaExtended ha hb := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
  unfold gammaExtended
  dsimp only
  erw [← map_neg (L.homologyπ n).hom]
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [map_neg, L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk]
  exact k.difference_symm ℤ

theorem gammaExtended_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable) :
    (k.trans l).gammaExtended ha hc = k.gammaExtended ha hb + l.gammaExtended hb hc := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y n)
  unfold gammaExtended
  dsimp only
  erw [← map_add (L.homologyπ n).hom]
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [map_add, L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk,
    L.iCycles_moduleCatCyclesMk]
  exact k.difference_trans ℤ l

/-- Naturality under precomposition with a cellular map. -/
theorem gammaExtended_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (f : CellularGMap K' K) :
    cellularCohomologyMap ℤ f (homologyRep G ℤ Y n) n (k.gammaExtended ha hb) =
      (k.precomp f).gammaExtended (ha.precomp f) (hb.precomp f) := by
  unfold cellularCohomologyMap gammaExtended
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (k.difference_precomp f).symm

/-- Naturality under postcomposition with an equivariant map. -/
theorem gammaExtended_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (f : C(Y, Y')) (hf : ∀ (γ : G) y, f (γ • y) = γ • f y) :
    coefficientMap f hf ℤ K n (k.gammaExtended ha hb) =
      (k.postcomp f hf).gammaExtended (ha.postcomp f hf) (hb.postcomp f hf) := by
  unfold coefficientMap gammaExtended
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk,
    ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact (k.difference_postcomp f hf).symm

end BelowHomotopy

variable [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b : SkeletonGMap K (Y := Y) (m + 2)}

include hY hfree

namespace BelowHomotopy

/-- Only the prescribed homotopy on the base determines the class. -/
theorem gammaExtended_eq_of_eqOnBase (k l : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) (he : ∀ t x, k.atBase t x = l.atBase t x) :
    k.gammaExtended ha hb = l.gammaExtended ha hb := by
  apply K.injective_truncationMap _ (m + 1)
  rw [gammaExtended_restrict, gammaExtended_restrict]
  exact gamma_eq_of_eqOnBase hY (K.truncated_free hfree _) (K.truncated_full _) _ _ he

/-- **II(3.16), vanishing criterion with higher cells.** -/
theorem gammaExtended_zero_iff (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    k.gammaExtended ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  rw [← (K.injective_truncationMap (homologyRep G ℤ Y (m + 2)) (m + 1)).eq_iff,
    gammaExtended_restrict, map_zero,
    gamma_zero_iff hY (K.truncated_free hfree _) (K.truncated_full _)]
  constructor
  · rintro ⟨F, hF, hf⟩
    let g : C(K.skeletonLT (m + 3), (K.truncated (m + 2)).skeletonLT (m + 3)) :=
      ⟨inclusion (K.truncated_full _), continuous_inclusion _⟩
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩
  · rintro ⟨F, hF, hf⟩
    let g := (K.truncationMap (m + 2)).onSkeletonLT (m + 3)
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩

/-- **II(3.16), realization with higher cells.** The realizing map extends over
the next skeleton because the prescribed class has a cocycle representative. -/
theorem realize_gammaExtended (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gammaExtended ha hb' = v := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y (m + 2))
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 2) v
  obtain ⟨b', e, k', he, hd⟩ := realize_difference hY (K.isotropy_eq_bot_of_free hfree _)
    k (L.iCycles (m + 2) z)
  have hc : K.obstructionCochain ℤ b' = 0 := by
    have hs := (k'.coboundary_difference ℤ).symm
    rw [ha.obstruction_zero, hd, zero_sub] at hs
    exact neg_eq_zero.mp (hs.trans (L.moduleCat_d_iCycles_apply _ (m + 3) z))
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hb' : b'.Extendable := K.exists_extend_of_obstructionCochain_eq_zero
    (y₀ := y) (fun i hi ↦ hY i hi y) (K.isotropy_eq_bot_of_free hfree _) b' hc
  refine ⟨b', e, k', hb', he, ?_⟩
  unfold gammaExtended
  dsimp only
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [L.iCycles_moduleCatCyclesMk]
  exact hd

end BelowHomotopy

/-- The relative obstruction with a specified base homotopy. -/
def gammaBase (ha : a.Extendable) (hb : b.Extendable) (H : a.baseMap.Homotopy b.baseMap)
    (hH : ∀ (γ : G) (t : I) (x : D), H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2) :=
  (K.exists_belowHomotopy hfree hY a b H hH).choose.gammaExtended ha hb

/-- Any chosen extension of the base homotopy to the lower skeleton computes the
same obstruction. -/
theorem gammaBase_eq (ha : a.Extendable) (hb : b.Extendable) (H : a.baseMap.Homotopy b.baseMap)
    (hH : ∀ (γ : G) (t : I) (x : D), H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x))
    (k : a.BelowHomotopy b) (hk : ∀ t x, k.atBase t x = H (t, x)) :
    gammaBase hY hfree ha hb H hH = k.gammaExtended ha hb := by
  let e := K.exists_belowHomotopy hfree hY a b H hH
  exact BelowHomotopy.gammaExtended_eq_of_eqOnBase hY hfree e.choose k ha hb
    fun t x ↦ (e.choose_spec t x).trans (hk t x).symm

theorem gammaBase_zero_iff (ha : a.Extendable) (hb : b.Extendable)
    (H : a.baseMap.Homotopy b.baseMap)
    (hH : ∀ (γ : G) (t : I) (x : D), H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    gammaBase hY hfree ha hb H hH = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun,
      a.IsEquivariant b F ∧ ∀ (t : I) (x : D),
        F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = H (t, x) := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy hfree hY a b H hH
  rw [gammaBase_eq hY hfree ha hb H hH k hk, k.gammaExtended_zero_iff hY hfree ha hb]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun x ↦
      ⟨fun h ↦ h.trans (hk t x), fun h ↦ h.trans (hk t x).symm⟩

end TopComb.RelGCWComplex.SkeletonGMap
