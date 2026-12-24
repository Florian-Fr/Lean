module

public import TopComb.EquivariantHopf.SimpleDifferences.DifferenceProperties
public import TopComb.EquivariantHopf.SimpleDifferences.PrismRealization
public import TopComb.GCW.RealizationCells

/-!
# Realization of difference cochains for `n`-simple targets

T. tom Dieck, *Transformation Groups*, II(3.13)(iv) and p. 119, for a discrete group `G`,
`n = d + 2 ≥ 2` and a path connected `n`-simple `G`-space `Y`. If the `n`-cells are free, then for
`h₀ : Xₙ → Y`, a homotopy `k` on `Xₙ₋₁` which starts at `h₀` and every equivariant `n`-cochain `c`
with values in `πₙ(Y)` there is a `G`-map `h₁ : Xₙ → Y` with `d(h₀, k, h₁) = c`
(`TopComb.RelGCWComplex.realize_simpleDifference`). Together with the coboundary formula this
gives: the obstruction cochain of `h₀` is a coboundary if and only if the restriction of `h₀` to
`Xₙ₋₁` extends to `Xₙ₊₁` (`TopComb.RelGCWComplex.exists_primitive_iff_exists_extension`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Metric TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb.RelGCWComplex

open SimpleTarget RelativeSuspension SkeletonGMap.BelowHomotopy

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [PathConnectedSpace Y] [ContinuousSMul G Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

/-- The value on a representative cell in terms of the maps on the disk. -/
theorem simpleDifference_constant_onDisk {a b : SkeletonGMap K (Y := Y) (d + 2)}
    (e : a.EqOnBelow b) (j : K.cell (d + 2)) (u : C((pair (diskRim d)).snd, Y))
    (h₀ : ∀ x h, u ⟨(0, x), h⟩ = a.onDisk j x) (h₁ : ∀ x h, u ⟨(1, x), h⟩ = b.onDisk j x)
    (h₂ : ∀ t, ∀ x ∈ diskRim d, ∀ h, u ⟨(t, x), h⟩ = a.onDisk j x) :
    ((constant e).simpleDifference hY y₀).hom
        (K.cellularBasis ℤ (d + 2) (K.representativeCell _ j)) =
      .ofMul (sphereValue hY y₀ (.mk (u.comp (prismSphereMap d)))) := by
  let := K.toRelCWComplex
  refine ((constant e).simpleDifference_basis hY y₀ _).trans ?_
  refine congrArg (fun g ↦ Additive.ofMul (sphereValue hY y₀ (.mk g)))
    (ContinuousMap.ext fun x ↦ ?_)
  let ς := K.cellPairMap (d + 2) (K.representativeCell _ j)
  have hς (z) : TopPair.Hom.fst ς z = cellDiskHom (C := C) (K.representativeCell (d + 2) j) z :=
    ConcreteCategory.congr_hom (characteristicCellPairMap_fst C _) z
  have key (z : (pair (diskRim d)).snd) : (constant e).prismMap
      (TopPair.Hom.snd (pairMap (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _)
        (K.mapsTo_diskRim ς)) z) = u z := by
    obtain ⟨⟨t, z⟩, h | h | h⟩ := z
    · obtain rfl : t = 0 := h
      exact ((constant e).prismMap_bot _ _).trans ((congrArg a.top (hς z)).trans (h₀ z _).symm)
    · obtain rfl : t = 1 := h
      exact ((constant e).prismMap_top _ _).trans ((congrArg b.top (hς z)).trans (h₁ z _).symm)
    · refine ((constant e).prismMap_side t _ (K.mapsTo_diskRim ς h) _).trans ?_
      exact (congrArg a.top (hς z)).trans (h₂ t z h _).symm
  exact key _

/-- **Realization for maps which agree on `Xₙ₋₁`.** -/
theorem realize_simpleDifference_constant (hfree : ∀ j, K.isotropy (d + 2) j = ⊥)
    (a : SkeletonGMap K (Y := Y) (d + 2))
    (c : (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀) :
    ∃ b : SkeletonGMap K (Y := Y) (d + 2), ∃ e : a.EqOnBelow b,
      (constant e).simpleDifference hY y₀ = c := by
  choose f hf u h₀ h₁ h₂ hv using fun j ↦ exists_disk_realization hY y₀ (a.onDisk j).hom
    (Additive.toMul (c.hom (K.cellularBasis ℤ _ (K.representativeCell _ j))))
  obtain ⟨b, e, hb⟩ := a.glue_disks hfree (fun j ↦ TopCat.ofHom (f j)) fun j ↦ by
    ext x
    exact hf j _ ⟨x, rfl⟩
  have e' : a.EqOnBelow b := fun x hx ↦ (e x hx).symm
  refine ⟨b, e', cochain_ext_representatives fun j ↦ ?_⟩
  refine (simpleDifference_constant_onDisk hY y₀ e' j (u j) (h₀ j) (fun x h ↦ ?_) (h₂ j)).trans
    (congrArg Additive.ofMul (hv j))
  exact (h₁ j x h).trans (ConcreteCategory.congr_hom (hb j) x).symm

/-- **tom Dieck II(3.13)(iv).** Fix `h₀` and the homotopy `k` on `Xₙ₋₁`. Every equivariant cochain
is the difference cochain of `h₀`, `k` and a `G`-map which agrees on `Xₙ₋₁` with the end of `k`. -/
theorem realize_simpleDifference (hfree : ∀ j, K.isotropy (d + 2) j = ⊥)
    {a b : SkeletonGMap K (Y := Y) (d + 2)} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀) :
    ∃ b' : SkeletonGMap K (Y := Y) (d + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧
        k'.simpleDifference hY y₀ = c := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨b', hfb', hd⟩ := realize_simpleDifference_constant hY y₀ hfree f c
  have e : b'.EqOnBelow b := fun x hx ↦ (hfb' x hx).symm.trans (hfb x hx)
  let k' : a.BelowHomotopy b' := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (e x.1 x.2).symm }
    map_smul := k.map_smul }
  exact ⟨b', e, k', fun _ ↦ rfl,
    (simpleDifference_eq_constant hY y₀ k' hfb' F fun t x ↦ hF t x).trans hd⟩

/-- **The step in the proof of tom Dieck II(3.10), p. 119.** If the cells of dimension `n` and
`n + 1` are free, then the obstruction cochain of `a` is a coboundary if and only if the restriction
of `a` to `Xₙ₋₁` extends to `Xₙ₊₁`. -/
theorem exists_primitive_iff_exists_extension (hn : ∀ j, K.isotropy (d + 2) j = ⊥)
    (hs : ∀ j, K.isotropy (d + 3) j = ⊥) (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (∃ c : (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀,
      (K.cellularChains ℤ).d (d + 3) (d + 2) ≫ c = K.simpleObstructionCochain hY y₀ a) ↔
      ∃ b : SkeletonGMap K (Y := Y) (d + 3), a.EqOnBelow b.restrictSucc := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a', e, hd⟩ := realize_simpleDifference_constant hY y₀ hn a c
    have h := coboundary_simpleDifference hY y₀ (constant e)
    rw [hd, hc] at h
    have h₀ : K.simpleObstructionCochain hY y₀ a' = 0 := sub_eq_self.1 h.symm
    obtain ⟨b, hb⟩ := (K.simpleObstructionCochain_eq_zero_iff_exists_extend hY y₀ hs a').1 h₀
    exact ⟨b, fun x hx ↦ (e x hx).trans
      (hb ⟨x, K.skeletonLT_subset_succ (d + 2) hx⟩).symm⟩
  · rintro ⟨b, he⟩
    refine ⟨(constant he).simpleDifference hY y₀, ?_⟩
    rw [coboundary_simpleDifference, (K.simpleObstructionCochain_eq_zero_iff_exists_extend hY y₀ hs
      b.restrictSucc).2 ⟨b, fun _ ↦ rfl⟩, sub_zero]

end TopComb.RelGCWComplex
