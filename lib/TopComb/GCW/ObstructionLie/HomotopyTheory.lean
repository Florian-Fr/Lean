module

public import TopComb.GCW.ObstructionLie.HomotopyDifference

/-!
# Obstruction theory with coefficients in homotopy groups over the component group

T. tom Dieck, *Transformation Groups*, II(3.13) and II(3.10), for a topological group `G`, a
path-connected normal subgroup `N` with discrete quotient, and a path connected `n`-simple `G`-space
`Y`, `n = d + 2 ≥ 2`. No connectivity of `Y` below dimension `n` is assumed.

The difference cochain in `πₙ(Y)` is additive for concatenation, changes the sign under reversal,
vanishes for homotopies which extend over `Xₙ`, is natural in the complex and in `Y`, and every
equivariant cochain is a difference cochain if the `n`-cells are free. Hence the obstruction
cocycles and difference cochains form an obstruction theory
(`TopComb.SimpleTarget.obstructionTheory`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap RelGCWComplex.SkeletonGMap.BelowHomotopy
  RelGCWComplex.PairDifference SimpleTarget

namespace HomotopyObstruction

/-! ### Values on slabs -/

section Slab

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] {d : ℕ}
  {a b : SkeletonGMap K (Y := Y) (d + 2)}

/-- The map `(t, x) ↦ F(t, ς(x))` on `{0, 1} × Iⁿ ∪ I × ∂Iⁿ`, where `Dⁿ` is replaced by the cube. -/
def slabAlong (k : a.BelowHomotopy b) (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    C(slab {0, 1} (d + 2), Y) :=
  (alongDisk (prismMap k) ς).comp (slabDisk d)

/-- The map on the slab along a disk, on the bottom end. -/
theorem slabAlong_bot (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) (x : Fin (d + 2) → I) (t : I)
    (ht : t = 0) (h) : slabAlong k ς ⟨(t, x), h⟩ =
      a.toFun (TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x)) := by
  subst ht
  exact prismMap_bot k _ _

/-- The map on the slab along a disk, on the top end. -/
theorem slabAlong_top (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) (x : Fin (d + 2) → I) (t : I)
    (ht : t = 1) (h) : slabAlong k ς ⟨(t, x), h⟩ =
      b.toFun (TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x)) := by
  subst ht
  exact prismMap_top k _ _

omit [ContinuousSMul G X] in
/-- The sides of the slab are mapped into the sides of the prism. -/
theorem slab_side (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2))
    (x : Fin (d + 2) → I) (hx : x ∈ Cube.boundary (Fin (d + 2))) :
    TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x) ∈ K.lowerStage (d + 2) := by
  refine mapsTo_rim ς ((diskHomeomorphCube_mem_boundary_iff _).1 ?_)
  rw [Homeomorph.apply_symm_apply]
  exact hx

/-- The map on the slab along a disk, on the sides. -/
theorem slabAlong_side (k : a.BelowHomotopy b)
    (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) (t : I) (x : Fin (d + 2) → I)
    (hx : x ∈ Cube.boundary (Fin (d + 2))) (h) :
    slabAlong k ς ⟨(t, x), h⟩ = k.homotopy (t, ⟨_, slab_side ς x hx⟩) :=
  prismMap_side k _ _ (slab_side ς x hx) _

end Slab

/-! ### The properties (3.13) -/

section Properties

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
  (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  {a b c : SkeletonGMap K (Y := Y) (d + 2)}

/-- The values of difference cochains on disks are a fixed multiple of values on slabs. -/
theorem exists_difference_disk_eq_smul : ∃ l : ℤ, ∀ {a b : SkeletonGMap K (Y := Y) (d + 2)}
    (k : a.BelowHomotopy b) (ς : diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)),
    (difference hY y₀ N k).hom.toLinearMap (K.classOfDisk ς) =
      l • slabValue hY y₀ (slabAlong k ς) := by
  obtain ⟨l, hl⟩ := exists_prismValue_eq_smul d
  exact ⟨l, fun k ς ↦ (difference_disk hY y₀ N k ς).trans (hl hY y₀ _)⟩

/-- **II(3.13)(iii).** Reversal of the homotopy changes the sign of the difference cochain. -/
theorem difference_symm (k : a.BelowHomotopy b) :
    difference hY y₀ N k.symm = -difference hY y₀ N k := by
  obtain ⟨l, hl'⟩ := exists_difference_disk_eq_smul (K := K) hY y₀ N
  refine cochain_ext_disks N fun ς ↦ ?_
  have h : slabValue hY y₀ (slabAlong k.symm ς) = -slabValue hY y₀ (slabAlong k ς) := by
    refine slabValue_symm hY y₀ fun t x hx hx' ↦ ?_
    rcases hx with (h | h) | h
    · obtain rfl : t = 0 := h
      exact (slabAlong_top k ς x _ unitInterval.symm_zero _).trans
        (slabAlong_bot k.symm ς x _ rfl _).symm
    · obtain rfl : t = 1 := h
      exact (slabAlong_bot k ς x _ unitInterval.symm_one _).trans
        (slabAlong_top k.symm ς x _ rfl _).symm
    · exact (slabAlong_side k ς _ x h _).trans (slabAlong_side k.symm ς t x h _).symm
  exact (hl' k.symm ς).trans ((congrArg (l • ·) h).trans ((zsmul_neg _ _).trans
    (congrArg Neg.neg (hl' k ς).symm)))

/-- **II(3.13)(ii).** The difference cochain is additive for the concatenation of homotopies. -/
theorem difference_trans (k : a.BelowHomotopy b) (k' : b.BelowHomotopy c) :
    difference hY y₀ N (k.trans k') = difference hY y₀ N k + difference hY y₀ N k' := by
  obtain ⟨l, hl'⟩ := exists_difference_disk_eq_smul (K := K) hY y₀ N
  refine cochain_ext_disks N fun ς ↦ ?_
  have h : slabValue hY y₀ (slabAlong (k.trans k') ς) =
      slabValue hY y₀ (slabAlong k ς) + slabValue hY y₀ (slabAlong k' ς) := by
    refine slabValue_trans hY y₀ (fun x ↦ (slabAlong_top k ς x _ rfl _).trans
      (slabAlong_bot k' ς x _ rfl _).symm) (fun t x hx hx' ht ↦ ?_) (fun t x hx hx' ht ↦ ?_)
    · rcases hx with (h | h) | h
      · obtain rfl : t = 0 := h
        exact (slabAlong_bot (k.trans k') ς x _ rfl _).trans
          (slabAlong_bot k ς x _ stretchFirst_zero _).symm
      · obtain rfl : t = 1 := h
        norm_num at ht
      · refine (slabAlong_side (k.trans k') ς t x h _).trans (Eq.trans ?_
          (slabAlong_side k ς _ x h _).symm)
        exact (ContinuousMap.Homotopy.trans_apply _ _ _).trans ((dite_eq_left ht).trans
          (congrArg k.homotopy (Prod.ext (stretchFirst_apply t ht).symm rfl)))
    · rcases hx with (h | h) | h
      · obtain rfl : t = 0 := h
        norm_num at ht
      · obtain rfl : t = 1 := h
        exact (slabAlong_top (k.trans k') ς x _ rfl _).trans
          (slabAlong_top k' ς x _ stretchSecond_one _).symm
      · refine (slabAlong_side (k.trans k') ς t x h _).trans (Eq.trans ?_
          (slabAlong_side k' ς _ x h _).symm)
        exact (ContinuousMap.Homotopy.trans_apply _ _ _).trans ((dite_eq_right ht.not_ge).trans
          (congrArg k'.homotopy (Prod.ext (stretchSecond_apply t ht).symm rfl)))
  exact (hl' (k.trans k') ς).trans ((congrArg (l • ·) h).trans ((zsmul_add _ _ _).trans
    (congrArg₂ (· + ·) (hl' k ς) (hl' k' ς)).symm))

/-- **II(3.13)(i).** If the homotopy extends to a homotopy between the two maps on `Xₙ`, then the
difference cochain vanishes. -/
theorem difference_eq_zero (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun)
    (hF : k.Extends F) : difference hY y₀ N k = 0 := by
  refine cochain_ext_disks N fun ς ↦ (difference_disk hY y₀ N k ς).trans ?_
  let f : TopCat.disk.{0} (d + 2) ⟶ TopCat.of (K.skeletonLT (d + 2 + 1)) := TopPair.Hom.fst ς
  refine congrArg Additive.ofMul (prismValue_of_extends hY y₀ (alongDisk (prismMap k) ς)
    ⟨fun z ↦ F (z.1, f z.2), F.continuous.comp
      (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩ ?_)
  rintro ⟨⟨t, x⟩, h | h | h⟩
  · obtain rfl : t = 0 := h
    exact (F.map_zero_left _).trans (prismMap_bot k _ _).symm
  · obtain rfl : t = 1 := h
    exact (F.map_one_left _).trans (prismMap_top k _ _).symm
  · exact (hF t ⟨_, mapsTo_rim ς h⟩).trans (prismMap_side k t _ (mapsTo_rim ς h) _).symm

/-- **Transport.** If `F` is a homotopy on `Xₙ` from `a` to `c` which extends `k`, then the
difference cochain of `(a, k, b)` is the one of `c` and `b`, which agree on `Xₙ₋₁`. -/
theorem difference_eq_constant (k : a.BelowHomotopy b) (h : c.EqOnBelow b)
    (F : a.toFun.Homotopy c.toFun) (hF : k.Extends F) :
    difference hY y₀ N k = difference hY y₀ N (constant h) := by
  let k₀ : a.BelowHomotopy c := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (h x.1 x.2).symm }
    map_smul := k.map_smul }
  have h₀ : difference hY y₀ N k₀ = 0 := difference_eq_zero hY y₀ N k₀ F fun t x ↦ hF t x
  have h₁ := difference_trans hY y₀ N k₀ (constant h)
  rw [h₀, zero_add] at h₁
  rw [← h₁]
  -- The two homotopies differ by a reparametrization.
  obtain ⟨l, hl'⟩ := exists_difference_disk_eq_smul (K := K) hY y₀ N
  refine cochain_ext_disks N fun ς ↦ ?_
  refine (hl' k ς).trans (Eq.trans (congrArg (l • ·) ?_) (hl' (k₀.trans (constant h)) ς).symm)
  refine (slabValue_reparametrize hY y₀ stretchFirst stretchFirst_zero stretchFirst_one
    fun t x hx hx' ↦ ?_).symm
  rcases hx with (h₂ | h₂) | h₂
  · obtain rfl : t = 0 := h₂
    exact (slabAlong_bot k ς x _ stretchFirst_zero _).trans
      (slabAlong_bot (k₀.trans (constant h)) ς x _ rfl _).symm
  · obtain rfl : t = 1 := h₂
    exact (slabAlong_top k ς x _ stretchFirst_one _).trans
      (slabAlong_top (k₀.trans (constant h)) ς x _ rfl _).symm
  · refine (slabAlong_side k ς _ x h₂ _).trans (Eq.trans ?_
      (slabAlong_side (k₀.trans (constant h)) ς t x h₂ _).symm)
    refine Eq.trans ?_ (ContinuousMap.Homotopy.trans_apply _ _ _).symm
    by_cases ht : t.1 ≤ 1 / 2
    · refine Eq.trans ?_ (dite_eq_left ht).symm
      exact congrArg k.homotopy (Prod.ext (stretchFirst_apply t ht) rfl)
    · have h₃ : stretchFirst t = 1 := projIcc_of_right_le zero_le_one (by linarith)
      refine Eq.trans ?_ (dite_eq_right ht).symm
      have h₄ (y : K.skeletonLT (d + 2)) (u : I) (hu : u = 1) :
          k.homotopy (u, y) = c.below y := by
        rw [hu]
        exact (k.homotopy.map_one_left y).trans (h y.1 y.2).symm
      exact h₄ _ _ h₃

/-- Naturality for cellular maps. -/
theorem difference_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (k : a.BelowHomotopy b) (f : CellularGMap K' K) :
    difference hY y₀ N (k.precomp f) =
      f.componentMapApp ℤ N (d + 2) ≫ difference hY y₀ N k := by
  refine cochain_ext_disks N fun ς ↦ (difference_disk hY y₀ N _ ς).trans ?_
  have h : TopPair.singularHomologyMap (f.onFiltration (d + 2)) (ModuleCat.of ℤ ℤ) (d + 2)
      (K'.classOfDisk ς) = K.classOfDisk (ς ≫ f.onFiltration (d + 2)) := by
    unfold classOfDisk
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  refine Eq.trans ?_ (congrArg (difference hY y₀ N k).hom.toLinearMap h).symm
  refine Eq.trans ?_ (difference_disk hY y₀ N k (ς ≫ f.onFiltration (d + 2))).symm
  exact congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk u)))
    (ContinuousMap.ext fun x ↦ prismMap_precomp k f _ _ _ _)

/-- Naturality in the target. -/
theorem difference_postcomp {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y')
    (y₁ : Y') (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y) (k : a.BelowHomotopy b) :
    difference hY' y₁ N (k.postcomp f hf) =
      difference hY y₀ N k ≫ homotopyCoefficientsMap N hY y₀ hY' y₁ f hf := by
  refine cochain_ext_disks N fun ς ↦ (difference_disk hY' y₁ N _ ς).trans ?_
  refine Eq.trans ?_ (congrArg (valueMap y₀ hY' y₁ f) (difference_disk hY y₀ N k ς)).symm
  refine Eq.trans ?_ (valueMap_sphereValue hY y₀ hY' y₁ f _).symm
  refine congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY' y₁ (.mk u)))
    (ContinuousMap.ext fun x ↦ ?_)
  have key (z) : prismMap (k.postcomp f hf) z = f (prismMap k z) := by
    obtain ⟨⟨t, x⟩, h | h | h⟩ := z
    · obtain rfl : t = 0 := h
      exact (prismMap_bot _ x _).trans (congrArg f (prismMap_bot k x _).symm)
    · obtain rfl : t = 1 := h
      exact (prismMap_top _ x _).trans (congrArg f (prismMap_top k x _).symm)
    · exact (prismMap_side _ t x h _).trans (congrArg f (prismMap_side k t x h _).symm)
  exact key _

/-! ### Realization -/

/-- **Realization for maps which agree on `Xₙ₋₁`.** -/
theorem realize_constant (hfree : ∀ j, K.isotropy (d + 2) j = ⊥)
    (a : SkeletonGMap K (Y := Y) (d + 2))
    (c : (K.componentChains ℤ N).X (d + 2) ⟶ homotopyCoefficients N hY y₀) :
    ∃ b : SkeletonGMap K (Y := Y) (d + 2), ∃ e : a.EqOnBelow b,
      difference hY y₀ N (constant e) = c := by
  choose f hf u h₀ h₁ h₂ hv using fun j ↦ exists_disk_realization hY y₀ (a.onCell j).hom
    (Additive.toMul (c.hom.toLinearMap (K.classOfDisk (K.translatedDisk (d + 2) j 1))))
  obtain ⟨b, e, hb⟩ := a.exists_onCell_eq hfree (fun j ↦ TopCat.ofHom (f j)) fun j ↦ by
    ext x
    exact hf j _ ⟨x, rfl⟩
  have e' : a.EqOnBelow b := fun x hx ↦ (e x hx).symm
  refine ⟨b, e', K.componentCochain_ext N fun j ↦ ?_⟩
  refine (difference_disk hY y₀ N _ _).trans (Eq.trans ?_ (congrArg Additive.ofMul (hv j)))
  refine congrArg (fun g ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk g)))
    (ContinuousMap.ext fun x ↦ ?_)
  have key (z) : alongDisk (prismMap (constant e')) (K.translatedDisk (d + 2) j 1) z = u j z := by
    obtain ⟨⟨t, z⟩, h | h | h⟩ := z
    · obtain rfl : t = 0 := h
      exact (prismMap_bot _ _ _).trans (h₀ j z _).symm
    · obtain rfl : t = 1 := h
      exact (prismMap_top _ _ _).trans
        ((ConcreteCategory.congr_hom (hb j) z).trans (h₁ j z _).symm)
    · exact (prismMap_side _ t _ (mapsTo_rim _ h) _).trans (h₂ j t z h _).symm
  exact key _

/-- **II(3.13)(iv).** Fix `a` and the homotopy `k` on `Xₙ₋₁`. Every equivariant cochain is the
difference cochain of `a`, `k` and a `G`-map which agrees on `Xₙ₋₁` with the end of `k`. -/
theorem realize (hfree : ∀ j, K.isotropy (d + 2) j = ⊥) (k : a.BelowHomotopy b)
    (c : (K.componentChains ℤ N).X (d + 2) ⟶ homotopyCoefficients N hY y₀) :
    ∃ b' : SkeletonGMap K (Y := Y) (d + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧
        difference hY y₀ N k' = c := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨b', hfb', hd⟩ := realize_constant hY y₀ N hfree f c
  have e : b'.EqOnBelow b := fun x hx ↦ (hfb' x hx).symm.trans (hfb x hx)
  let k' : a.BelowHomotopy b' := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (e x.1 x.2).symm }
    map_smul := k.map_smul }
  exact ⟨b', e, k', fun _ ↦ rfl,
    (difference_eq_constant hY y₀ N k' hfb' F fun t x ↦ hF t x).trans hd⟩

end Properties

end HomotopyObstruction

/-- **The obstruction theory with coefficients** `πₙ(Y)` over the group ring of `G/N`, for a path
connected `n`-simple `G`-space `Y` and `n = d + 2 ≥ 2`. -/
def SimpleTarget.obstructionTheory {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]
    [PathConnectedSpace N] {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y) :
    ObstructionTheory N Y (d + 2) where
  coeff := homotopyCoefficients N hY y₀
  cochain a := HomotopyObstruction.cochain N hY y₀ a
  difference k := HomotopyObstruction.difference hY y₀ N k
  d_cochain a := HomotopyObstruction.d_cochain N hY y₀ a
  cochain_precomp a f := HomotopyObstruction.cochain_precomp N hY y₀ a f
  difference_precomp k f := HomotopyObstruction.difference_precomp hY y₀ N k f
  cochain_eq_zero ha := HomotopyObstruction.cochain_eq_zero N hY y₀ ha
  extendable hs _ ha := HomotopyObstruction.extendable N hY y₀ hs ha
  d_difference k := HomotopyObstruction.d_difference hY y₀ N k
  difference_eq_zero k F _ hF := HomotopyObstruction.difference_eq_zero hY y₀ N k F hF
  difference_symm k := HomotopyObstruction.difference_symm hY y₀ N k
  difference_trans k l := HomotopyObstruction.difference_trans hY y₀ N k l
  difference_cylinder k f hf := HomotopyObstruction.difference_cylinder hY y₀ N k f hf
  realize hn _ _ k c := HomotopyObstruction.realize hY y₀ N hn k c

end TopComb
