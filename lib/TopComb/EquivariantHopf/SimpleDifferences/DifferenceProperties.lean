module

public import TopComb.EquivariantHopf.SimpleDifferences.DifferenceCochain
public import TopComb.EquivariantHopf.SimpleDifferences.PrismRelation

/-!
# Properties of the difference cochain of maps to an `n`-simple space

T. tom Dieck, *Transformation Groups*, II(3.13)(i)–(iii), for a discrete group `G`, `n = d + 2 ≥ 2`
and a path connected `n`-simple `G`-space `Y`. The difference cochain of
`TopComb.EquivariantHopf.SimpleDifferences.DifferenceCochain`

* vanishes if the homotopy extends to a homotopy between the two maps on `Xₙ`, in particular for
  the constant homotopy (`simpleDifference_eq_zero_of_extends`, `simpleDifference_constant`),
* is unchanged if `h₀` is deformed to a map which agrees with `h₁` on `Xₙ₋₁`
  (`simpleDifference_eq_constant`),
* is additive for the concatenation of homotopies (`simpleDifference_trans`),
* changes the sign if the homotopy is reversed (`simpleDifference_symm`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Metric TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb.RelGCWComplex

open SimpleTarget RelativeSuspension

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y] {d : ℕ}

variable (K) in
/-- The map of pairs given by the characteristic map of an `n`-cell. -/
def cellPairMap (n : ℕ) (i : K.OrdCell n) :
    letI := K.toRelCWComplex
    diskBoundaryPair.{0} n ⟶ skeletonPair C n :=
  letI := K.toRelCWComplex
  characteristicCellPairMap C i

variable (K) in
theorem cellularBasis_eq_cellPairMap (n : ℕ) (i : K.OrdCell n) :
    letI := K.toRelCWComplex
    K.cellularBasis ℤ n i = TopPair.singularHomologyMap (K.cellPairMap n i) (ModuleCat.of ℤ ℤ) n
      (diskClass n) := by
  let := K.toRelCWComplex
  exact (cellularChainBasis_apply C ℤ n i).trans (ConcreteCategory.congr_hom
    (ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap C
      (ModuleCat.of ℤ ℤ) n i) 1)

namespace SkeletonGMap.BelowHomotopy

variable [PathConnectedSpace Y] [ContinuousConstSMul G Y]
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y) {a b c : SkeletonGMap K (Y := Y) (d + 2)}

/-- The value on a cell. -/
theorem simpleDifference_basis (k : a.BelowHomotopy b) (i : K.OrdCell (d + 2)) :
    (k.simpleDifference hY y₀).hom (K.cellularBasis ℤ (d + 2) i) =
      .ofMul (sphereValue hY y₀ (.mk (k.prismMap.comp
        (K.prismAlong (K.cellPairMap (d + 2) i))))) := by
  rw [cellularBasis_eq_cellPairMap]
  exact k.simpleDifference_disk hY y₀ _

/-- The map `(t, x) ↦ F(t, ς(x))` on `{0, 1} × Iⁿ ∪ I × ∂Iⁿ`, where `Dⁿ` is replaced by the cube. -/
def slabAlong (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    (diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) → C(slab {0, 1} (d + 2), Y) :=
  letI := K.toRelCWComplex
  fun ς ↦ (k.prismMap.comp (TopPair.Hom.snd (pairMap (TopPair.Hom.fst ς :
    TopCat.disk.{0} (d + 2) ⟶ _) (K.mapsTo_diskRim ς))).hom).comp (slabDisk d)

omit [PathConnectedSpace Y] [ContinuousConstSMul G Y] in
theorem slabAlong_bot (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ (ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) (x : Fin (d + 2) → I) (t : I)
      (_ : t = 0) (h), k.slabAlong ς ⟨(t, x), h⟩ =
        a.top (TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x)) := by
  rintro _ _ _ rfl _
  exact k.prismMap_bot _ _

omit [PathConnectedSpace Y] [ContinuousConstSMul G Y] in
theorem slabAlong_top (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ (ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) (x : Fin (d + 2) → I) (t : I)
      (_ : t = 1) (h), k.slabAlong ς ⟨(t, x), h⟩ =
        b.top (TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x)) := by
  rintro _ _ _ rfl _
  exact k.prismMap_top _ _

variable (K) in
theorem slab_side :
    letI := K.toRelCWComplex
    ∀ (ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) (x : Fin (d + 2) → I),
      x ∈ Cube.boundary (Fin (d + 2)) →
        TopPair.Hom.fst ς ((diskHomeomorphCube (d + 2)).symm x) ∈ K.skelQ (d + 2) := by
  let := K.toRelCWComplex
  intro ς x hx
  refine K.mapsTo_diskRim ς ((diskHomeomorphCube_mem_boundary_iff _).1 ?_)
  rw [Homeomorph.apply_symm_apply]
  exact hx

omit [PathConnectedSpace Y] [ContinuousConstSMul G Y] in
theorem slabAlong_side (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ (ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) (t : I)
      (x : Fin (d + 2) → I) (hx : x ∈ Cube.boundary (Fin (d + 2))) (h),
      k.slabAlong ς ⟨(t, x), h⟩ = k.homotopy
        (t, ⟨_, (K.mem_skeletonLT_toRelCWComplex).1 (slab_side K ς x hx)⟩) :=
  fun ς _ x hx _ ↦ k.prismMap_side _ _ (slab_side K ς x hx) _

/-- The values of the difference cochain on cells are a fixed multiple of values on cubes. -/
theorem exists_simpleDifference_basis (d : ℕ) : ∃ l : ℤ, ∀ {G X : Type} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {Y : Type}
    [TopologicalSpace Y] [MulAction G Y] [PathConnectedSpace Y] [ContinuousConstSMul G Y]
    (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y) {a b : SkeletonGMap K (Y := Y) (d + 2)}
    (k : a.BelowHomotopy b) (i : K.OrdCell (d + 2)),
      (k.simpleDifference hY y₀).hom (K.cellularBasis ℤ (d + 2) i) =
        l • slabValue hY y₀ (k.slabAlong (K.cellPairMap (d + 2) i)) := by
  obtain ⟨l, hl⟩ := exists_prismValue_eq_smul d
  refine ⟨l, fun {G X _ _ _ _ _ _ _ C D K Y _ _ _ _} hY y₀ a b k i ↦ ?_⟩
  let := K.toRelCWComplex
  let ς := K.cellPairMap (d + 2) i
  exact (k.simpleDifference_basis hY y₀ i).trans (hl hY y₀ (k.prismMap.comp
    (TopPair.Hom.snd (pairMap (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _)
      (K.mapsTo_diskRim ς))).hom))

/-- **tom Dieck II(3.13)(iii).** Reversal of the homotopy changes the sign of the difference
cochain. -/
theorem simpleDifference_symm (k : a.BelowHomotopy b) :
    k.symm.simpleDifference hY y₀ = -k.simpleDifference hY y₀ := by
  let := K.toRelCWComplex
  obtain ⟨l, hl⟩ := exists_simpleDifference_basis d
  refine K.simpleCochain_ext fun i ↦ ?_
  let ς := K.cellPairMap (d + 2) i
  have h : slabValue hY y₀ (k.symm.slabAlong ς) = -slabValue hY y₀ (k.slabAlong ς) := by
    refine slabValue_symm hY y₀ fun t x hx hx' ↦ ?_
    rcases hx with (h | h) | h
    · obtain rfl : t = 0 := h
      exact (k.slabAlong_top ς x _ unitInterval.symm_zero _).trans
        (k.symm.slabAlong_bot ς x _ rfl _).symm
    · obtain rfl : t = 1 := h
      exact (k.slabAlong_bot ς x _ unitInterval.symm_one _).trans
        (k.symm.slabAlong_top ς x _ rfl _).symm
    · exact (k.slabAlong_side ς _ x h _).trans (k.symm.slabAlong_side ς t x h _).symm
  exact (hl hY y₀ k.symm i).trans ((congrArg (l • ·) h).trans ((zsmul_neg _ _).trans
    (congrArg Neg.neg (hl hY y₀ k i).symm)))

/-- **tom Dieck II(3.13)(ii).** The difference cochain is additive for the concatenation of
homotopies. -/
theorem simpleDifference_trans (k : a.BelowHomotopy b) (k' : b.BelowHomotopy c) :
    (k.trans k').simpleDifference hY y₀ =
      k.simpleDifference hY y₀ + k'.simpleDifference hY y₀ := by
  let := K.toRelCWComplex
  obtain ⟨l, hl⟩ := exists_simpleDifference_basis d
  refine K.simpleCochain_ext fun i ↦ ?_
  let ς := K.cellPairMap (d + 2) i
  have h : slabValue hY y₀ ((k.trans k').slabAlong ς) =
      slabValue hY y₀ (k.slabAlong ς) + slabValue hY y₀ (k'.slabAlong ς) := by
    refine slabValue_trans hY y₀ (fun x ↦ (k.slabAlong_top ς x _ rfl _).trans
      (k'.slabAlong_bot ς x _ rfl _).symm) (fun t x hx hx' ht ↦ ?_) (fun t x hx hx' ht ↦ ?_)
    · rcases hx with (h | h) | h
      · obtain rfl : t = 0 := h
        exact ((k.trans k').slabAlong_bot ς x _ rfl _).trans
          (k.slabAlong_bot ς x _ stretchFirst_zero _).symm
      · obtain rfl : t = 1 := h
        norm_num at ht
      · refine ((k.trans k').slabAlong_side ς t x h _).trans (Eq.trans ?_
          (k.slabAlong_side ς _ x h _).symm)
        exact (ContinuousMap.Homotopy.trans_apply _ _ _).trans ((dite_eq_left ht).trans
          (congrArg k.homotopy (Prod.ext (stretchFirst_apply t ht).symm rfl)))
    · rcases hx with (h | h) | h
      · obtain rfl : t = 0 := h
        norm_num at ht
      · obtain rfl : t = 1 := h
        exact ((k.trans k').slabAlong_top ς x _ rfl _).trans
          (k'.slabAlong_top ς x _ stretchSecond_one _).symm
      · refine ((k.trans k').slabAlong_side ς t x h _).trans (Eq.trans ?_
          (k'.slabAlong_side ς _ x h _).symm)
        exact (ContinuousMap.Homotopy.trans_apply _ _ _).trans ((dite_eq_right ht.not_ge).trans
          (congrArg k'.homotopy (Prod.ext (stretchSecond_apply t ht).symm rfl)))
  exact (hl hY y₀ (k.trans k') i).trans ((congrArg (l • ·) h).trans ((zsmul_add _ _ _).trans
    (congrArg₂ (· + ·) (hl hY y₀ k i) (hl hY y₀ k' i)).symm))

/-- If the homotopy extends to a homotopy between the two maps on `Xₙ`, then the difference cochain
vanishes. -/
theorem simpleDifference_eq_zero_of_extends (k : a.BelowHomotopy b)
    (F : a.toFun.Homotopy b.toFun) (hF : k.Extends F) : k.simpleDifference hY y₀ = 0 := by
  let := K.toRelCWComplex
  refine K.simpleCochain_ext fun i ↦ (k.simpleDifference_basis hY y₀ i).trans ?_
  let ς := K.cellPairMap (d + 2) i
  refine congrArg Additive.ofMul (prismValue_of_extends hY y₀ (k.prismMap.comp
    (TopPair.Hom.snd (pairMap (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _)
      (K.mapsTo_diskRim ς))).hom) ?_ ?_)
  · have hm (x) : (TopPair.Hom.fst ς x).1 ∈ K.skeletonLT (d + 2 + 1) :=
      (K.mem_skeletonLT_toRelCWComplex).1 (TopPair.Hom.fst ς x).2
    exact ⟨fun z ↦ F (z.1, ⟨(TopPair.Hom.fst ς z.2).1, hm z.2⟩), F.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp
        ((TopPair.Hom.fst ς).hom.continuous.comp continuous_snd)).subtype_mk _))⟩
  · rintro ⟨⟨t, x⟩, h | h | h⟩
    · obtain rfl : t = 0 := h
      exact (F.map_zero_left _).trans (k.prismMap_bot _ _).symm
    · obtain rfl : t = 1 := h
      exact (F.map_one_left _).trans (k.prismMap_top _ _).symm
    · exact (hF t ⟨_, (K.mem_skeletonLT_toRelCWComplex).1 (K.mapsTo_diskRim ς h)⟩).trans
        (k.prismMap_side t _ (K.mapsTo_diskRim ς h) _).symm

/-- **Transport.** If `F` is a homotopy on `Xₙ` from `h₀` to `f` which extends `k`, then the
difference cochain of `(h₀, k, h₁)` is the one of `f` and `h₁`, which agree on `Xₙ₋₁`. -/
theorem simpleDifference_eq_constant (k : a.BelowHomotopy b) (h : c.EqOnBelow b)
    (F : a.toFun.Homotopy c.toFun) (hF : k.Extends F) :
    k.simpleDifference hY y₀ = (constant h).simpleDifference hY y₀ := by
  let := K.toRelCWComplex
  let k₀ : a.BelowHomotopy c := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (h x.1 x.2).symm }
    map_smul := k.map_smul }
  have h₀ : k₀.simpleDifference hY y₀ = 0 :=
    simpleDifference_eq_zero_of_extends hY y₀ k₀ F fun t x ↦ hF t x
  have h₁ := simpleDifference_trans hY y₀ k₀ (constant h)
  rw [h₀, zero_add] at h₁
  rw [← h₁]
  -- The two homotopies differ by a reparametrization.
  obtain ⟨l, hl⟩ := exists_simpleDifference_basis d
  refine K.simpleCochain_ext fun i ↦ ?_
  let ς := K.cellPairMap (d + 2) i
  refine (hl hY y₀ k i).trans (Eq.trans (congrArg (l • ·) ?_)
    (hl hY y₀ (k₀.trans (constant h)) i).symm)
  refine (slabValue_reparametrize hY y₀ stretchFirst stretchFirst_zero stretchFirst_one
    fun t x hx hx' ↦ ?_).symm
  rcases hx with (h₂ | h₂) | h₂
  · obtain rfl : t = 0 := h₂
    exact (k.slabAlong_bot ς x _ stretchFirst_zero _).trans
      ((k₀.trans (constant h)).slabAlong_bot ς x _ rfl _).symm
  · obtain rfl : t = 1 := h₂
    exact (k.slabAlong_top ς x _ stretchFirst_one _).trans
      ((k₀.trans (constant h)).slabAlong_top ς x _ rfl _).symm
  · refine (k.slabAlong_side ς _ x h₂ _).trans (Eq.trans ?_
      ((k₀.trans (constant h)).slabAlong_side ς t x h₂ _).symm)
    refine Eq.trans ?_ (ContinuousMap.Homotopy.trans_apply _ _ _).symm
    by_cases ht : t.1 ≤ 1 / 2
    · refine Eq.trans ?_ (dite_eq_left ht).symm
      exact congrArg k.homotopy (Prod.ext (stretchFirst_apply t ht) rfl)
    · have h₃ : stretchFirst t = 1 :=
        projIcc_of_right_le zero_le_one (by linarith)
      refine Eq.trans ?_ (dite_eq_right ht).symm
      have h₄ (y : K.skeletonLT (d + 2)) (u : I) (hu : u = 1) :
          k.homotopy (u, y) = c.below y := by
        rw [hu]
        exact (k.homotopy.map_one_left y).trans (h y.1 y.2).symm
      exact h₄ _ _ h₃

/-- **tom Dieck II(3.13)(i).** The difference cochain of a map with itself and the constant homotopy
vanishes. -/
theorem simpleDifference_constant :
    (constant (a := a) (b := a) fun _ _ ↦ rfl).simpleDifference hY y₀ = 0 :=
  simpleDifference_eq_zero_of_extends hY y₀ _ (.refl _) fun _ _ ↦ rfl

end SkeletonGMap.BelowHomotopy

end TopComb.RelGCWComplex
