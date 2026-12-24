module

public import TopComb.EquivariantHopf.SimpleTargets.ObstructionCochain
public import TopComb.EquivariantHopf.SimpleDifferences.PrismSphere
public import TopComb.GCW.RealizationCylinder
public import TopComb.GCW.RealizationNaturality
public import TopComb.GCW.RealizationRestriction

/-!
# The difference cochain of maps to an `n`-simple space

T. tom Dieck, *Transformation Groups*, pp. 116–118 and II(3.14), for a discrete group `G` and
`n = d + 2 ≥ 2`. Let `Y` be a path connected `n`-simple `G`-space; no connectivity below dimension
`n` is assumed. Let `h₀, h₁ : Xₙ → Y` be `G`-maps and `k` a `G`-homotopy between their restrictions
to `Xₙ₋₁`. These data are a `G`-map `F` on `∂I × Xₙ ∪ I × Xₙ₋₁`, the `n`-skeleton of the relative
complex `(I, ∂I) × (Xₙ, A)`. The difference cochain is, up to the sign, the composite of the
suspension `σ_z : Hₙ(Xₙ, Xₙ₋₁) → Hₙ₊₁((I, ∂I) × (Xₙ, Xₙ₋₁))` with the obstruction cochain
`c^{n+1}(F)` (`TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference`).

* On the class of a map of pairs `ς : (Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)` it is the class of the map
  `F ∘ (id × ς)` on the sphere `∂(I × Dⁿ)` (`simpleDifference_disk`).
* On the image of the class of a map `α : Sⁿ → Xₙ` it is `[h₀ ∘ α] - [h₁ ∘ α]`
  (`simpleDifference_sphere`).
* II(3.14): its coboundary is `c^{n+1}(h₀) - c^{n+1}(h₁)` (`coboundary_simpleDifference`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Metric TauCeti unitInterval
open scoped Topology.Homotopy

namespace TopComb

namespace RelGCWComplex

open SimpleTarget RelativeSuspension

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
  {a b : SkeletonGMap K (Y := Y) n}

namespace SkeletonGMap.BelowHomotopy

/-- The map on `∂I × Xₙ ∪ I × Xₙ₋₁` given by the two maps on the ends and the homotopy. -/
def prismMap (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    C((pair (K.skelQ n)).snd, Y) :=
  letI := K.toRelCWComplex
  k.exists_boundary.choose.hom

theorem isBoundary_prismMap (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    k.IsBoundary (TopCat.ofHom k.prismMap) :=
  letI := K.toRelCWComplex
  k.exists_boundary.choose_spec

theorem prismMap_bot (k : a.BelowHomotopy b) (x) (h) : k.prismMap ⟨(0, x), h⟩ = a.top x :=
  ConcreteCategory.congr_hom k.isBoundary_prismMap.1 x

theorem prismMap_top (k : a.BelowHomotopy b) (x) (h) : k.prismMap ⟨(1, x), h⟩ = b.top x :=
  ConcreteCategory.congr_hom k.isBoundary_prismMap.2.1 x

theorem prismMap_side (k : a.BelowHomotopy b) (t : I) (x) (hx : x ∈ K.skelQ n) (h) :
    k.prismMap ⟨(t, x), h⟩ =
      k.homotopy (t, ⟨x.1, (K.mem_skeletonLT_toRelCWComplex).1 hx⟩) :=
  k.isBoundary_prismMap.2.2 t ⟨x, hx⟩

/-- A map on `∂I × Xₙ ∪ I × Xₙ₋₁` is determined by the ends and the homotopy. -/
theorem prismMap_unique (k : a.BelowHomotopy b)
    {H : letI := K.toRelCWComplex; (pair (K.skelQ n)).snd ⟶ TopCat.of Y} (hH : k.IsBoundary H) :
    H.hom = k.prismMap := by
  let := K.toRelCWComplex
  refine ContinuousMap.ext ?_
  rintro ⟨⟨t, x⟩, h⟩
  rcases h with h | h | h
  · obtain rfl : t = 0 := h
    exact (ConcreteCategory.congr_hom hH.1 x).trans (k.prismMap_bot x _).symm
  · obtain rfl : t = 1 := h
    exact (ConcreteCategory.congr_hom hH.2.1 x).trans (k.prismMap_top x _).symm
  · exact (hH.2.2 t ⟨x, h⟩).trans (k.prismMap_side t x h _).symm

/-- The map on the prism of a homotopy pulled back along a cellular map. -/
theorem prismMap_precomp {X' : Type} [TopologicalSpace X'] [T2Space X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (k : a.BelowHomotopy b) (f : CellularGMap K' K)
    (z : letI := K.toRelCWComplex; (RelativeSuspension.pair (K.skelQ n)).snd)
    (z' : letI := K'.toRelCWComplex; (RelativeSuspension.pair (K'.skelQ n)).snd)
    (h₁ : z.1.1 = z'.1.1) (h₂ : z.1.2.1 = f.toFun ⟨z'.1.2.1, K'.skeletonLT_subset (n + 1)
      ((K'.mem_skeletonLT_toRelCWComplex).1 z'.1.2.2)⟩) :
    k.prismMap z = (k.precomp f).prismMap z' := by
  let := K.toRelCWComplex
  let := K'.toRelCWComplex
  obtain ⟨⟨t, x⟩, h⟩ := z
  obtain ⟨⟨t', x'⟩, h'⟩ := z'
  obtain rfl : t = t' := h₁
  rcases h' with h' | h' | h'
  · obtain rfl : t = 0 := h'
    exact (k.prismMap_bot x h).trans ((congrArg a.toFun (Subtype.ext h₂)).trans
      ((k.precomp f).prismMap_bot x' _).symm)
  · obtain rfl : t = 1 := h'
    exact (k.prismMap_top x h).trans ((congrArg b.toFun (Subtype.ext h₂)).trans
      ((k.precomp f).prismMap_top x' _).symm)
  · have hx : x ∈ K.skelQ n := (K.mem_skeletonLT_toRelCWComplex).2 ((congrArg
      (· ∈ K.skeletonLT n) h₂).mpr (f.onSkeletonLT n
        ⟨x'.1, (K'.mem_skeletonLT_toRelCWComplex).1 h'⟩).2)
    exact (k.prismMap_side t x hx h).trans ((congrArg (fun y ↦ k.homotopy (t, y))
      (Subtype.ext h₂)).trans ((k.precomp f).prismMap_side t x' h' _).symm)

end SkeletonGMap.BelowHomotopy

variable [PathConnectedSpace Y] [ContinuousConstSMul G Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
  {a b : SkeletonGMap K (Y := Y) (d + 2)}

variable (K) in
/-- A map of pairs `(Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`, `n = d + 2`, carries the rim into `Xₙ₋₁`. -/
theorem mapsTo_diskRim :
    letI := K.toRelCWComplex
    ∀ ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2),
      MapsTo (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _) (diskRim d) (K.skelQ (d + 2)) := by
  let := K.toRelCWComplex
  rintro ς _ ⟨x, rfl⟩
  have h := ConcreteCategory.congr_hom (TopPair.Hom.w ς) x
  exact (congrArg (· ∈ K.skelQ (d + 2))
    (show TopPair.Hom.fst ς ((diskBoundaryPair.{0} (d + 2)).map x) =
      (skeletonPair C (d + 2)).map (TopPair.Hom.snd ς x) from h.symm)).mpr (TopPair.Hom.snd ς x).2

variable (K) in
/-- A map of pairs to `(Xₙ, Xₙ₋₁)` read in the complex truncated to dimension `n`. -/
def liftTruncated {n : ℕ} :
    letI := K.toRelCWComplex
    letI := (K.truncated n).toRelCWComplex
    ∀ {P : TopPair.{0}}, (P ⟶ skeletonPair C n) → (P ⟶ skeletonPair (K.skeletonLT (n + 1)) n) :=
  letI := K.toRelCWComplex
  letI := (K.truncated n).toRelCWComplex
  fun ς ↦
  have h1 (x) : (TopPair.Hom.fst ς x).1 ∈ K.skeletonLT (n + 1) :=
    (K.mem_skeletonLT_toRelCWComplex).1 (TopPair.Hom.fst ς x).2
  have h2 (x) : (TopPair.Hom.snd ς x).1 ∈ K.skeletonLT n :=
    (K.mem_skeletonLT_toRelCWComplex).1 (TopPair.Hom.snd ς x).2
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨(TopPair.Hom.fst ς x).1,
      ((K.truncated n).mem_skeletonLT_toRelCWComplex).2 ⟨h1 x, h1 x⟩⟩,
      (continuous_subtype_val.comp (TopPair.Hom.fst ς).hom.continuous).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨(TopPair.Hom.snd ς x).1,
      ((K.truncated n).mem_skeletonLT_toRelCWComplex).2
        ⟨K.skeletonLT_subset_succ _ (h2 x), h2 x⟩⟩,
      (continuous_subtype_val.comp (TopPair.Hom.snd ς).hom.continuous).subtype_mk _⟩)
    (by
      refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
      have h := congrArg Subtype.val (ConcreteCategory.congr_hom (TopPair.Hom.w ς) x)
      exact h)

variable (K) in
theorem liftTruncated_comp {n : ℕ} {P : TopPair.{0}} :
    letI := K.toRelCWComplex
    letI := (K.truncated n).toRelCWComplex
    ∀ ς : P ⟶ skeletonPair C n, K.liftTruncated ς ≫
      skeletonPairMap (K.skeletonLT (n + 1)) C (K.truncationMap n).isCellular n = ς := by
  let := K.toRelCWComplex
  let := (K.truncated n).toRelCWComplex
  intro ς
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, skeletonPairMap_fst]
  ext x : 1
  refine Subtype.ext ?_
  exact congrArg Subtype.val (skeletonMap_apply _ _ (K.truncationMap n).isCellular (n + 1)
    (TopPair.Hom.fst (K.liftTruncated ς) x))

variable (K) in
theorem liftTruncated_homology {n : ℕ} {P : TopPair.{0}} :
    letI := K.toRelCWComplex
    letI := (K.truncated n).toRelCWComplex
    ∀ (ς : P ⟶ skeletonPair C n) (x : (P.singularHomology (ModuleCat.of ℤ ℤ) n : ModuleCat ℤ)),
      ((cellularChainsMap ℤ (K.truncationMap n)).f n).hom
        (TopPair.singularHomologyMap (K.liftTruncated ς) (ModuleCat.of ℤ ℤ) n x) =
      TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) n x := by
  let := K.toRelCWComplex
  let := (K.truncated n).toRelCWComplex
  intro ς x
  refine (ConcreteCategory.congr_hom (cellularChainGroupMap_def (K.skeletonLT (n + 1)) C
    (K.truncationMap n).isCellular (ModuleCat.of ℤ ℤ) n) _).trans ?_
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, liftTruncated_comp]

variable (K) in
theorem comp_skelIso_inv :
    letI := K.toRelCWComplex
    ∀ ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2),
      ς ≫ (K.skelIso (d + 2)).inv = (diskBoundaryPair.{0} (d + 2)).isoOfSubsetRange.hom ≫
        subsetMap (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _) (K.mapsTo_diskRim ς) := by
  let := K.toRelCWComplex
  intro ς
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, skelIso, TopPair.ofSubsetPreimageValIso_inv_fst, TopPair.Hom.fst_comp,
    TopPair.isoOfSubsetRange_hom_fst]
  rfl

variable (K) in
/-- The map `id × ς` on the boundary of the prism `I × Dⁿ`, `n = d + 2`, read on the sphere `Sⁿ`,
for a map of pairs `ς : (Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`. -/
def prismAlong :
    letI := K.toRelCWComplex
    (diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2)) →
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1,
        (RelativeSuspension.pair (K.skelQ (d + 2))).snd) :=
  letI := K.toRelCWComplex
  fun ς ↦ (TopPair.Hom.snd (pairMap (TopPair.Hom.fst ς : TopCat.disk.{0} (d + 2) ⟶ _)
    (K.mapsTo_diskRim ς))).hom.comp (prismSphereMap d)

namespace SkeletonGMap.BelowHomotopy

/-- The obstruction cochain on the relative cylinder after the suspension of cellular chains, for
any map with the prescribed traces, is a homomorphism on `Hₙ₊₁(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁)` given on
maps of pairs by the map on the prism. -/
theorem exists_prismValue (k : a.BelowHomotopy b)
    {F : SkeletonGMap K.cylinder (Y := Y) (d + 2)} (hF : k.Traces F) :
    letI := K.toRelCWComplex
    ∃ φ : ((RelativeSuspension.pair (K.skelQ (d + 2))).singularHomology (ModuleCat.of ℤ ℤ) (d + 3) :
        ModuleCat ℤ) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀),
      (∀ ς : diskBoundaryPair.{0} (d + 3) ⟶ RelativeSuspension.pair (K.skelQ (d + 2)),
        φ (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 3)
          ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (d + 3)).inv 1)) =
        .ofMul (sphereValue hY y₀
          (.mk (k.prismMap.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2))))))) ∧
      ∀ x, ((K.cellularSuspensionIso ℤ (d + 2)).hom ≫
          K.cylinder.simpleObstructionCochain hY y₀ F).hom x =
        φ (suspension (K.skelQ (d + 2)) (ModuleCat.of ℤ ℤ) (d + 2)
          (TopPair.singularHomologyMap (K.skelIso (d + 2)).inv (ModuleCat.of ℤ ℤ) (d + 2) x)) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  let R := ModuleCat.of ℤ ℤ
  refine ⟨(K.cylinder.simpleObstructionCochain hY y₀ F).hom.toLinearMap.comp
    (TopPair.singularHomologyMap (K.suspPairMap (d + 2)) R (d + 3)).hom, fun ς ↦ ?_, fun x ↦ rfl⟩
  have h1 := (K.cylinder.simpleObstructionCochain_pairs hY y₀ F).1 (ς ≫ K.suspPairMap (d + 2))
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h1
  refine h1.trans ?_
  rw [← k.prismMap_unique hF.isBoundary]
  rfl

/-- **The difference cochain** `d(h₀, k, h₁) : Hₙ(Xₙ, Xₙ₋₁) → πₙ(Y)`, `n = d + 2`, of two `G`-maps
`h₀, h₁ : Xₙ → Y` and a `G`-homotopy `k` between their restrictions to `Xₙ₋₁`, for a path connected
`n`-simple `G`-space `Y` (tom Dieck, p. 116). It is minus the composite of the suspension `σ_z` with
the obstruction cochain of the map on `∂I × Xₙ ∪ I × Xₙ₋₁` given by `h₀`, `k` and `h₁`. -/
def simpleDifference (k : a.BelowHomotopy b) :
    (K.cellularChains ℤ).X (d + 2) ⟶ homotopyRep G hY y₀ :=
  haveI := K.isIso_truncationMap (le_refl (d + 2));
  -(inv ((cellularChainsMap ℤ (K.truncationMap (d + 2))).f (d + 2)) ≫
    ((K.truncated (d + 2)).cellularSuspensionIso ℤ (d + 2)).hom ≫
      (K.truncated (d + 2)).cylinder.simpleObstructionCochain hY y₀
        ((k.precomp (K.truncationMap (d + 2))).exists_traces (K.truncated_full (d + 2))).choose)

theorem simpleDifference_truncation (k : a.BelowHomotopy b)
    (x : ((K.truncated (d + 2)).cellularChains ℤ).X (d + 2)) :
    (k.simpleDifference hY y₀).hom
      (((cellularChainsMap ℤ (K.truncationMap (d + 2))).f (d + 2)).hom x) =
    -(((K.truncated (d + 2)).cellularSuspensionIso ℤ (d + 2)).hom ≫
      (K.truncated (d + 2)).cylinder.simpleObstructionCochain hY y₀
        ((k.precomp (K.truncationMap (d + 2))).exists_traces
          (K.truncated_full (d + 2))).choose).hom x := by
  have := K.isIso_truncationMap (le_refl (d + 2))
  let f := (cellularChainsMap ℤ (K.truncationMap (d + 2))).f (d + 2)
  have h1 : f ≫ k.simpleDifference hY y₀ = -(((K.truncated (d + 2)).cellularSuspensionIso ℤ
      (d + 2)).hom ≫ (K.truncated (d + 2)).cylinder.simpleObstructionCochain hY y₀
        ((k.precomp (K.truncationMap (d + 2))).exists_traces
          (K.truncated_full (d + 2))).choose) := by
    rw [simpleDifference, Preadditive.comp_neg, IsIso.hom_inv_id_assoc]
  exact congrArg (fun g ↦ g.hom x) h1

omit [PathConnectedSpace Y] [ContinuousConstSMul G Y] in
theorem prismMap_prismAlong_lift (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2),
      (k.precomp (K.truncationMap (d + 2))).prismMap.comp
        ((K.truncated (d + 2)).prismAlong (K.liftTruncated ς)) =
      k.prismMap.comp (K.prismAlong ς) := by
  let := K.toRelCWComplex
  let := (K.truncated (d + 2)).toRelCWComplex
  intro ς
  refine ContinuousMap.ext fun x ↦ (k.prismMap_precomp (K.truncationMap (d + 2)) _ _ ?_ ?_).symm
  · rfl
  · rfl

/-- **The difference cochain on maps of pairs.** The value on the class of a map of pairs
`ς : (Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`, `n = d + 2`, is the class of the map given by `h₀ ∘ ς`, `k ∘ ς` and
`h₁ ∘ ς` on the sphere `∂(I × Dⁿ)`. -/
theorem simpleDifference_disk (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ ς : diskBoundaryPair.{0} (d + 2) ⟶ skeletonPair C (d + 2),
      (k.simpleDifference hY y₀).hom (TopPair.singularHomologyMap ς (ModuleCat.of ℤ ℤ) (d + 2)
        (diskClass (d + 2))) =
      .ofMul (sphereValue hY y₀ (.mk (k.prismMap.comp (K.prismAlong ς)))) := by
  let := K.toRelCWComplex
  let T := K.truncated (d + 2)
  let := T.toRelCWComplex
  let f := K.truncationMap (d + 2)
  let k' := k.precomp f
  intro ς
  let ς' := K.liftTruncated ς
  obtain ⟨φ, h5, h6⟩ := k'.exists_prismValue hY y₀
    (k'.exists_traces (K.truncated_full (d + 2))).choose_spec
  refine (congrArg (k.simpleDifference hY y₀).hom
    (K.liftTruncated_homology ς (diskClass (d + 2))).symm).trans
      ((k.simpleDifference_truncation hY y₀ _).trans ((congrArg Neg.neg (h6 _)).trans ?_))
  have h8 := pairValue_suspension_disk d hY y₀ k'.prismMap φ h5
    (TopPair.Hom.fst ς' : TopCat.disk.{0} (d + 2) ⟶ _) (T.mapsTo_diskRim ς')
  rw [← T.comp_skelIso_inv, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h8
  refine (congrArg Neg.neg h8).trans ((neg_neg _).trans ?_)
  exact congrArg (fun g ↦ Additive.ofMul (sphereValue hY y₀ (.mk g))) (k.prismMap_prismAlong_lift ς)

/-- **The difference cochain on spherical classes**, for a map `α : Sⁿ → Xₙ` with a point in
`Xₙ₋₁`. -/
theorem simpleDifference_sphere_of_mem (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ α : TopCat.diskBoundary.{0} (d + 3) ⟶ (skeletonPair C (d + 2)).fst,
      α (pole d) ∈ K.skelQ (d + 2) →
      (k.simpleDifference hY y₀).hom ((skeletonPair C (d + 2)).singularHomologyπ (ModuleCat.of ℤ ℤ)
        (d + 2) (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2)
          (sphereClass d))) =
      .ofMul (sphereValue hY y₀ (.mk (a.top.hom.comp (α.hom.comp (sphereToBoundary d))))) -
      .ofMul (sphereValue hY y₀ (.mk (b.top.hom.comp (α.hom.comp (sphereToBoundary d))))) := by
  let := K.toRelCWComplex
  let T := K.truncated (d + 2)
  let := T.toRelCWComplex
  let f := K.truncationMap (d + 2)
  let k' := k.precomp f
  let R := ModuleCat.of ℤ ℤ
  intro α hα
  have h1 (x) : (α x).1 ∈ K.skeletonLT (d + 2 + 1) :=
    (K.mem_skeletonLT_toRelCWComplex).1 (α x).2
  let α' : TopCat.diskBoundary.{0} (d + 3) ⟶
      (skeletonPair (K.skeletonLT (d + 2 + 1)) (d + 2)).fst :=
    TopCat.ofHom ⟨fun x ↦ ⟨(α x).1, (T.mem_skeletonLT_toRelCWComplex).2 ⟨h1 x, h1 x⟩⟩,
      (continuous_subtype_val.comp α.hom.continuous).subtype_mk _⟩
  have h2 : α' (pole d) ∈ T.skelQ (d + 2) :=
    (T.mem_skeletonLT_toRelCWComplex).2 ⟨h1 _, (K.mem_skeletonLT_toRelCWComplex).1 hα⟩
  let s' := SSet.homologyMap (TopCat.toSSet.map α') R (d + 2) (sphereClass d)
  have h3 : ((cellularChainsMap ℤ f).f (d + 2)).hom
      ((skeletonPair (K.skeletonLT (d + 2 + 1)) (d + 2)).singularHomologyπ R (d + 2) s') =
      (skeletonPair C (d + 2)).singularHomologyπ R (d + 2)
        (SSet.homologyMap (TopCat.toSSet.map α) R (d + 2) (sphereClass d)) := by
    let g := skeletonPairMap (K.skeletonLT (d + 2 + 1)) C f.isCellular (d + 2)
    refine (ConcreteCategory.congr_hom (cellularChainGroupMap_def (K.skeletonLT (d + 2 + 1)) C
      f.isCellular R (d + 2)) _).trans ?_
    refine (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality g R (d + 2))
      s').symm.trans ?_
    have h4 : α' ≫ TopPair.Hom.fst g = α := by
      rw [skeletonPairMap_fst]
      ext x : 1
      exact Subtype.ext (congrArg Subtype.val (skeletonMap_apply _ _ f.isCellular
        (d + 2 + 1) (α' x)))
    refine congrArg ((skeletonPair C (d + 2)).singularHomologyπ R (d + 2)) ?_
    rw [← h4, Functor.map_comp, SSet.homologyMap_comp]
    rfl
  obtain ⟨φ, h5, h6⟩ := k'.exists_prismValue hY y₀
    (k'.exists_traces (K.truncated_full (d + 2))).choose_spec
  refine (congrArg (k.simpleDifference hY y₀).hom h3.symm).trans
      ((k.simpleDifference_truncation hY y₀ _).trans ((congrArg Neg.neg (h6 _)).trans ?_))
  have h7 : TopPair.singularHomologyMap (T.skelIso (d + 2)).inv R (d + 2)
      ((skeletonPair (K.skeletonLT (d + 2 + 1)) (d + 2)).singularHomologyπ R (d + 2) s') =
      (TopPair.ofSubset (T.skelQ (d + 2))).singularHomologyπ R (d + 2) s' := by
    refine (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (T.skelIso (d + 2)).inv R (d + 2)) s').symm.trans ?_
    refine congrArg ((TopPair.ofSubset (T.skelQ (d + 2))).singularHomologyπ R (d + 2)) ?_
    have he (W : TopCat.{0}) : SSet.homologyMap (TopCat.toSSet.map (𝟙 W)) R (d + 2) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
    have hi : TopPair.Hom.fst (T.skelIso (d + 2)).inv = 𝟙 _ :=
      TopPair.ofSubsetPreimageValIso_inv_fst
    rw [hi]
    exact ConcreteCategory.congr_hom (he _) s'
  have h8 := pairValue_suspension_sphere d hY y₀ k'.prismMap φ h5 α' h2
  refine (congrArg (fun x ↦ -φ (suspension _ R (d + 2) x)) h7).trans
    ((congrArg Neg.neg h8).trans ((neg_sub _ _).trans ?_))
  refine congrArg₂ (· - ·) ?_ ?_
  · exact congrArg (fun g ↦ Additive.ofMul (sphereValue hY y₀ (.mk g)))
      (ContinuousMap.ext fun x ↦ k'.prismMap_bot _ _)
  · exact congrArg (fun g ↦ Additive.ofMul (sphereValue hY y₀ (.mk g)))
      (ContinuousMap.ext fun x ↦ k'.prismMap_top _ _)

/-- **The difference cochain on spherical classes.** The value on the image of the class of a map
`α : Sⁿ → Xₙ`, `n = d + 2`, is `[h₀ ∘ α] - [h₁ ∘ α]`. -/
theorem simpleDifference_sphere (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ α : TopCat.diskBoundary.{0} (d + 3) ⟶ (skeletonPair C (d + 2)).fst,
      (k.simpleDifference hY y₀).hom ((skeletonPair C (d + 2)).singularHomologyπ (ModuleCat.of ℤ ℤ)
        (d + 2) (SSet.homologyMap (TopCat.toSSet.map α) (ModuleCat.of ℤ ℤ) (d + 2)
          (sphereClass d))) =
      .ofMul (sphereValue hY y₀ (.mk (a.top.hom.comp (α.hom.comp (sphereToBoundary d))))) -
      .ofMul (sphereValue hY y₀ (.mk (b.top.hom.comp (α.hom.comp (sphereToBoundary d))))) := by
  let := K.toRelCWComplex
  let R := ModuleCat.of ℤ ℤ
  intro α
  obtain ⟨c, ⟨γ⟩⟩ := exists_joined_skeletonPair C (d + 1) (α (pole d))
  -- Up to homotopy the map sends the pole to a point of the lower skeleton.
  let p : Ω^ (Fin (d + 2)) (skeletonPair C (d + 2)).fst (α (pole d)) :=
    GenLoop.map α.hom rfl (fundamentalLoop d)
  let q := GenLoop.transport γ p
  let α' := GenLoop.diskBoundaryMap q
  have h1 : α'.hom.Homotopic α.hom := by
    have h2 : GenLoop.diskBoundaryMap p = α := by
      rw [GenLoop.diskBoundaryMap_map α rfl, diskBoundaryMap_fundamentalLoop, Category.id_comp]
    have h3 := (GenLoop.collarHomotopyAlong γ p).homotopic_toSphere.symm.comp
      (.refl (⟨ULift.down, continuous_uliftDown⟩ : C(TopCat.diskBoundary.{0} (d + 3), _)))
    have h5 {y} (r : Ω^ (Fin (d + 2)) (skeletonPair C (d + 2)).fst y) :
        (GenLoop.diskBoundaryMap r).hom =
          (GenLoop.toSphere r).comp ⟨ULift.down, continuous_uliftDown⟩ :=
      ContinuousMap.ext fun x ↦ GenLoop.diskBoundaryMap_apply r x
    rw [← h2, h5, h5]
    exact h3
  have h4 : α' (pole d) ∈ K.skelQ (d + 2) := by
    have h5 : α' (pole d) = (skeletonPair C (d + 2)).map c :=
      (GenLoop.diskBoundaryMap_apply q _).trans (GenLoop.toSphere_sphereNorthPole q)
    rw [h5]
    exact c.2
  have h6 := k.simpleDifference_sphere_of_mem hY y₀ α' h4
  obtain ⟨H⟩ := h1
  have h7 : SSet.homologyMap (TopCat.toSSet.map α') R (d + 2) =
      SSet.homologyMap (TopCat.toSSet.map α) R (d + 2) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := α') (g := α) H R (d + 2)
  rw [h7] at h6
  have h8 (g : C((skeletonPair C (d + 2)).fst, Y)) :
      (.mk (g.comp (α'.hom.comp (sphereToBoundary d))) : ContinuousMap.FreeHomotopySet _ _) =
        .mk (g.comp (α.hom.comp (sphereToBoundary d))) :=
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2
      ((ContinuousMap.Homotopic.refl g).comp (ContinuousMap.Homotopic.comp ⟨H⟩ (.refl _)))
  refine h6.trans (congrArg₂ (· - ·) ?_ ?_)
  · exact congrArg (fun x ↦ Additive.ofMul (sphereValue hY y₀ x)) (h8 a.top.hom)
  · exact congrArg (fun x ↦ Additive.ofMul (sphereValue hY y₀ x)) (h8 b.top.hom)

/-- **tom Dieck II(3.14).** The coboundary of the difference cochain is the difference of the
obstruction cochains, `δ d(h₀, k, h₁) = c^{n+1}(h₀) - c^{n+1}(h₁)`, `n = d + 2`. -/
theorem coboundary_simpleDifference (k : a.BelowHomotopy b) :
    (K.cellularChains ℤ).d (d + 3) (d + 2) ≫ k.simpleDifference hY y₀ =
      K.simpleObstructionCochain hY y₀ a - K.simpleObstructionCochain hY y₀ b := by
  let := K.toRelCWComplex
  refine K.simpleCochain_ext fun i ↦ ?_
  have h1 : ((K.cellularChains ℤ).d (d + 3) (d + 2)).hom (K.cellularBasis ℤ (d + 3) i) =
      skeletonPairπ C (ModuleCat.of ℤ ℤ) (d + 2) (skeletonPairδ C (ModuleCat.of ℤ ℤ) (d + 2)
        (cellularChainBasis C ℤ (d + 3) i)) :=
    (LinearMap.congr_fun (K.cellularChains_d_hom ℤ (d + 2)) _).trans (ConcreteCategory.congr_hom
      (cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ C (ModuleCat.of ℤ ℤ) (d + 2)) _)
  refine (congrArg (k.simpleDifference hY y₀).hom h1).trans ?_
  rw [skeletonPairδ_cellularChainBasis]
  refine (k.simpleDifference_sphere hY y₀ (cellAttachingMap i)).trans ?_
  exact (congrArg₂ (· - ·) (K.simpleObstructionCochain_basis hY y₀ a i)
    (K.simpleObstructionCochain_basis hY y₀ b i)).symm

end SkeletonGMap.BelowHomotopy

end RelGCWComplex

end TopComb
