module

public import TopComb.EquivariantHopf.SimpleDifferences.ObstructionClass
public import TopComb.GCW.ObstructionLie.DiscreteChains
public import TopComb.GCW.ObstructionLie.HomotopyTheory
public import TopComb.GCW.RealizationSequence

/-!
# The obstruction theory of a discrete group

T. tom Dieck, *Transformation Groups*, II(3.10)–(3.17). For a discrete group `G` the obstruction
cocycles and difference cochains over the component group are those of the cellular complex of the
ordinary relative CW complex `(X, A)`, for coefficients in homology groups
(`TopComb.RelGCWComplex.discreteCochains_cochain`,
`TopComb.RelGCWComplex.discreteCochains_difference`) and in homotopy groups
(`TopComb.RelGCWComplex.discreteCochains_simpleCochain`,
`TopComb.RelGCWComplex.discreteCochains_simpleDifference`). Hence the statements for discrete groups
follow from the ones for topological groups; this is carried out for the exact sequence (3.10).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti unitInterval

namespace TopComb.RelGCWComplex

open SkeletonGMap SkeletonGMap.BelowHomotopy PairDifference SimpleTarget

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (N : Subgroup G) [N.Normal] [PathConnectedSpace N]
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-! ### Coefficients in homology groups -/

section Homology

variable {n : ℕ} {a b : SkeletonGMap K (Y := Y) n}

/-- The obstruction cocycles agree. -/
theorem discreteCochains_cochain (a : SkeletonGMap K (Y := Y) n) :
    K.discreteCochains ℤ (homologyCoefficients N Y n) (n + 1) (HomologyObstruction.cochain N a) =
      K.obstructionCochain ℤ a := by
  let := K.toRelCWComplex
  refine K.discreteCochains_eq ℤ _ fun x ↦ ?_
  exact ConcreteCategory.congr_hom
    (boundaryHom_precomp (K.stagePairIso (n + 1)).hom a.top n) x

/-- The difference cochains agree. -/
theorem discreteCochains_difference (k : a.BelowHomotopy b) :
    K.discreteCochains ℤ (homologyCoefficients N Y n) n (HomologyObstruction.difference N k) =
      k.difference ℤ := by
  let := K.toRelCWComplex
  obtain ⟨f, e, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  refine K.discreteCochains_eq ℤ _ fun x ↦ ?_
  rw [k.difference_eq ℤ e F hF]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (HomologyObstruction.differenceHom_eq k e F hF) x).symm
  exact ConcreteCategory.congr_hom (precomp_homology ℤ (K.stagePairIso n).hom f.top b.top
    (map_comp_top_eq e) f.toHom b.toHom e.comp_eq rfl rfl n) x

variable [DiscreteTopology (G ⧸ N)]

/-- The obstruction classes agree. -/
theorem discreteCohomologyIso_obstructionClass (hY : HurewiczTarget Y n)
    (a : SkeletonGMap K (Y := Y) n) :
    (K.discreteCohomologyIso ℤ (homologyCoefficients N Y n) (n + 1)).hom
      ((hY.obstructionTheory N).obstructionClass a) = K.obstructionClass ℤ a :=
  K.discreteCohomologyIso_class _ _ (K.discreteCochains_cochain N a) _ _

/-- The classes `γ(a, k, b)` agree. -/
theorem discreteCohomologyIso_gamma (hY : HurewiczTarget Y n) (k : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) :
    (K.discreteCohomologyIso ℤ (homologyCoefficients N Y n) n).hom
      ((hY.obstructionTheory N).gamma k ha hb) = k.gammaExtended ha hb :=
  K.discreteCohomologyIso_class _ _ (K.discreteCochains_difference N k) _ _

end Homology

/-! ### Coefficients in homotopy groups -/

section Homotopy

variable [PathConnectedSpace Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
  {a b : SkeletonGMap K (Y := Y) (d + 2)} [DiscreteTopology (G ⧸ N)]

omit [T2Space X] [N.Normal] [PathConnectedSpace N] [DiscreteTopology (G ⧸ N)] in
/-- The identification of the chain groups on the class of a map of pairs from `(Dⁿ, Sⁿ⁻¹)`. -/
theorem stageEquiv_classOfDisk [T2Space X] {n : ℕ}
    (ς : diskBoundaryPair.{0} n ⟶ K.filteredPair n) :
    letI := K.toRelCWComplex
    K.stageEquiv ℤ n (K.classOfDisk ς) =
      TopPair.singularHomologyMap (ς ≫ (K.stagePairIso n).hom) (ModuleCat.of ℤ ℤ) n
        (diskClass n) := by
  let := K.toRelCWComplex
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  rfl

/-- The obstruction cocycles agree. -/
theorem discreteCochains_simpleCochain (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.discreteCochains ℤ (homotopyCoefficients N hY y₀) (d + 3)
      (HomotopyObstruction.cochain N hY y₀ a) = K.simpleObstructionCochain hY y₀ a := by
  let := K.toRelCWComplex
  refine K.discreteCochains_eq ℤ _ fun x ↦ ?_
  have h : (K.simpleObstructionCochain hY y₀ a).hom.toLinearMap ∘ₗ
      (K.stageEquiv ℤ (d + 3)).toLinearMap =
        (HomotopyObstruction.cochain N hY y₀ a).hom.toLinearMap := by
    refine K.hom_ext_disks N fun ς ↦ ?_
    refine (congrArg (K.simpleObstructionCochain hY y₀ a).hom
      (K.stageEquiv_classOfDisk ς)).trans ?_
    refine ((K.simpleObstructionCochain_pairs hY y₀ a).1 _).trans ?_
    exact (HomotopyObstruction.cochain_classOfDisk N hY y₀ a ς).symm
  exact LinearMap.congr_fun h x

/-- The difference cochains agree. -/
theorem discreteCochains_simpleDifference (k : a.BelowHomotopy b) :
    K.discreteCochains ℤ (homotopyCoefficients N hY y₀) (d + 2)
      (HomotopyObstruction.difference hY y₀ N k) = k.simpleDifference hY y₀ := by
  let := K.toRelCWComplex
  refine K.discreteCochains_eq ℤ _ fun x ↦ ?_
  have h : (k.simpleDifference hY y₀).hom.toLinearMap ∘ₗ
      (K.stageEquiv ℤ (d + 2)).toLinearMap =
        (HomotopyObstruction.difference hY y₀ N k).hom.toLinearMap := by
    refine K.hom_ext_disks N fun ς ↦ ?_
    refine (congrArg (k.simpleDifference hY y₀).hom (K.stageEquiv_classOfDisk ς)).trans ?_
    refine (k.simpleDifference_disk hY y₀ _).trans (Eq.trans ?_
      (HomotopyObstruction.difference_disk hY y₀ N k ς).symm)
    have hw (w : (RelativeSuspension.pair (diskRim d)).snd) :
        k.prismMap (TopPair.Hom.snd (RelativeSuspension.pairMap
          (TopPair.Hom.fst (ς ≫ (K.stagePairIso (d + 2)).hom) : TopCat.disk.{0} (d + 2) ⟶ _)
          (K.mapsTo_diskRim _)) w) =
        HomotopyObstruction.alongDisk (HomotopyObstruction.prismMap k) ς w := by
      obtain ⟨⟨t, z⟩, h⟩ := w
      rcases id h with h' | h' | h'
      · obtain rfl : t = 0 := h'
        exact (k.prismMap_bot _ _).trans
          (HomotopyObstruction.prismMap_bot k (TopPair.Hom.fst ς z) _).symm
      · obtain rfl : t = 1 := h'
        exact (k.prismMap_top _ _).trans
          (HomotopyObstruction.prismMap_top k (TopPair.Hom.fst ς z) _).symm
      · exact (k.prismMap_side t _ (K.mapsTo_diskRim _ h') _).trans
          (HomotopyObstruction.prismMap_side k t (TopPair.Hom.fst ς z)
            (HomotopyObstruction.mapsTo_rim ς h') _).symm
    exact congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk u)))
      (ContinuousMap.ext fun x ↦ hw (prismSphereMap d x))
  exact LinearMap.congr_fun h x

/-- The obstruction classes agree. -/
theorem discreteCohomologyIso_simpleObstructionClass (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.discreteCohomologyIso ℤ (homotopyCoefficients N hY y₀) (d + 3)).hom
      ((SimpleTarget.obstructionTheory N hY y₀).obstructionClass a) =
        K.simpleObstructionClass hY y₀ a :=
  K.discreteCohomologyIso_class _ _ (K.discreteCochains_simpleCochain N hY y₀ a) _ _

end Homotopy

end TopComb.RelGCWComplex
