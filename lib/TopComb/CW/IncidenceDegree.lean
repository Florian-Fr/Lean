module

public import TauCeti.AlgebraicTopology.Cellular.LocalDegree

/-!
# Incidence numbers as degrees after the collapse of the other cells

Let `X` be a relative CW complex, `i` a cell of dimension `n`, and `p` a map from the `n`-skeleton
to a space `S` which sends the complement of the open cell `i` to a point `y`. For example, `p` is
the quotient map to the sphere that belongs to the cell `i`. The coefficient of `i` in the image of
a class `a ∈ Hₙ(Xⁿ)` in the cellular chains is determined by the class `p_*(a)`: this class is, in
`Hₙ(S, y)`, the multiple by the coefficient of the class of the composite of `p` with the
characteristic map of `i`. In particular, the incidence number of `i` in the boundary of an
`(n + 1)`-cell `j` is the degree of the composite of the attaching map of `j` with `p`.

## Main declarations

* `TopComb.collapsePairMap`: the map of pairs given by `p`;
* `TopComb.collapsedCellClass`: the class of the composite of `p` with the characteristic map;
* `TopComb.singularHomologyπ_collapse`: the coefficient of a cell from the collapse map;
* `TopComb.singularHomologyπ_collapse_cellAttachingMap`: the incidence number as a degree.
-/

@[expose] public section

open CategoryTheory Limits Topology Topology.RelCWComplex TauCeti Set

noncomputable section

universe w

namespace TopComb

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {n : ℕ} {S : TopCat.{w}} (p : skeletonObj C (n + 1) ⟶ S) (y : S)

/-- A map from the `n`-skeleton that sends the skeleton below to a point `y`, as a map of pairs to
the pair of the target and the point. -/
def collapsePairMap (hy : ∀ x : skeletonObj C (n + 1),
    (x : X) ∈ (skeletonLT C (n : ℕ∞) : Set X) → p x = y) :
    skeletonPair C n ⟶ TopPair.ofSubset ({y} : Set S) :=
  TopPair.ofHom p (TopCat.ofHom ⟨fun x => ⟨p ⟨x.1, skeletonLT_subset_skeletonLT_succ C n x.2⟩,
    hy _ x.2⟩, by fun_prop⟩) rfl

/-- The points of the open cell `i` are not in the skeleton below, so a map that sends the
complement of the open cell to `y` sends the skeleton below to `y`. -/
theorem collapse_eq_of_mem_skeletonLT {i : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y)
    (x : skeletonObj C (n + 1)) (hx : (x : X) ∈ (skeletonLT C (n : ℕ∞) : Set X)) : p x = y :=
  hp x fun h => notMem_skeletonLT_of_mem_openCell n h hx

variable (R : Type w) [Ring R]

/-- The class of the composite of the characteristic map of the cell `i` with a map that sends the
complement of the open cell to a point. -/
def collapsedCellClass {i : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y) :
    ((TopPair.ofSubset ({y} : Set S)).singularHomology (ModuleCat.of R R) n : ModuleCat.{w} R) :=
  TopPair.singularHomologyMap (characteristicCellPairMap C i ≫
    collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp)) (ModuleCat.of R R) n
      ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) n).inv 1)

/-- The collapse map sends the basis vector of a cell to the class of the composite of the collapse
map with the characteristic map of the cell. -/
theorem singularHomologyMap_collapse_cellularChainBasis {i : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y) (k : cell C n) :
    TopPair.singularHomologyMap (collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp))
      (ModuleCat.of R R) n (cellularChainBasis C R n k) =
        TopPair.singularHomologyMap (characteristicCellPairMap C k ≫
          collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp)) (ModuleCat.of R R) n
            ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) n).inv 1) := by
  have h := ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap C
    (ModuleCat.of R R) n k
  have h1 := congrArg (fun g => g.hom (1 : R)) h
  rw [cellularChainBasis_apply, TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap (collapsePairMap C p y
    (collapse_eq_of_mem_skeletonLT C p y hp)) (ModuleCat.of R R) n) h1

/-- The composite of the collapse map with the characteristic map of a cell different from `i`
induces zero in relative homology. -/
theorem singularHomologyMap_collapse_of_ne {i k : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y) (hk : k ≠ i) :
    TopPair.singularHomologyMap (characteristicCellPairMap C k ≫
      collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp)) (ModuleCat.of R R) n = 0 := by
  have hmiss : ∀ z : TopCat.disk.{w} n, p (cellDiskHom k z) = y := fun z => by
    refine hp _ fun hz => ?_
    refine (disjoint_closedCell_openCell_of_ne n le_rfl
      (fun h ↦ hk (eq_of_heq (Sigma.mk.inj_iff.1 h).2))).notMem_of_mem_left ?_ hz
    exact ⟨_, (diskHomeomorphClosedBall n z).2, (coe_cellDiskHom_apply k z).symm⟩
  let g : TopCat.disk.{w} n ⟶ TopCat.of ({y} : Set S) :=
    TopCat.ofHom ⟨fun z => ⟨p (cellDiskHom k z), hmiss z⟩, by fun_prop⟩
  exact TopPair.singularHomologyMap_eq_zero_of_fac _ _ g
    (congrArg (fun f => f ≫ p) (characteristicCellPairMap_fst C k).symm) n

/-- **The coefficient of a cell from the collapse map.** Let `p` be a map from the `n`-skeleton to a
space that sends the complement of the open cell `i` to a point `y`. For a class `a` in the homology
of the `n`-skeleton, the image of `p_*(a)` in the homology relative to `y` is the multiple of the
class of the composite of `p` with the characteristic map of `i` by the coefficient of `i` in the
cellular chain of `a`. -/
theorem singularHomologyπ_collapse {i : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y)
    (a : ((TopCat.toSSet.obj (skeletonObj C (n + 1))).homology (ModuleCat.of R R) n :
      ModuleCat.{w} R)) :
    (TopPair.ofSubset ({y} : Set S)).singularHomologyπ (ModuleCat.of R R) n
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n a) =
        (cellularChainBasis C R n).repr (skeletonPairπ C (ModuleCat.of R R) n a) i •
          collapsedCellClass C p y R hp := by
  have hπ := congrArg (fun g => g.hom a) (SSetPair.homologyπ_naturality (TopPair.toSSetPair.map
    (collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp))) (ModuleCat.of R R) n)
  refine hπ.trans ?_
  let P := collapsePairMap C p y (collapse_eq_of_mem_skeletonLT C p y hp)
  let c := (cellularChainBasis C R n).repr (skeletonPairπ C (ModuleCat.of R R) n a)
  have hc : skeletonPairπ C (ModuleCat.of R R) n a =
      c.sum fun k r => r • cellularChainBasis C R n k :=
    ((cellularChainBasis C R n).linearCombination_repr _).symm
  change TopPair.singularHomologyMap P (ModuleCat.of R R) n
    (skeletonPairπ C (ModuleCat.of R R) n a) = c i • _
  rw [hc, map_finsuppSum, Finsupp.sum, Finset.sum_eq_single i]
  · rw [map_smul]
    exact congrArg (c i • ·) (singularHomologyMap_collapse_cellularChainBasis C p y R hp i)
  · intro k _ hk
    rw [map_smul, singularHomologyMap_collapse_cellularChainBasis C p y R hp k,
      singularHomologyMap_collapse_of_ne C p y R hp hk]
    exact smul_zero _
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, zero_smul, map_zero]

/-- **The incidence number as a degree.** Let `j` be a cell of dimension `n + 1`, and let `p` be a
map from the `n`-skeleton to a space that sends the complement of the open `n`-cell `i` to a point
`y`. The composite of `p` with the attaching map of `j` sends the fundamental class of the boundary
sphere, in the homology relative to `y`, to the multiple of the class of the composite of `p` with
the characteristic map of `i` by the incidence number. -/
theorem singularHomologyπ_collapse_cellAttachingMap {i : cell C n}
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n i → p x = y) (j : cell C (n + 1)) :
    (TopPair.ofSubset ({y} : Set S)).singularHomologyπ (ModuleCat.of R R) n
      (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j ≫ p)) (ModuleCat.of R R) n
        ((reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1))) =
      cellularIncidence C R n i j • collapsedCellClass C p y R hp := by
  rw [Functor.map_comp, SSet.homologyMap_comp, ← cellularBoundaryColumn_apply,
    cellularBoundaryColumn_eq_attaching]
  exact singularHomologyπ_collapse C p y R hp _

end TopComb
