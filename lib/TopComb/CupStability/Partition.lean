module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Partition submodules of singular cohomology

For a partition of `q`, take the submodule of `H^q(X; k)` spanned by cup products whose
factor degrees are the parts of the partition. The factors are indexed by positions in
the sorted list of parts, so repeated degrees allow distinct factors.

Section 5 and the proof of Theorem 24 of arXiv:2212.01633 use these submodules with
mod-2 coefficients. Naturality and homotopy invariance hold over any commutative ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TopComb.CupStability

variable (k : Type u) [CommRing k]

/-- Singular cohomology with coefficients in the ring `k`. -/
abbrev H (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} k :=
  X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n

/-- The cup product with factor degrees `s`, with the unit class as the empty product. -/
def cupProduct (X : TopCat.{u}) : (s : List ℕ) → {n : ℕ} → s.sum = n →
    ((i : Fin s.length) → H k X (s.get i)) → H k X n
  | [], _, h, _ => by subst h; exact X.singularCohomologyZeroOne
  | p :: s, n, h, a =>
    X.singularCup k (λ_ _).inv (λ_ _).hom p s.sum n ((List.sum_cons).symm.trans h)
      (a 0) (cupProduct X s rfl fun i ↦ a i.succ)

variable {X Y : TopCat.{u}} {q : ℕ}

/-- Pullback of a cup product pulls back each factor, as in the proof of Theorem 24
of arXiv:2212.01633. -/
theorem pull_cupProduct (f : X ⟶ Y) (s : List ℕ) (h : s.sum = q)
    (a : (i : Fin s.length) → H k Y (s.get i)) :
    TopCat.singularCohomologyMap f q (cupProduct k Y s h a) =
      cupProduct k X s h (fun i ↦ TopCat.singularCohomologyMap f _ (a i)) := by
  induction s generalizing q with
  | nil =>
    subst h
    exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne f
  | cons p s ih =>
    erw [cupProduct, cupProduct, ← TopCat.singularCup_naturality, ih]
    rfl

/-- The degree list of a partition sums to the prescribed degree. -/
theorem sum_sort_parts (P : Nat.Partition q) : (P.parts.sort (· ≤ ·)).sum = q := by
  rw [← Multiset.sum_coe, Multiset.sort_eq, P.parts_sum]

/-- The image of the cup product for the partition `P`, Section 5 of arXiv:2212.01633. -/
def partitionImage (P : Nat.Partition q) (X : TopCat.{u}) : Submodule k (H k X q) :=
  Submodule.span k (Set.range (cupProduct k X _ (sum_sort_parts P)))

/-- Pullback preserves the partition submodule, Theorem 24 of arXiv:2212.01633. -/
theorem pull_mem_partitionImage (P : Nat.Partition q) (f : X ⟶ Y) :
    ∀ x ∈ partitionImage k P Y, TopCat.singularCohomologyMap f q x ∈ partitionImage k P X := by
  change partitionImage k P Y ≤ (partitionImage k P X).comap
    (TopCat.singularCohomologyMap f q).hom
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨_, (pull_cupProduct k f _ _ a).symm⟩

/-- Restriction of the cohomology pullback to the partition submodule. -/
def partitionMap (P : Nat.Partition q) (f : X ⟶ Y) :
    ModuleCat.of k (partitionImage k P Y) ⟶ ModuleCat.of k (partitionImage k P X) :=
  ModuleCat.ofHom ((TopCat.singularCohomologyMap f q).hom.restrict (pull_mem_partitionImage k P f))

/-- The partition submodule as a contravariant functor, Section 5 of arXiv:2212.01633.
The opposite target records the direction of the restriction maps. -/
def partitionFunctor (P : Nat.Partition q) : TopCat.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ where
  obj X := Opposite.op (ModuleCat.of k (partitionImage k P X))
  map f := (partitionMap k P f).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id X q) a.val
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g q) a.val

/-- Homotopic maps induce equal pullbacks on the partition submodule. -/
theorem partitionFunctor_map_eq_of_homotopic (P : Nat.Partition q) {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (partitionFunctor k P).map f = (partitionFunctor k P).map g := by
  obtain ⟨Hfg⟩ := h
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (TopCat.Homotopy.congr_singularCohomologyMap (f := f) (g := g) Hfg _ k _ q) a.val

end TopComb.CupStability
