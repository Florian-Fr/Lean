module

public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.PathComponent
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.Covering.Homeomorph
public import TopComb.GraphBraid.PosetUniversalCover
public import TopComb.Nerve.RetractionCollapse

/-!
# Path components of the order complex of a poset

The path components of the realization of the order complex of a poset `P` are the realizations of
the order complexes of the components of `P`: the sets of the elements that are joined to a fixed
element by a sequence of relations. Such a set is closed upwards and downwards.

## Main results

* `TopComb.exists_homeomorph_pathComponent`: every path component of `|P|` is homeomorphic to
  `|S|` for a subset `S` of `P` that is closed upwards and downwards.
* `TopComb.subsingleton_homotopyGroup_pathComponent_iff`: a point has the same higher homotopy
  groups in its path component and in the whole space, if this space is locally path-connected.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped Topology.Homotopy

namespace TopComb

/-- A point of a locally path-connected space has the same higher homotopy groups in its path
component and in the whole space. -/
theorem subsingleton_homotopyGroup_pathComponent_iff {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (x : X) (n : ℕ) :
    Subsingleton (π_ (n + 2) (pathComponent x) ⟨x, mem_pathComponent_self x⟩) ↔
      Subsingleton (π_ (n + 2) X x) :=
  ((IsCoveringMap.id (X := pathComponent x)).subtypeVal_comp
    (IsClopen.pathComponent x)).subsingleton_homotopyGroup_iff rfl n

/-- If the path component of `x` is homeomorphic to a space `Y` with torsion-free
fundamental group, then the fundamental group at `x` is torsion-free. -/
theorem eq_one_of_isOfFinOrder_of_pathComponent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} (e : pathComponent x ≃ₜ Y)
    (h : ∀ g : FundamentalGroup Y (e ⟨x, mem_pathComponent_self x⟩), IsOfFinOrder g → g = 1)
    {g : FundamentalGroup X x} (hg : IsOfFinOrder g) : g = 1 := by
  let x' : pathComponent x := ⟨x, mem_pathComponent_self x⟩
  let ψ := (FundamentalGroup.pathComponentMulEquiv x x').symm.trans
    (e.toHomotopyEquiv.fundamentalGroupMulEquiv x')
  exact (map_eq_one_iff ψ ψ.injective).1 (h _ (ψ.toMonoidHom.isOfFinOrder hg))

variable {P : Type*} [PartialOrder P]

/-- The points of `|P|` with a positive coordinate at an element of a subset that is closed upwards
and downwards have all their positive coordinates there. -/
theorem openStarRealizationSet_of_isLowerSet_of_isUpperSet {S : Set P} (hl : IsLowerSet S)
    (hu : IsUpperSet S) (x : (orderComplex P).Realization) :
    x ∈ (orderComplex P).openStarRealizationSet S ↔ (x.1.support : Set P) ⊆ S := by
  refine ⟨?_, fun h => setOf_support_subset_subset_openStarRealizationSet _ _ h⟩
  rw [mem_openStarRealizationSet]
  rintro ⟨p, hp, hpx⟩ q hq
  rcases le_or_le_of_mem_orderComplex (support_mem _ x)
    (Finsupp.mem_support_iff.2 hpx.ne') hq with h | h
  · exact hu h hp
  · exact hl h hp

theorem isClopen_openStarRealizationSet {S : Set P} (hl : IsLowerSet S) (hu : IsUpperSet S) :
    IsClopen ((orderComplex P).openStarRealizationSet S) := by
  refine ⟨⟨?_⟩, isOpen_openStarRealizationSet _ _⟩
  have h : ((orderComplex P).openStarRealizationSet S)ᶜ =
      (orderComplex P).openStarRealizationSet Sᶜ := by
    rw [openStarRealizationSet_compl]
    ext x
    exact not_congr (openStarRealizationSet_of_isLowerSet_of_isUpperSet hl hu x)
  rw [h]
  exact isOpen_openStarRealizationSet _ _

open scoped Classical in
/-- The realization of the order complex of a subset that is closed upwards and downwards is the
part of `|P|` over this subset. -/
def orderComplexSubsetHomeomorph {S : Set P} (hl : IsLowerSet S) (hu : IsUpperSet S)
    (s₀ : S) : (orderComplex S).Realization ≃ₜ
      ((orderComplex P).openStarRealizationSet S) := by
  let e : S ↪o P := OrderEmbedding.subtype (· ∈ S)
  let ρ : P →o S := ⟨fun p => if h : p ∈ S then ⟨p, h⟩ else s₀, fun p q h => by
    by_cases hp : p ∈ S
    · have hq : q ∈ S := hu h hp
      simpa [hp, hq] using h
    · have hq : q ∉ S := fun hq => hp (hl h hq)
      simp [hp, hq]⟩
  have hρ : ∀ s : S, ρ (e s) = s := fun s => dite_eq_left s.2
  have hsupp : ∀ (y : (orderComplex S).Realization) (p : P),
      p ∈ ((orderComplexMap (e : S →o P)).realizationMap y).1.support → p ∈ S := by
    intro y p hp
    rw [SimplicialMap.realizationMap_val] at hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    rw [coe_orderComplexMap]
    exact s.2
  refine
    { toFun := fun y => ⟨(orderComplexMap (e : S →o P)).realizationMap y,
        (openStarRealizationSet_of_isLowerSet_of_isUpperSet hl hu _).2 (hsupp y)⟩
      invFun := fun x => (orderComplexMap ρ).realizationMap x.1
      left_inv := fun y => congrFun (congrArg DFunLike.coe
        (Nerve.realizationMap_comp_of_leftInverse hρ)) y
      right_inv := fun x => Subtype.ext (Subtype.ext ?_)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hx := (openStarRealizationSet_of_isLowerSet_of_isUpperSet hl hu _).1 x.2
  change ((orderComplexMap (e : S →o P)).realizationMap
    ((orderComplexMap ρ).realizationMap x.1)).1 = x.1.1
  rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp, coe_orderComplexMap, coe_orderComplexMap]
  refine (Finsupp.mapDomain_congr fun p hp => ?_).trans Finsupp.mapDomain_id
  have hp' : p ∈ S := hx hp
  exact congrArg Subtype.val (dite_eq_left hp' : ρ p = ⟨p, hp'⟩)

/-- **The path components of the order complex of a poset.** Every path component of `|P|` is
homeomorphic to `|S|` for a subset `S` of `P` that is closed upwards and downwards. -/
theorem exists_homeomorph_pathComponent (x : (orderComplex P).Realization) :
    ∃ S : Set P, IsLowerSet S ∧ IsUpperSet S ∧
      Nonempty ((orderComplex S).Realization ≃ₜ pathComponent x) := by
  classical
  obtain ⟨p, hp⟩ := (mem_orderComplex_iff'.1 (support_mem _ x)).1
  let S : Set P := {q | Nonempty ((orderComplex P).EdgePath p q)}
  have hu : IsUpperSet S := fun q r h ⟨c⟩ =>
    ⟨c.append (.cons (isEdge_orderComplex_of_le h) .nil)⟩
  have hl : IsLowerSet S := fun q r h ⟨c⟩ =>
    ⟨c.append (.cons (isEdge_orderComplex_of_le h).symm .nil)⟩
  have hpS : p ∈ S := ⟨.nil⟩
  let e := orderComplexSubsetHomeomorph hl hu ⟨p, hpS⟩
  have hcl := isClopen_openStarRealizationSet hl hu
  have hlift : ∀ (q r : P) (c : (orderComplex P).EdgePath q r) (hq : q ∈ S) (hr : r ∈ S),
      Nonempty ((orderComplex S).EdgePath ⟨q, hq⟩ ⟨r, hr⟩) := by
    intro q r c
    induction c with
    | nil => exact fun _ _ => ⟨.nil⟩
    | @cons a b c h c ih =>
      intro ha hc
      obtain ⟨σ, hσ, h1, h2⟩ := (isEdge_iff _).1 h
      rcases le_or_le_of_mem_orderComplex hσ h1 h2 with h' | h'
      · obtain ⟨d⟩ := ih (hu h' ha) hc
        exact ⟨.cons (isEdge_orderComplex_of_le (P := S) (p := ⟨a, ha⟩) (q := ⟨b, _⟩) h') d⟩
      · obtain ⟨d⟩ := ih (hl h' ha) hc
        exact ⟨.cons (isEdge_orderComplex_of_le (P := S) (p := ⟨b, _⟩) (q := ⟨a, ha⟩) h').symm d⟩
  have hpc : PathConnectedSpace (orderComplex S).Realization :=
    pathConnectedSpace_realization_of_edgePath _ ⟨p, hpS⟩ fun ⟨q, hq⟩ => hlift p q hq.some hpS hq
  have hxS : x ∈ (orderComplex P).openStarRealizationSet S :=
    (mem_openStarRealizationSet _ _).2 ⟨p, hpS, Realization.pos_of_mem_support _ x hp⟩
  have heq : (orderComplex P).openStarRealizationSet S = pathComponent x := by
    refine Subset.antisymm ?_ ?_
    · have : PathConnectedSpace ((orderComplex P).openStarRealizationSet S) :=
        e.surjective.pathConnectedSpace e.continuous
      exact (isPathConnected_iff_pathConnectedSpace.2 this).subset_pathComponent hxS
    · exact ((isPathConnected_pathComponent (x := x)).isConnected.isPreconnected.subset_isClopen
        hcl ⟨x, mem_pathComponent_self x, hxS⟩)
  exact ⟨S, hl, hu, ⟨e.trans (Homeomorph.setCongr heq)⟩⟩

end TopComb
