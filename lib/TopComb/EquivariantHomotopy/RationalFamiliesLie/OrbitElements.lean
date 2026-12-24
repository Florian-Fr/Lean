module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.BurnsideRingLie.PrimeIdeals
public import TopComb.TransformationGroups.SubgroupSpace.FixedPoints
public import TopComb.EquivariantHomotopy.FamilyHomology.Pairs

/-!
# Restriction to closed subgroups and the elements `[U/K]`

Let `K ⊆ U` be closed subgroups of the compact Lie group `G`.

* `LieBurnsideRing.resOfLE`: the restriction `s : A(U) → A(K)`; `LieBurnsideRing.resSubgroup`:
  the restriction `s : A(G) → A(U)`;
* `LieBurnsideRing.orbitIn hKU`: the element `[U/K] ∈ A(U)`;
* `LieBurnsideRing.mem_closure_orbitIn`: an element `x ∈ A(U)` with `φ_U(x) = 0` is an integral
  linear combination of elements `[U/K]` for closed subgroups `K` of `U` with `K ≠ U`. So an
  arbitrary `x` has the form `φ_U(x) [U/U] + ∑ a_j [U/K_j]`;
* `cosetMap hKU`: the `G`-map `G/K → G/U`.

See T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(2.12), p. 243, and the proof of
IV.(10.3), p. 287.
-/

@[expose] public section

noncomputable section

namespace TopComb

/-- The `G`-map `G/K → G/U` for subgroups `K ⊆ U`. -/
def cosetMap {G : Type*} [Group G] [TopologicalSpace G] {K U : Subgroup G} (h : K ≤ U) :
    EquivariantMap G (G ⧸ K) (G ⧸ U) :=
  ⟨⟨Subgroup.quotientMapOfLE h, continuous_quot_lift _ continuous_quot_mk⟩, fun g x => by
    induction x using QuotientGroup.induction_on with
    | H x => rfl⟩

/-- The map `G/K → G/U` is `g K ↦ g U`. -/
theorem cosetMap_mk {G : Type*} [Group G] [TopologicalSpace G] {K U : Subgroup G} (h : K ≤ U)
    (g : G) : cosetMap h (g : G ⧸ K) = (g : G ⧸ U) := rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-- The restriction `s : A(G) → A(U)` to a closed subgroup `U`. -/
def resSubgroup (U : SubgroupSpace G) : LieBurnsideRing G →+* LieBurnsideRing U.toSubgroup :=
  res U.toSubgroup.subtype continuous_subtype_val

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- The inclusion `K → U` of subgroups `K ⊆ U` of `G` is continuous. -/
theorem _root_.TopComb.continuous_inclusion_subgroup {K U : Subgroup G} (h : K ≤ U) :
    Continuous (Subgroup.inclusion h) :=
  continuous_subtype_val.subtype_mk _

/-- The restriction `s : A(U) → A(K)` for closed subgroups `K ⊆ U` of `G`. -/
def resOfLE {K U : SubgroupSpace G} (h : K.toSubgroup ≤ U.toSubgroup) :
    LieBurnsideRing U.toSubgroup →+* LieBurnsideRing K.toSubgroup :=
  res (Subgroup.inclusion h) (continuous_inclusion_subgroup h)

/-- `φ_K(s(x)) = φ_K(x)` for closed subgroups `K ⊆ U` of `G` and the restriction `s(x) ∈ A(U)`. -/
theorem mark_resSubgroup (U : SubgroupSpace G) (K : SubgroupSpace U.toSubgroup)
    (x : LieBurnsideRing G) : mark K (resSubgroup U x) =
      mark (.mk (K.toSubgroup.map U.toSubgroup.subtype)
        (K.isClosed.isCompact.image continuous_subtype_val).isClosed) x :=
  mark_res _ _ K x

/-- `φ_U(s(x)) = φ_U(x)` for the restriction `s(x) ∈ A(U)` of `x ∈ A(G)`. -/
theorem mark_top_resSubgroup (U : SubgroupSpace G) (x : LieBurnsideRing G) :
    mark (⊤ : SubgroupSpace U.toSubgroup) (resSubgroup U x) = mark U x := by
  rw [mark_resSubgroup]
  refine congrArg (fun L => mark L x) (SubgroupSpace.toSubgroup_injective ?_)
  refine Subgroup.ext fun g => ⟨?_, fun hg => ⟨⟨g, hg⟩, trivial, rfl⟩⟩
  rintro ⟨g, -, rfl⟩
  exact g.2

/-- The restrictions `A(G) → A(U) → A(K)` compose to the restriction `A(G) → A(K)`. -/
theorem resOfLE_resSubgroup {K U : SubgroupSpace G} (h : K.toSubgroup ≤ U.toSubgroup)
    (x : LieBurnsideRing G) : resOfLE h (resSubgroup U x) = resSubgroup K x := by
  refine ext_mark fun L => ?_
  rw [resOfLE, mark_res, mark_resSubgroup, mark_resSubgroup]
  refine congrArg (fun L => mark L x) (SubgroupSpace.toSubgroup_injective ?_)
  exact Subgroup.map_map _ _ _

/-- The element `[U/K] ∈ A(U)` for closed subgroups `K ⊆ U` of `G`. For arbitrary closed subgroups
it is `[U/(K ∩ U)]`. -/
def orbitIn (K U : SubgroupSpace G) : LieBurnsideRing U.toSubgroup := orbit (U.restrict K)

/-- **The decomposition `x = φ_U(x) [U/U] + ∑ a_j [U/K_j]`** in the form for `φ_U(x) = 0`: an
element `x ∈ A(U)` with `φ_U(x) = 0` is an integral linear combination of the elements `[U/K]`,
`K ⊂ U` a proper closed subgroup. -/
theorem mem_closure_orbitIn (U : SubgroupSpace G) {x : LieBurnsideRing U.toSubgroup}
    (hx : mark ⊤ x = 0) : x ∈ AddSubgroup.closure
      {z | ∃ K : SubgroupSpace G, K.toSubgroup < U.toSubgroup ∧ z = orbitIn K U} := by
  obtain ⟨a, ha, h1⟩ := orbit_mul_eq (⊤ : SubgroupSpace U.toSubgroup) x
  rw [hx, zero_smul, zero_add, orbit_top, one_mul] at h1
  rw [h1]
  refine AddSubgroup.sum_mem _ fun c hc => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
  let L : SubgroupSpace U.toSubgroup := c.1.rep
  have hL : L ≠ ⊤ := fun h => (ha c (Finsupp.mem_support_iff.1 hc)).2 (by
    rw [← c.1.mk_rep]
    exact congrArg SubgroupClassSpace.mk h)
  let K : SubgroupSpace G := .mk (L.toSubgroup.map U.toSubgroup.subtype)
    (L.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hKU : U.restrict K = L := SubgroupSpace.toSubgroup_injective
    (Subgroup.comap_map_eq_self_of_injective U.toSubgroup.subtype_injective _)
  refine ⟨K, lt_of_le_of_ne ?_ fun h => hL ?_, congrArg orbit hKU.symm⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2
  · rw [← hKU]
    refine SubgroupSpace.toSubgroup_injective
      (Subgroup.ext fun g => ⟨fun _ => trivial, fun _ => ?_⟩)
    change (g : G) ∈ K.toSubgroup
    rw [h]
    exact g.2

end LieBurnsideRing

end TopComb
