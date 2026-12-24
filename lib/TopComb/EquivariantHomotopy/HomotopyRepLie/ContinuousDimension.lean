module

public import TopComb.EquivariantHomotopy.HomotopyRepLie.SphericalSpaces
public import TopComb.EquivariantHomotopy.TorusRep.RepresentationGroups
public import TopComb.TransformationGroups.SubgroupSpace.FixedPoints

/-!
# The dimension homomorphism of a compact Lie group

T. tom Dieck, *Transformation Groups*, II (10.3), (10.7) and (10.9), pp. 169–171. Let `G` be a
compact Lie group and let `ψ(G)` be the space of the conjugacy classes of closed subgroups
(`SubgroupClassSpace G`).

* `HomotopyRep.isLocallyConstant_classFunction`: a function on `ψ(G)` whose value at `(H)` depends
  only on the fixed set `X^H` is locally constant, if `X` has finitely many orbit types. Near `(H)`
  every class contains a subgroup `K ⊆ H` with `X^K = X^H`.
* `HomotopyRep.isLocallyConstant_dimension`: the dimension function of a space with spherical fixed
  sets and finitely many orbit types is a continuous function `ψ(G) → ℤ`.
* `HomotopyRep.continuousTypes G`: the monoid of the `G`-homotopy types with spherical fixed sets
  and continuous dimension function. It contains the monoids of the generalized homotopy
  representations and of the linear spheres.
* `HomotopyRep.classDim`: the dimension homomorphism `Dim : V(G) → C(ψ(G), ℤ)` of (10.9), for each
  of the homotopy representation groups.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u v

namespace TopComb.HomotopyRep

open HomotopySphere GHType TorusRep

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Class functions given by the fixed sets are continuous.** Let the compact Lie group `G` act
on a Hausdorff space `X` with finitely many orbit types. A function on the space `ψ(G)` of the
classes of closed subgroups is locally constant if its value at `(H)` depends only on `X^H`. -/
theorem isLocallyConstant_classFunction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) {E : Type*}
    {φ : SubgroupClassSpace G → E}
    (hφ : ∀ H K : SubgroupSpace G, K ≤ H →
      fixedPoints K.toSubgroup X = fixedPoints H.toSubgroup X → φ (.mk K) = φ (.mk H)) :
    IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  filter_upwards [SubgroupClassSpace.eventually_exists_fixedPoints_eq (H.subconjugateNear hG)
    (finite_orbitTypes_subgroup hG hX H.isClosed)]
  rintro _ ⟨K, hle, rfl, hK⟩
  exact hφ H K hle hK

/-- **The dimension function is continuous** (tom Dieck, II (10.3)): for a compact Lie group `G`
and a Hausdorff `G`-space `X` with spherical fixed sets and finitely many orbit types, the function
`(H) ↦ n(H)` on the space `ψ(G)` is locally constant. -/
theorem isLocallyConstant_dimension (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : GSpaceCat.{u} G} [T2Space X] {d : Subgroup G → ℕ} (hd : HasDimensions X d)
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) (ha : mk (G := G) X ∈ sphereTypes G) :
    IsLocallyConstant (dimension ⟨mk X, ha⟩) := by
  refine isLocallyConstant_classFunction hG hX fun H K _ he => ?_
  rw [dimension_mk ha hd, dimension_mk ha hd]
  have h1 : HasIndex (fixedPoints K.toSubgroup X) (d K.toSubgroup) := hd _ K.isClosed
  rw [he] at h1
  exact congrArg _ (h1.unique (hd _ H.isClosed))

/-- The locally constant integer valued functions on a space. -/
def locallyConstantFunctions (S : Type*) [TopologicalSpace S] : AddSubmonoid (S → ℤ) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' h h' := h.add h'

variable (G) in
/-- The monoid of the `G`-homotopy types for which the fixed sets of closed subgroups are homotopy
spheres and the dimension function `ψ(G) → ℤ` is continuous. -/
def continuousTypes : AddSubmonoid (GHType G) :=
  ((locallyConstantFunctions (SubgroupClassSpace G)).comap (dimensionHom G)).map
    (sphereTypes G).subtype

/-- A type is in `continuousTypes G` if it has spherical fixed sets and a continuous dimension
function. -/
theorem mem_continuousTypes {a : GHType G} :
    a ∈ continuousTypes G ↔ ∃ h : a ∈ sphereTypes G, IsLocallyConstant (dimension ⟨a, h⟩) :=
  AddSubmonoid.mem_map.trans
    ⟨fun ⟨b, hb, hba⟩ => hba ▸ ⟨b.2, hb⟩, fun ⟨h, hc⟩ => ⟨⟨a, h⟩, hc, rfl⟩⟩

variable (G) in
theorem continuousTypes_le : continuousTypes G ≤ sphereTypes G :=
  fun _ h => (mem_continuousTypes.1 h).1

/-- The dimension functions of the types in a submonoid of `continuousTypes G`. -/
theorem isLocallyConstant_Dim {A : AddSubmonoid (GHType G)} (hA : A ≤ continuousTypes G)
    (x : RepGroup A) : IsLocallyConstant (Dim (hA.trans (continuousTypes_le G)) x) := by
  have h (a : A) :
      IsLocallyConstant (Dim (hA.trans (continuousTypes_le G)) (RepGroup.of a)) := by
    rw [Dim, RepGroup.lift_of]
    exact (mem_continuousTypes.1 (hA a.2)).2
  obtain ⟨⟨a, s⟩, hs⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)).surj x
  have h1 : x + RepGroup.of (s : A) = RepGroup.of a := hs
  rw [eq_sub_of_add_eq h1, map_sub]
  exact (h a).sub (h s)

/-- **The dimension homomorphism** `Dim : V(G) → C(ψ(G), ℤ)` (tom Dieck, II (10.9)) of a compact Lie
group `G`, with values in the group of continuous functions on the space of conjugacy classes of
closed subgroups. It is defined for every submonoid `A` of `continuousTypes G`. -/
def classDim {A : AddSubmonoid (GHType G)} (hA : A ≤ continuousTypes G) :
    RepGroup A →+ C(SubgroupClassSpace G, ℤ) where
  toFun x := ⟨Dim (hA.trans (continuousTypes_le G)) x, (isLocallyConstant_Dim hA x).continuous⟩
  map_zero' := ContinuousMap.ext fun c => congrFun (map_zero (Dim _)) c
  map_add' x y := ContinuousMap.ext fun c => congrFun (map_add (Dim _) x y) c

/-- The values of the continuous function `Dim(x)` are those of the function `Dim(x)`. -/
@[simp] theorem coe_classDim {A : AddSubmonoid (GHType G)} (hA : A ≤ continuousTypes G)
    (x : RepGroup A) : ⇑(classDim hA x) = Dim (hA.trans (continuousTypes_le G)) x := rfl

/-- The value of `Dim[X]` at `(H)` is `n(H)`, where `X^H` is a homotopy `(n(H) - 1)`-sphere. -/
theorem classDim_of {A : AddSubmonoid (GHType G)} (hA : A ≤ continuousTypes G) {X : GSpaceCat G}
    (hX : mk (G := G) X ∈ A) {d : Subgroup G → ℕ} (hd : HasDimensions X d) (H : SubgroupSpace G) :
    classDim hA (RepGroup.of ⟨mk X, hX⟩) (.mk H) = d H.toSubgroup :=
  Dim_of _ hX hd H

/-- The homomorphisms `Dim` are compatible with the homomorphisms of homotopy representation
groups given by inclusions. -/
theorem classDim_map {A B : AddSubmonoid (GHType G)} (h : A ≤ B) (hB : B ≤ continuousTypes G) :
    (classDim hB).comp (RepGroup.map h) = classDim (h.trans hB) :=
  AddMonoidHom.ext fun x => ContinuousMap.ext fun c =>
    congrFun (DFunLike.congr_fun (Dim_map h (hB.trans (continuousTypes_le G))) x) c

/-- The two forms of the dimension homomorphism have the same kernel. -/
theorem ker_classDim {A : AddSubmonoid (GHType G)} (hA : A ≤ continuousTypes G) :
    (classDim hA).ker = (Dim (hA.trans (continuousTypes_le G))).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact ⟨fun h => funext fun c => DFunLike.congr_fun h c,
    fun h => ContinuousMap.ext fun c => congrFun h c⟩

/-- For a compact Lie group the types generated by generalized homotopy representations have
continuous dimension functions. -/
theorem generalizedRepTypes_le_continuousTypes
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    generalizedRepTypes G ≤ continuousTypes G := by
  refine AddSubmonoid.closure_le.2 ?_
  rintro _ ⟨X, d, rfl, hX⟩
  have := hX.continuous
  obtain ⟨K, -⟩ := hX.bounded
  have : T2Space X := Lashof.t2_of_complex K
  have ha : mk (G := G) X ∈ sphereTypes G := ⟨X, d, rfl, hX.spheres⟩
  exact mem_continuousTypes.2
    ⟨ha, isLocallyConstant_dimension hG hX.spheres hX.orbitTypes ha⟩

variable (G) in
/-- The monoid generated by the types of the homotopy representations `IsHomotopyRep`: the
`G`-complexes with the conditions (10.1)(i)–(iv). -/
def geometricRepTypes : AddSubmonoid (GHType G) := generatedTypes G fun X d => Geometric X d

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (G) in
theorem geometricRepTypes_le : geometricRepTypes G ≤ generalizedRepTypes G :=
  generatedTypes_mono fun _ _ h => h.toGeneralized

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (G) in
theorem repTypes_le_geometricRepTypes : repTypes G ≤ geometricRepTypes G :=
  generatedTypes_mono fun _ _ h => h.toGeometric

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The type of a homotopy representation lies in the monoid of these types. -/
theorem IsHomotopyRep.mk_mem {X : GSpaceCat.{u} G} {d : Subgroup G → ℕ}
    (h : IsHomotopyRep X d) : mk (G := G) X ∈ geometricRepTypes G := by
  obtain ⟨Z, hZ, e⟩ := h
  have h1 : mk (G := G) X = mk Z := mk_eq_mk.2 e
  rw [h1]
  exact mk_mem_generatedTypes hZ

/-- The unit spheres of the continuous orthogonal representations of a compact Lie group have
continuous dimension functions. -/
theorem linearTypes_le_continuousTypes (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    linearTypes G ≤ continuousTypes G := by
  rintro _ ⟨V, _, _, _, ρ, hρ, rfl⟩
  obtain ⟨d, hd⟩ := exists_hasDimensions_repSphere ρ
  have ha : mk (G := G) (RepSphere ρ) ∈ sphereTypes G := ⟨⟨RepSphere ρ⟩, d, rfl, hd⟩
  refine mem_continuousTypes.2
    ⟨ha, isLocallyConstant_dimension (X := ⟨RepSphere ρ⟩) hG hd ?_ ha⟩
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl }
  have : ContinuousSMul G V := ⟨hρ.out⟩
  have h : IsLinearIsometricAction G V :=
    ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩
  refine (finite_range_orbitTypeOf_of_isLinearIsometricAction hG h
    fun g u v => (ρ g).map_add u v).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨x.1, congrArg OrbitType.mk (Subgroup.ext fun g => ?_)⟩
  exact ⟨fun hg => Subtype.ext hg, fun hg => congrArg Subtype.val hg⟩

/-- **The dimension function of a homotopy representation** of a compact Lie group as an element
of `C(ψ(G), ℤ)`. -/
theorem IsHomotopyRep.exists_continuousMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : GSpaceCat.{u} G} {d : Subgroup G → ℕ} (h : IsHomotopyRep X d) :
    ∃ D : C(SubgroupClassSpace G, ℤ), ∀ H : SubgroupSpace G, D (.mk H) = d H.toSubgroup :=
  ⟨classDim ((geometricRepTypes_le G).trans (generalizedRepTypes_le_continuousTypes hG))
    (RepGroup.of ⟨mk X, h.mk_mem⟩), classDim_of _ h.mk_mem h.hasDimensions⟩

end TopComb.HomotopyRep
