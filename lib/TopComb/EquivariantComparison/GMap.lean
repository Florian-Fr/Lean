module

public import TopComb.Equivariant
public import TopComb.GCW.WhiteheadSets

/-!
# Equivariant maps and the `G`-maps of the theory of `G`-complexes

The modules on `G`-CW complexes use `TopComb.GMap G X Y`, the continuous maps with the property of
being equivariant, `TopComb.IsGHomotopic` and `TopComb.GHomotopySet G X Y`. They agree with
`EquivariantMap G X Y`, `EquivariantHomotopic` and `EquivariantHomotopyClasses G X Y`:

* `GMap.equivEquivariantMap`: the bijection of the maps, compatible with composition;
* `isGHomotopic_iff_equivariantHomotopic`: the two relations of homotopy agree;
* `GHomotopySet.equivEquivariantHomotopyClasses`: the bijection of the sets of homotopy classes,
  natural in the target (`GHomotopySet.equivEquivariantHomotopyClasses_mapRight`);
* `RelGCWComplex.bijective_postcomp` and `RelGCWComplex.exists_equivariantHomotopyEquiv`: the
  theorems II(2.6) and II(2.7) of T. tom Dieck, *Transformation Groups*, the second of them the
  equivariant Whitehead theorem, in terms of `EquivariantMap`.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace TopComb

variable {G : Type*} [Group G] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

namespace GMap

variable (G X Y) in
/-- The `G`-maps `X → Y`, given as continuous maps with a property, are the equivariant maps. -/
def equivEquivariantMap : GMap G X Y ≃ EquivariantMap G X Y :=
  (EquivariantMap.equivSubtype G X Y).symm

/-- The bijection keeps the underlying function. -/
@[simp]
theorem coe_equivEquivariantMap (φ : GMap G X Y) : ⇑(equivEquivariantMap G X Y φ) = φ.1 := rfl

/-- The bijection keeps the underlying continuous map. -/
@[simp]
theorem toContinuousMap_equivEquivariantMap (φ : GMap G X Y) :
    (equivEquivariantMap G X Y φ).toContinuousMap = φ.1 := rfl

/-- The inverse bijection keeps the underlying continuous map. -/
@[simp]
theorem coe_equivEquivariantMap_symm (f : EquivariantMap G X Y) :
    ((equivEquivariantMap G X Y).symm f).1 = f.toContinuousMap := rfl

/-- The bijection takes the identity to the identity. -/
@[simp]
theorem equivEquivariantMap_id :
    equivEquivariantMap G X X GMap.id = EquivariantMap.id G X := rfl

/-- The bijection is compatible with composition. -/
@[simp]
theorem equivEquivariantMap_comp (f : GMap G Y Z) (φ : GMap G X Y) :
    equivEquivariantMap G X Z (f.comp φ) =
      (equivEquivariantMap G Y Z f).comp (equivEquivariantMap G X Y φ) := rfl

end GMap

/-- Two equivariant maps are `G`-homotopic as continuous maps exactly when they are equivariantly
homotopic. -/
theorem isGHomotopic_iff_equivariantHomotopic {f₀ f₁ : EquivariantMap G X Y} :
    IsGHomotopic G f₀.toContinuousMap f₁.toContinuousMap ↔ EquivariantHomotopic f₀ f₁ :=
  equivariantHomotopic_iff_exists.symm

/-- The equivariant maps of two `G`-maps are equivariantly homotopic exactly when the `G`-maps are
`G`-homotopic. -/
@[simp]
theorem GMap.equivariantHomotopic_equivEquivariantMap_iff {φ ψ : GMap G X Y} :
    EquivariantHomotopic (GMap.equivEquivariantMap G X Y φ) (GMap.equivEquivariantMap G X Y ψ) ↔
      IsGHomotopic G φ.1 ψ.1 :=
  equivariantHomotopic_iff_exists

namespace GHomotopySet

variable (G X Y) in
/-- The two sets `[X, Y]^G` of equivariant homotopy classes are in bijection, the class of a map
corresponding to the class of the same map. -/
def equivEquivariantHomotopyClasses : GHomotopySet G X Y ≃ EquivariantHomotopyClasses G X Y :=
  Quotient.congr (GMap.equivEquivariantMap G X Y) fun _ _ =>
    GMap.equivariantHomotopic_equivEquivariantMap_iff.symm

/-- The class of a `G`-map goes to the class of the same map. -/
@[simp]
theorem equivEquivariantHomotopyClasses_mk (φ : GMap G X Y) :
    equivEquivariantHomotopyClasses G X Y (Quotient.mk _ φ) =
      EquivariantHomotopyClasses.mk (GMap.equivEquivariantMap G X Y φ) := rfl

/-- The class of an equivariant map comes from the class of the same map. -/
@[simp]
theorem equivEquivariantHomotopyClasses_symm_mk (f : EquivariantMap G X Y) :
    (equivEquivariantHomotopyClasses G X Y).symm (EquivariantHomotopyClasses.mk f) =
      Quotient.mk _ ((GMap.equivEquivariantMap G X Y).symm f) := rfl

/-- The bijection of the sets of homotopy classes is compatible with composition with a map of the
targets. -/
theorem equivEquivariantHomotopyClasses_mapRight (f : GMap G Y Z) (c : GHomotopySet G X Y) :
    equivEquivariantHomotopyClasses G X Z (mapRight f c) =
      EquivariantHomotopyClasses.postcomp (GMap.equivEquivariantMap G Y Z f)
        (equivEquivariantHomotopyClasses G X Y c) := by
  induction c using Quotient.inductionOn with
  | h φ => rfl

end GHomotopySet

namespace RelGCWComplex

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]
  [ContinuousSMul G Z]

/-- For a `G`-complex `X` and an equivariant map `f : Y → Z` which is a `ν`-equivalence with
`Dim X < ν`, composition with `f` is a bijection `[X, Y]^G → [X, Z]^G` of equivariant homotopy
classes (T. tom Dieck, *Transformation Groups*, II(2.6)). -/
theorem bijective_postcomp (K : RelGCWComplex G (univ : Set X) ∅) {ν : Subgroup G → ℕ∞}
    (hdim : K.DimLT ν) (f : EquivariantMap G Y Z)
    (hf : IsNuEquivalence f.toContinuousMap f.map_smul ν) :
    Function.Bijective
      (EquivariantHomotopyClasses.postcomp f : EquivariantHomotopyClasses G X Y → _) := by
  have h := K.bijective_mapRight hdim ((GMap.equivEquivariantMap G Y Z).symm f) hf
  have he : (EquivariantHomotopyClasses.postcomp f : EquivariantHomotopyClasses G X Y → _) =
      GHomotopySet.equivEquivariantHomotopyClasses G X Z ∘
        GHomotopySet.mapRight ((GMap.equivEquivariantMap G Y Z).symm f) ∘
          (GHomotopySet.equivEquivariantHomotopyClasses G X Y).symm := by
    funext c
    simp only [Function.comp_apply, GHomotopySet.equivEquivariantHomotopyClasses_mapRight,
      Equiv.apply_symm_apply]
  rw [he]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- **The equivariant Whitehead theorem** (T. tom Dieck, *Transformation Groups*, II(2.7)): an
equivariant map between `G`-complexes whose restriction to the fixed point sets of every closed
subgroup is a homotopy equivalence is the map of an equivariant homotopy equivalence. -/
theorem exists_equivariantHomotopyEquiv (KY : RelGCWComplex G (univ : Set Y) ∅)
    (KZ : RelGCWComplex G (univ : Set Z) ∅) (f : EquivariantMap G Y Z)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (MulAction.fixedPoints H Y) (MulAction.fixedPoints H Z),
        e.toFun = f.fixedPointMap H) :
    ∃ e : EquivariantHomotopyEquiv G Y Z, e.toFun = f := by
  obtain ⟨k, h₁, h₂⟩ :=
    KY.exists_gHomotopyEquiv KZ ((GMap.equivEquivariantMap G Y Z).symm f) hf
  exact EquivariantHomotopyEquiv.exists_toFun_eq_iff.2 ⟨GMap.equivEquivariantMap G Z Y k,
    isGHomotopic_iff_equivariantHomotopic.1 h₁, isGHomotopic_iff_equivariantHomotopic.1 h₂⟩

end RelGCWComplex

end TopComb
