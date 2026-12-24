module

public import TopComb.TransformationGroups.FoundationExercises.MappingSpaceAdjunctions
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# The exponential law for equivariant maps

For `G`-spaces `Y` and `Z` the group `G` acts on `C(Y, Z)` by `(g · f)(y) = g f(g⁻¹ y)`. This file
studies the bijections of T. tom Dieck, *Transformation Groups*, p. 35 and Exercises I.(4.14).7 and
I.(4.14).12, for topological spaces and continuous maps:

* `TopComb.ConjugationMaps G Y Z`: the space `C(Y, Z)` with the compact-open topology and this
  action; it is a `G`-space if `Y` is locally compact.
* `TopComb.curryEquivariant`: the map `Top_G(X × Y, Z) → Top_G(X, C(Y, Z))`, which is injective.
* `TopComb.continuous_uncurry_of_compactlyCoherent`: a continuous map `X → C(Y, Z)` has a
  continuous adjoint `X × Y → Z`, if `Y` is Hausdorff and `X × Y` has the topology determined by its
  compact subsets.
* `TopComb.curryEquivariantEquiv`: the bijection `Top_G(X × Y, Z) ≅ Top_G(X, C(Y, Z))` if `Y` is
  locally compact, or if `Y` is Hausdorff and `X × Y` has the topology determined by its compact
  subsets.
* `TopComb.curryEquivariantHomeomorph`: the bijection is a homeomorphism if moreover `X` and `Y` are
  Hausdorff, or `X` and `Y` are locally compact.
* `TopComb.curryHomotopyClasses`: `[X × Y, Z]_G ≅ [X, C(Y, Z)]_G` for locally compact `Y`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction unitInterval

namespace TopComb

/-! ### The `G`-space of maps -/

/-- The space `C(Y, Z)` of the continuous maps between `G`-spaces, with the compact-open topology
and the action `(g · f)(y) = g f(g⁻¹ y)` of `G`. -/
def ConjugationMaps (_G Y Z : Type*) [TopologicalSpace Y] [TopologicalSpace Z] : Type _ := C(Y, Z)

namespace ConjugationMaps

variable {G Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

instance : TopologicalSpace (ConjugationMaps G Y Z) := inferInstanceAs (TopologicalSpace C(Y, Z))

instance : FunLike (ConjugationMaps G Y Z) Y Z := inferInstanceAs (FunLike C(Y, Z) Y Z)

/-- The underlying continuous map. -/
def toMap (f : ConjugationMaps G Y Z) : C(Y, Z) := f

/-- A continuous map as a point of the `G`-space of maps. -/
def ofMap (f : C(Y, Z)) : ConjugationMaps G Y Z := f

@[simp]
theorem ofMap_apply (f : C(Y, Z)) (y : Y) : (ofMap f : ConjugationMaps G Y Z) y = f y := rfl

@[ext]
theorem ext {f f' : ConjugationMaps G Y Z} (h : ∀ y, f y = f' y) : f = f' := ContinuousMap.ext h

variable [Group G] [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Y]
  [ContinuousConstSMul G Z]

instance : MulAction G (ConjugationMaps G Y Z) where
  smul g f := conjMap g f
  one_smul f := conjMap_one f
  mul_smul g h f := conjMap_mul g h f

@[simp]
theorem smul_apply (g : G) (f : ConjugationMaps G Y Z) (y : Y) : (g • f) y = g • f (g⁻¹ • y) := rfl

/-- For locally compact `Y` the action of `G` on `C(Y, Z)` is continuous. -/
instance [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G Y] [ContinuousSMul G Z]
    [LocallyCompactSpace Y] : ContinuousSMul G (ConjugationMaps G Y Z) :=
  ⟨continuous_conjMap⟩

end ConjugationMaps

/-! ### Continuity of the uncurried map -/

section Uncurry

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Let `Y` be a Hausdorff space, and let the topology of `X × Y` be determined by the compact
subsets. Then the adjoint `X × Y → Z` of a continuous map `X → C(Y, Z)` is continuous. -/
theorem continuous_uncurry_of_compactlyCoherent [T2Space Y] [CompactlyCoherentSpace (X × Y)]
    {φ : X → C(Y, Z)} (h : Continuous φ) : Continuous fun p : X × Y => φ p.1 p.2 := by
  refine CompactlyCoherentSpace.isCoherentWith.continuous_iff.2 fun K hK => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hL : IsCompact (Prod.snd '' K) := IsCompact.image hK continuous_snd
  exact (continuous_eval_of_isCompact (.inl inferInstance) hL).comp
    ((h.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => ⟨p.1, p.2, rfl⟩))

end Uncurry

/-! ### The exponential law -/

section Curry

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Y]
  [ContinuousConstSMul G Z]

/-- The `G`-map `X → C(Y, Z)`, `x ↦ (y ↦ F(x, y))`, of a `G`-map `F : X × Y → Z`, where `G` acts
diagonally on `X × Y`. -/
def curryEquivariant (F : EquivariantMap G (X × Y) Z) : EquivariantMap G X (ConjugationMaps G Y Z)
    where
  toFun := F.toContinuousMap.curry
  continuous_toFun := F.toContinuousMap.curry.continuous
  map_smul' g x := ConjugationMaps.ext fun y => by
    change F (g • x, y) = g • F (x, g⁻¹ • y)
    rw [← F.map_smul, Prod.smul_mk, smul_inv_smul]

@[simp]
theorem curryEquivariant_apply (F : EquivariantMap G (X × Y) Z) (x : X) (y : Y) :
    curryEquivariant F x y = F (x, y) := rfl

/-- The map `Top_G(X × Y, Z) → Top_G(X, C(Y, Z))` is injective, for all spaces. -/
theorem curryEquivariant_injective :
    Function.Injective (curryEquivariant : EquivariantMap G (X × Y) Z → _) := fun _ _ h =>
  EquivariantMap.ext fun p =>
    congrArg (fun f : EquivariantMap G X (ConjugationMaps G Y Z) => f p.1 p.2) h

/-- The `G`-map `X × Y → Z`, `(x, y) ↦ f(x)(y)`, of a `G`-map `f : X → C(Y, Z)` with continuous
adjoint. -/
def uncurryEquivariant (f : EquivariantMap G X (ConjugationMaps G Y Z))
    (hf : Continuous fun p : X × Y => f p.1 p.2) : EquivariantMap G (X × Y) Z where
  toFun p := f p.1 p.2
  continuous_toFun := hf
  map_smul' g p := by
    change f (g • p.1) (g • p.2) = g • f p.1 p.2
    rw [f.map_smul, ConjugationMaps.smul_apply, inv_smul_smul]

/-- A `G`-map `X → C(Y, Z)` lies in the image of `Top_G(X × Y, Z)` exactly if its adjoint is
continuous. -/
theorem mem_range_curryEquivariant_iff {f : EquivariantMap G X (ConjugationMaps G Y Z)} :
    f ∈ range (curryEquivariant : EquivariantMap G (X × Y) Z → _) ↔
      Continuous fun p : X × Y => f p.1 p.2 :=
  ⟨fun ⟨F, hF⟩ => hF ▸ F.continuous, fun h => ⟨uncurryEquivariant f h, rfl⟩⟩

/-- **The exponential law for `G`-maps** (tom Dieck, *Transformation Groups*, Exercise
I.(4.14).12): `Top_G(X × Y, Z) ≅ Top_G(X, C(Y, Z))`, `F ↦ (x ↦ (y ↦ F(x, y)))`, if `Y` is locally
compact, or if `Y` is Hausdorff and the topology of `X × Y` is determined by the compact subsets. -/
def curryEquivariantEquiv
    (h : LocallyCompactSpace Y ∨ T2Space Y ∧ CompactlyCoherentSpace (X × Y)) :
    EquivariantMap G (X × Y) Z ≃ EquivariantMap G X (ConjugationMaps G Y Z) where
  toFun := curryEquivariant
  invFun f := uncurryEquivariant f (by
    rcases h with _ | ⟨_, _⟩
    · exact ContinuousMap.continuous_uncurry_of_continuous (Z := Z) f.toContinuousMap
    · exact continuous_uncurry_of_compactlyCoherent (Z := Z) (φ := f) f.continuous)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `C_G(X × Y, Z) → C_G(X, C(Y, Z))` is an embedding if `X` and `Y` are Hausdorff. -/
theorem isEmbedding_curryEquivariant [T2Space X] [T2Space Y] :
    IsEmbedding (curryEquivariant : EquivariantMap G (X × Y) Z → _) := by
  refine ⟨?_, curryEquivariant_injective⟩
  refine (IsInducing.of_comp_iff EquivariantMap.isInducing_toContinuousMap).1 ?_
  exact (isEmbedding_curry (X := X) (Y := Y) (Z := Z)).isInducing.comp
    EquivariantMap.isInducing_toContinuousMap

/-- **The exponential law as a homeomorphism** (tom Dieck, *Transformation Groups*, Exercise
I.(4.14).12): `C_G(X × Y, Z) ≅ C_G(X, C(Y, Z))` for the compact-open topologies, if `X` and `Y` are
Hausdorff spaces such that `Y` is locally compact or the topology of `X × Y` is determined by the
compact subsets. -/
def curryEquivariantHomeomorph [T2Space X] [T2Space Y]
    (h : LocallyCompactSpace Y ∨ CompactlyCoherentSpace (X × Y)) :
    EquivariantMap G (X × Y) Z ≃ₜ EquivariantMap G X (ConjugationMaps G Y Z) :=
  (curryEquivariantEquiv (h.imp_right fun h => ⟨inferInstance, h⟩)).toHomeomorphOfIsInducing
    isEmbedding_curryEquivariant.isInducing

/-- **The exponential law as a homeomorphism**, for locally compact spaces `X` and `Y` which need
not be Hausdorff. -/
def curryEquivariantHomeomorphOfLocallyCompact [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    EquivariantMap G (X × Y) Z ≃ₜ EquivariantMap G X (ConjugationMaps G Y Z) :=
  (curryEquivariantEquiv (.inl inferInstance)).toHomeomorphOfIsInducing
    ((IsInducing.of_comp_iff EquivariantMap.isInducing_toContinuousMap).1
      ((Homeomorph.curry (X := X) (Y := Y) (Z := Z)).isInducing.comp
        EquivariantMap.isInducing_toContinuousMap))

/-- For locally compact `Y`, two `G`-maps `X × Y → Z` are `G`-homotopic if and only if their
adjoints `X → C(Y, Z)` are `G`-homotopic. -/
theorem curryEquivariant_homotopic_iff [LocallyCompactSpace Y]
    {F₀ F₁ : EquivariantMap G (X × Y) Z} :
    EquivariantHomotopic (curryEquivariant F₀) (curryEquivariant F₁) ↔
      EquivariantHomotopic F₀ F₁ := by
  constructor
  · rintro ⟨K⟩
    exact ⟨{
      toFun := fun p => K (p.1, p.2.1) p.2.2
      continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous (Z := Z)
        K.toContinuousMap).comp
          (by fun_prop : Continuous fun p : I × X × Y => ((p.1, p.2.1), p.2.2))
      map_zero_left := fun p =>
        congrArg (fun f : ConjugationMaps G Y Z => f p.2) (K.apply_zero p.1)
      map_one_left := fun p => congrArg (fun f : ConjugationMaps G Y Z => f p.2) (K.apply_one p.1)
      prop' := fun t g p => by
        refine (congrArg (fun f : ConjugationMaps G Y Z => f (g • p.2))
          (K.map_smul t g p.1)).trans ?_
        rw [ConjugationMaps.smul_apply, inv_smul_smul]
        rfl }⟩
  · rintro ⟨K⟩
    exact ⟨{
      toFun := fun p => ConjugationMaps.ofMap ⟨fun y => K (p.1, p.2, y),
        K.continuous.comp (by fun_prop)⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
        (K.continuous.comp (by fun_prop : Continuous fun p : (I × X) × Y => (p.1.1, p.1.2, p.2)))
      map_zero_left := fun x => ConjugationMaps.ext fun y => K.apply_zero (x, y)
      map_one_left := fun x => ConjugationMaps.ext fun y => K.apply_one (x, y)
      prop' := fun t g x => ConjugationMaps.ext fun y => by
        change K (t, g • x, y) = g • K (t, x, g⁻¹ • y)
        rw [← K.map_smul, Prod.smul_mk, smul_inv_smul] }⟩

/-- **The exponential law for homotopy classes** (tom Dieck, *Transformation Groups*, Exercise
I.(4.14).7, for unpointed spaces): `[X × Y, Z]_G ≅ [X, C(Y, Z)]_G` for locally compact `Y`. -/
def curryHomotopyClasses [LocallyCompactSpace Y] :
    EquivariantHomotopyClasses G (X × Y) Z ≃
      EquivariantHomotopyClasses G X (ConjugationMaps G Y Z) :=
  Quotient.congr (curryEquivariantEquiv (.inl inferInstance)) fun _ _ =>
    curryEquivariant_homotopic_iff.symm

@[simp]
theorem curryHomotopyClasses_mk [LocallyCompactSpace Y] (F : EquivariantMap G (X × Y) Z) :
    curryHomotopyClasses (.mk F) = .mk (curryEquivariant F) := rfl

/-- The product `f × u : X' × Y' → X × Y` of two `G`-maps. -/
def prodEquivariant {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [MulAction G X']
    [MulAction G Y'] (f : EquivariantMap G X' X) (u : EquivariantMap G Y' Y) :
    EquivariantMap G (X' × Y') (X × Y) where
  toFun p := (f p.1, u p.2)
  continuous_toFun := (f.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd)
  map_smul' g p := Prod.ext (f.map_smul g p.1) (u.map_smul g p.2)

variable {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  [MulAction G X'] [MulAction G Y'] [MulAction G Z'] [ContinuousConstSMul G Y']
  [ContinuousConstSMul G Z']

/-- The `G`-map `C(Y, Z) → C(Y', Z')`, `w ↦ h ∘ w ∘ u`, of `G`-maps `u : Y' → Y` and
`h : Z → Z'`. -/
def ConjugationMaps.map (u : EquivariantMap G Y' Y) (h : EquivariantMap G Z Z') :
    EquivariantMap G (ConjugationMaps G Y Z) (ConjugationMaps G Y' Z') where
  toFun w := ofMap ((h.toContinuousMap.comp w.toMap).comp u.toContinuousMap)
  continuous_toFun :=
    (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)
  map_smul' g w := ConjugationMaps.ext fun y => by
    change h (g • w (g⁻¹ • u y)) = g • h (w (u (g⁻¹ • y)))
    rw [h.map_smul, u.map_smul]

@[simp]
theorem ConjugationMaps.map_apply (u : EquivariantMap G Y' Y) (h : EquivariantMap G Z Z')
    (w : ConjugationMaps G Y Z) (y : Y') : ConjugationMaps.map u h w y = h (w (u y)) := rfl

/-- The exponential law for homotopy classes is natural in the three spaces. -/
theorem curryHomotopyClasses_natural [LocallyCompactSpace Y] [LocallyCompactSpace Y']
    (f : EquivariantMap G X' X) (u : EquivariantMap G Y' Y) (h : EquivariantMap G Z Z')
    (c : EquivariantHomotopyClasses G (X × Y) Z) :
    curryHomotopyClasses ((c.precomp (prodEquivariant f u)).postcomp h) =
      ((curryHomotopyClasses c).precomp f).postcomp (ConjugationMaps.map u h) := by
  induction c using Quotient.inductionOn with | _ F => rfl

end Curry

end TopComb
