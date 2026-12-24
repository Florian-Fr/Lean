module

public import TopComb.Mackey.OrdinaryTheoryLie.OrbitTheories

/-!
# Fixed point classes in an ordinary equivariant homology theory

Let `h` be an ordinary equivariant homology theory for a topological group `G` and `H` a closed
subgroup.

* `GHomologyTheory.IsOrdinary`: the dimension axiom `h_q(G/H) = 0` for closed subgroups `H` and
  `q ≠ 0`;
* `fixedPointTheory H A`: the equivariant homology theory `(X, X') ↦ H_*(X^H, X'^H; A)`, the
  singular homology of the fixed point sets with coefficients in an abelian group `A`;
* `GHomologyTheory.fixedPointTransformation`: for an ordinary theory `h`, every homomorphism
  `c : A → h_0(G/H)` gives a natural transformation `H_*(X^H, X'^H; A) → h_*(X, X')`, on all pairs
  of `G`-spaces. It is the composite
  `H_*(X^H, X'^H; A) → h_*(G/H × X^H, G/H × X'^H) → h_*(X, X')`;
* `fixedPointTransformation_fixedPointClass`: in degree `0` it maps the class of a point `x ∈ X^H`
  with coefficient `m` to the image of `c(m)` under the orbit map `G/H → X`, `gH ↦ g x`;
* `fixedPointTheory_induction`: the classes of points generate `H_0(X^H, X'^H; A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction Topology HomologicalComplex

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair GSpacePair CoefficientSystem CoefficientHom FinGSet

/-- The discrete space of a transitive finite `G`-set. -/
abbrev orbitSetSpace {G : Type u} [Group G] (S : OrbitSets G) : GSpacePair G :=
  discrete S.obj.V

/-- The map of discrete spaces of a map of transitive finite `G`-sets. -/
abbrev orbitSetMap {G : Type u} [Group G] {S T : OrbitSets G} (f : S ⟶ T) :
    orbitSetSpace S ⟶ orbitSetSpace T :=
  discreteMap (BurnsideCat.toHom f.hom)

/-- **The dimension axiom** for an equivariant homology theory of a topological group:
`h_q(G/H) = 0` for all closed subgroups `H` and all `q ≠ 0`. A theory with this property is called
ordinary. -/
def GHomologyTheory.IsOrdinary [IsTopologicalGroup G] (h : GHomologyTheory.{v} G) : Prop :=
  ∀ (q : ℤ) (H : Subgroup G), IsClosed (H : Set G) → q ≠ 0 →
    Subsingleton ((h.h q).obj (GTopPair.ofSpace (G ⧸ H)))

/-- The constant coefficient system `A` on the transitive sets of the trivial group. -/
abbrev constantCoefficients (A : Type w) [AddCommGroup A] :
    OrbitSets PUnit.{u + 1} ⥤ ModuleCat.{w} ℤ :=
  (Functor.const _).obj (ModuleCat.of ℤ A)

/-- **The homology of fixed point sets** `(X, X') ↦ H_*(X^H, X'^H; A)` with coefficients in the
abelian group `A`, as an equivariant homology theory. -/
def fixedPointTheory (H : Subgroup G) (A : Type w) [AddCommGroup A] :
    GHomologyTheory.{max (u + 1) w} G :=
  (homologyTheory (constantCoefficients.{u} A)).pullback (PairPullback.fixedPoints H)

theorem orbitSets_punit_eq (S : OrbitSets PUnit.{u + 1}) (s t : S.obj.V) : s = t := by
  obtain ⟨g, hg⟩ := S.property.choose_spec s
  obtain ⟨g', hg'⟩ := S.property.choose_spec t
  rw [← hg, ← hg', Subsingleton.elim g g']

section PointClass

variable {H : Subgroup G} {A : Type w} [AddCommGroup A] {P : GTopPair G}

/-- The map from a one-point space to `X^H` with value `x`. -/
abbrev fixedPointMap (S : OrbitSets PUnit.{u + 1}) (x : fixedPoints H P.carrier) :
    orbitSetSpace S ⟶ PairPullback.fixedObj H P :=
  ⟨ContinuousMap.const _ x, fun _ _ => rfl, fun h => h.elim⟩

/-- **The class of a point** `x ∈ X^H` in `H_0(X^H, X'^H; A)` with coefficient `m`. The one-point
space is written as a transitive set `S` of the trivial group. -/
def fixedPointClass (S : OrbitSets PUnit.{u + 1}) (x : fixedPoints H P.carrier) (m : A) :
    ((fixedPointTheory H A).h 0).obj P :=
  (homologyTheory (constantCoefficients.{u} A)).push 0 (fixedPointMap S x) (unit _ S m)

/-- The classes of points generate `H_0(X^H, X'^H; A)`. -/
theorem fixedPointTheory_induction {p : ((fixedPointTheory H A).h 0).obj P → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hneg : ∀ x, p x → p (-x))
    (hpt : ∀ S x m, p (fixedPointClass S x m)) (z) : p z := by
  let N := constantCoefficients.{u} A
  let C := (chains N).obj (PairPullback.fixedObj H P)
  have hcyc : ∀ w : C.X 0, ∃ z : C.cycles 0, C.iCycles 0 z = w := fun w =>
    ⟨C.moduleCatCyclesMk w 0 (by simp) (by rw [C.shape 0 0 (by simp)]; rfl),
      iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩
  have key : ∀ w : C.X 0, ∀ z : C.cycles 0, C.iCycles 0 z = w → p (C.homologyπ 0 z) := by
    refine chain_induction ?_ ?_ ?_ ?_
    · intro z hz
      rw [C.moduleCat_iCycles_injective 0 (hz.trans (map_zero _).symm), map_zero]
      exact h0
    · intro x y hx hy z hz
      obtain ⟨zx, hzx⟩ := hcyc x
      obtain ⟨zy, hzy⟩ := hcyc y
      rw [C.moduleCat_iCycles_injective 0 (a₁ := z) (a₂ := zx + zy) (by
        rw [map_add, hz, hzx, hzy]), map_add]
      exact hadd _ _ (hx zx hzx) (hy zy hzy)
    · intro x hx z hz
      obtain ⟨zx, hzx⟩ := hcyc x
      rw [C.moduleCat_iCycles_injective 0 (a₁ := z) (a₂ := -zx) (by
        rw [map_neg, hz, hzx]), map_neg]
      exact hneg _ (hx zx hzx)
    · intro S α m z hz
      let x : fixedPoints H P.carrier := α (orbitBase S) (Classical.arbitrary _)
      have h1 : C.homologyπ 0 z = fixedPointClass S x m := by
        refine Eq.trans ?_ (moduleCat_homologyMap_homologyπ
          ((chains N).map (fixedPointMap S x)) 0 (unitCycle N S m)).symm
        refine congrArg (C.homologyπ 0) (C.moduleCat_iCycles_injective 0 ?_)
        rw [moduleCat_iCycles_cyclesMap_apply, iCycles_unitCycle]
        refine (hz.trans ?_).trans (map_gen N (fixedPointMap S x) S _ m).symm
        refine congrArg (fun β => gen N (PairPullback.fixedObj H P) 0 S β m)
          (DFunLike.ext _ _ fun s => ContinuousMap.ext fun t => ?_)
        rw [orbitSets_punit_eq S s (orbitBase S)]
        exact congrArg (α (orbitBase S)) (Subsingleton.elim _ _)
      rw [h1]
      exact hpt S x m
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective 0 z
  exact key _ z rfl

end PointClass

variable [IsTopologicalGroup G]

/-- The orbit map `G/H → X`, `gH ↦ g x`, of a point `x ∈ X^H`. -/
def orbitMapAt {H : Subgroup G} {P : GTopPair G} (x : fixedPoints H P.carrier) :
    (GTopPair.ofSpace (G ⧸ H) : GTopPair G) ⟶ P where
  toMap :=
    { toFun := fun q => (evalPair H P).toMap ((q, x) : OrbitProd H _)
      continuous_toFun := (evalPair H P).toMap.continuous.comp
        (Continuous.prodMk continuous_id continuous_const)
      map_smul' := fun g q => (evalPair H P).toMap.map_smul g ((q, x) : OrbitProd H _) }
  mapsTo _ h := h.elim

theorem orbitMapAt_mk {H : Subgroup G} {P : GTopPair G} (x : fixedPoints H P.carrier) (g : G) :
    (orbitMapAt x).toMap (g : G ⧸ H) = g • x.1 :=
  rfl

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) {H : Subgroup G}

/-- The homeomorphism `G/H ≅ G/H × S` for a one-point space `S`. -/
def orbitProdPoint (H : Subgroup G) (S : OrbitSets PUnit.{u + 1}) :
    (GTopPair.ofSpace (G ⧸ H) : GTopPair G) ⟶ orbitPair H (orbitSetSpace S) where
  toMap := ⟨⟨fun q => (q, orbitBase S), Continuous.prodMk continuous_id continuous_const⟩,
    fun _ _ => rfl⟩
  mapsTo _ h := h.elim

theorem bijective_map_orbitProdPoint (S : OrbitSets PUnit.{u + 1}) (q : ℤ) :
    Function.Bijective (h.map q (orbitProdPoint H S)) := by
  refine h.bijective_map_of_inverse q _ ⟨⟨⟨fun p => p.1, OrbitProd.continuous_fst H _⟩,
    fun _ _ => rfl⟩, fun _ h => h.elim⟩ (fun _ => rfl) fun p => ?_
  exact Prod.ext rfl (orbitSets_punit_eq S _ _)

/-- For an ordinary theory `h` and a closed subgroup `H` the theory `h_*(G/H × -)` is ordinary. -/
theorem isOrdinary_orbitTheory (hh : h.IsOrdinary) (hH : IsClosed (H : Set G)) :
    (h.orbitTheory H).IsOrdinary := fun q L hq => by
  have h1 := hh q H hH hq
  let S : OrbitSets PUnit.{u + 1} := EquivariantHomologyTheory.homogeneousOrbit L
  exact ((h.bijective_map_orbitProdPoint (H := H) S q).surjective).subsingleton

variable {A : Type w} [AddCommGroup A] (c : A →+ (h.h 0).obj (GTopPair.ofSpace (G ⧸ H)))

/-- The homomorphism from the constant coefficient system `A` to the coefficients of the theory
`h_*(G/H × -)` which is given by a homomorphism `A → h_0(G/H)`. -/
def orbitCoefficientHom : CoefficientHom (constantCoefficients.{u} A) (h.orbitTheory H) where
  app S := (h.map 0 (orbitProdPoint H S)).comp c
  naturality {S T} f m := by
    refine Eq.trans ?_ (h.map_map 0 (orbitProdPoint H S)
      (orbitPairMap H (orbitSetMap f)) (c m)).symm
    refine congrArg (fun φ => h.map 0 φ (c m)) (GTopPair.hom_ext fun q => ?_)
    exact Prod.ext rfl (orbitSets_punit_eq T _ _)

variable (hh : h.IsOrdinary) (hH : IsClosed (H : Set G))

/-- **The transformation of the fixed point sets**: for an ordinary theory `h`, a closed subgroup
`H` and a homomorphism `c : A → h_0(G/H)`, the natural transformation
`H_*(X^H, X'^H; A) → h_*(G/H × X^H, G/H × X'^H) → h_*(X, X')`. -/
def fixedPointTransformation : (fixedPointTheory H A).Transformation h where
  app q P := (h.map q (evalPair H P)).comp
    (((h.orbitCoefficientHom c).transformation (h.isOrdinary_orbitTheory hh hH)).app q
      (PairPullback.fixedObj H P))
  naturality q P Q f x := by
    refine (congrArg (h.map q (evalPair H Q)) (((h.orbitCoefficientHom c).transformation
      (h.isOrdinary_orbitTheory hh hH)).naturality q (PairPullback.fixedPairMap H f) x)).trans ?_
    refine (h.map_map q (orbitPairMap H (PairPullback.fixedPairMap H f)) (evalPair H Q) _).trans ?_
    rw [orbitPairMap_evalPair]
    exact (h.map_map q (evalPair H P) f _).symm
  app_d q P x := by
    let t := (h.orbitCoefficientHom c).transformation (h.isOrdinary_orbitTheory hh hH)
    let e := ((PairPullback.fixedPoints H).subIso P).inv
    refine (congrArg (h.map q (evalPair H _)) (t.naturality q e _)).trans ?_
    refine (h.map_map q (orbitPairMap H e) (evalPair H _) _).trans ?_
    refine (congrArg (h.map q (orbitPairMap H e ≫ evalPair H _))
      (t.app_δ q (PairPullback.fixedObj H P) x)).trans ?_
    refine (h.map_map q (orbitPairSubIso H _).hom (orbitPairMap H e ≫ evalPair H _) _).trans ?_
    refine Eq.trans ?_ (h.d_map q (evalPair H P) _).symm
    refine congrArg (fun φ => h.map q φ _) (GTopPair.hom_ext fun p => ?_)
    obtain ⟨⟨a, y⟩, hy⟩ := p
    induction a using QuotientGroup.induction_on
    rfl

/-- The transformation maps the class of a point `x ∈ X^H` with coefficient `m` to the image of
`c(m)` under the orbit map `G/H → X` of `x`. -/
theorem fixedPointTransformation_fixedPointClass {P : GTopPair G} (S : OrbitSets PUnit.{u + 1})
    (x : fixedPoints H P.carrier) (m : A) :
    (h.fixedPointTransformation c hh hH).app 0 P (fixedPointClass S x m) =
      h.map 0 (orbitMapAt x) (c m) := by
  let t := (h.orbitCoefficientHom c).transformation (h.isOrdinary_orbitTheory hh hH)
  refine (congrArg (h.map 0 (evalPair H P)) (t.naturality 0 (fixedPointMap S x) _)).trans ?_
  refine (h.map_map 0 (orbitPairMap H (fixedPointMap S x)) (evalPair H P) _).trans ?_
  have h1 : t.app 0 (orbitSetSpace S) (unit (constantCoefficients.{u} A) S m) =
      h.map 0 (orbitProdPoint H S) (c m) :=
    (h.orbitCoefficientHom c).transformation_unit (h.isOrdinary_orbitTheory hh hH) S m
  refine (congrArg (h.map 0 (orbitPairMap H (fixedPointMap S x) ≫ evalPair H P)) h1).trans ?_
  exact h.map_map 0 (orbitProdPoint H S) _ (c m)

end GHomologyTheory

end TopComb
