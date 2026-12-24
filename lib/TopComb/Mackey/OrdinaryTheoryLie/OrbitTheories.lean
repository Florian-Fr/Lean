module

public import TopComb.AdditiveInvariant.GComplex.OrbitProduct
public import TopComb.Mackey.CoefficientSystems.OrdinaryClassification
public import TopComb.Mackey.OrdinaryTheoryLie.PullbackTheories

/-!
# The homology theories of orbits and the evaluation on fixed point sets

Let `h` be an equivariant homology theory for a topological group `G` and `H` a closed subgroup.

* `GHomologyTheory.orbitTheory h H`: the homology theory `(S, S') ↦ h_*(G/H × S, G/H × S')` on pairs
  of spaces; it is ordinary if `h` is ordinary;
* `GTopPair.evalPair H P`: the evaluation `G/H × (X^H, A^H) → (X, A)`, `(gH, x) ↦ g x`.

The transformations from the singular homology of the fixed point sets to `h`, which are defined
with these constructions, are in `TopComb.Mackey.OrdinaryTheoryLie.FixedPointClasses`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction unitInterval Topology

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Abelian groups as `ℤ`-modules. -/
def toIntModule : AddCommGrpCat.{v} ⥤ ModuleCat.{v} ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

/-! ### The theory `h_*(G/H × -)` -/

section OrbitTheory

variable [IsTopologicalGroup G]

namespace GTopPair

/-- The pair `G/H × (S, S')` for a pair of spaces, with the action of `G` on the first factor. -/
abbrev orbitPair (H : Subgroup G) (T : GSpacePair PUnit.{u + 1}) : GTopPair G where
  carrier := OrbitProd H T.carrier
  sub := ⟨{p | p.2 ∈ T.sub}, fun _ _ hp => hp⟩

/-- The map `G/H × (S, S') → G/H × (T, T')` induced by a map of pairs of spaces. -/
abbrev orbitPairMap (H : Subgroup G) {S T : GSpacePair PUnit.{u + 1}} (f : S ⟶ T) :
    orbitPair H S ⟶ orbitPair H T where
  toMap :=
    { toFun := fun p => (p.1, f.toMap p.2)
      continuous_toFun := (OrbitProd.continuous_fst H _).prodMk
        (f.toMap.continuous.comp (OrbitProd.continuous_snd H _))
      map_smul' := fun _ _ => rfl }
  mapsTo _ hp := f.mapsTo hp

/-- The functor `(S, S') ↦ G/H × (S, S')`. -/
def orbitPairFunctor (H : Subgroup G) : GSpacePair PUnit.{u + 1} ⥤ GTopPair G where
  obj := orbitPair H
  map := orbitPairMap H

/-- The identification of the subspace of `G/H × (S, S')` with `G/H × S'`. -/
def orbitPairSubIso (H : Subgroup G) (T : GSpacePair PUnit.{u + 1}) :
    ofSpace (orbitPair H T).sub ≅ orbitPair H ((GSpacePair.absSub PUnit.{u + 1}).obj T) where
  hom := ⟨⟨⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩),
    ((OrbitProd.continuous_fst H _).comp continuous_subtype_val).prodMk
      (((OrbitProd.continuous_snd H _).comp continuous_subtype_val).subtype_mk _)⟩,
    fun _ _ => rfl⟩, fun _ h => h.elim⟩
  inv := ⟨⟨⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, ((OrbitProd.continuous_fst H _).prodMk
      (continuous_subtype_val.comp (OrbitProd.continuous_snd H _))).subtype_mk _⟩,
    fun _ _ => rfl⟩, fun _ h => h.elim⟩

/-- The identification of the total space of `G/H × (S, S')` with `G/H × S`. -/
def orbitPairSpaceIso (H : Subgroup G) (T : GSpacePair PUnit.{u + 1}) :
    ofSpace (orbitPair H T).carrier ≅ orbitPair H ((GSpacePair.absSpace PUnit.{u + 1}).obj T) where
  hom := ⟨EquivariantMap.id G _, fun _ h => h.elim⟩
  inv := ⟨EquivariantMap.id G _, fun _ h => h.elim⟩

/-- **The evaluation** `G/H × (X^H, A^H) → (X, A)`, `(gH, x) ↦ g x`. -/
def evalPair (H : Subgroup G) (P : GTopPair G) :
    orbitPair H (PairPullback.fixedObj H P) ⟶ P where
  toMap :=
    { toFun := fun p => Quotient.liftOn' p.1 (fun g : G => g • p.2.1) fun a b hab => by
        have h : (a⁻¹ * b) • p.2.1 = p.2.1 := p.2.2 ⟨_, QuotientGroup.leftRel_apply.1 hab⟩
        rw [mul_smul] at h
        exact (inv_smul_eq_iff.1 h).symm
      continuous_toFun := by
        have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H)
            (id : fixedPoints H P.carrier → _)) :=
          (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
        refine hq.continuous_iff.2 ?_
        exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
      map_smul' := by
        rintro g ⟨a, x⟩
        induction a using QuotientGroup.induction_on
        exact mul_smul _ _ _ }
  mapsTo := by
    rintro ⟨a, x⟩ hx
    induction a using QuotientGroup.induction_on
    exact P.sub.smul_mem _ hx

theorem evalPair_mk (H : Subgroup G) (P : GTopPair G) (g : G) (x : fixedPoints H P.carrier) :
    (evalPair H P).toMap (((g : G ⧸ H), x) : OrbitProd H _) = g • x.1 :=
  rfl

theorem orbitPairMap_evalPair (H : Subgroup G) {P Q : GTopPair G} (f : P ⟶ Q) :
    orbitPairMap H (PairPullback.fixedPairMap H f) ≫ evalPair H Q = evalPair H P ≫ f :=
  hom_ext fun ⟨a, x⟩ => by
    induction a using QuotientGroup.induction_on
    exact (f.toMap.map_smul _ _).symm

end GTopPair

open GTopPair

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) (H : Subgroup G)

omit [IsTopologicalGroup G] in
theorem bijective_map_iso (q : ℤ) {P Q : GTopPair G} (e : P ≅ Q) :
    Function.Bijective (h.map q e.hom) :=
  h.bijective_map_of_inverse q e.hom e.inv (fun x => congrArg (fun f => f.toMap x) e.hom_inv_id)
    fun x => congrArg (fun f => f.toMap x) e.inv_hom_id

/-- The connecting homomorphism `h_{q+1}(G/H × (S, S')) → h_q(G/H × S')`. -/
def orbitD (q : ℤ) (T : GSpacePair PUnit.{u + 1}) : (h.h (q + 1)).obj (orbitPair H T) →+
    (h.h q).obj (orbitPair H ((GSpacePair.absSub PUnit.{u + 1}).obj T)) :=
  (h.map q (orbitPairSubIso H T).hom).comp (h.d q (orbitPair H T))

theorem orbitD_map (q : ℤ) {S T : GSpacePair PUnit.{u + 1}} (f : S ⟶ T)
    (x : (h.h (q + 1)).obj (orbitPair H S)) :
    h.orbitD H q T (h.map (q + 1) (orbitPairMap H f) x) =
      h.map q (orbitPairMap H ((GSpacePair.absSub PUnit.{u + 1}).map f)) (h.orbitD H q S x) := by
  rw [orbitD, orbitD, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h.d_map]
  exact (h.map_map q _ _ _).trans (h.map_map q (orbitPairSubIso H S).hom
    (orbitPairMap H ((GSpacePair.absSub PUnit.{u + 1}).map f)) _).symm

theorem exact_orbitD_map (q : ℤ) (T : GSpacePair PUnit.{u + 1}) :
    Function.Exact (h.orbitD H q T)
      (h.map q (orbitPairMap H ((GSpacePair.subToSpace PUnit.{u + 1}).app T))) := by
  refine exact_of_ladder_of_bijective (f := h.d q (orbitPair H T))
    (g := h.map q (fromSub (orbitPair H T))) id (h.map q (orbitPairSubIso H T).hom)
    (h.map q (orbitPairSpaceIso H T).hom) (fun _ => rfl) (fun y => ?_)
    Function.surjective_id (h.bijective_map_iso q _) (h.bijective_map_iso q _).1
    (h.exact_d_map q _)
  exact (h.map_map q _ _ y).trans
    (h.map_map q (fromSub (orbitPair H T)) (orbitPairSpaceIso H T).hom y).symm

theorem exact_map_map_orbitPair (q : ℤ) (T : GSpacePair PUnit.{u + 1}) :
    Function.Exact (h.map q (orbitPairMap H ((GSpacePair.subToSpace PUnit.{u + 1}).app T)))
      (h.map q (orbitPairMap H ((GSpacePair.spaceToPair PUnit.{u + 1}).app T))) := by
  refine exact_of_ladder_of_bijective
    (f := h.map q (fromSub (orbitPair H T))) (g := h.map q (toPair (orbitPair H T)))
    (h.map q (orbitPairSubIso H T).hom) (h.map q (orbitPairSpaceIso H T).hom)
    (AddMonoidHom.id _) (fun y => ?_) (fun y => ?_) (h.bijective_map_iso q _).2
    (h.bijective_map_iso q _) Function.injective_id (h.exact_map_map q _)
  · exact (h.map_map q _ _ y).trans
      (h.map_map q (fromSub (orbitPair H T)) (orbitPairSpaceIso H T).hom y).symm
  · exact h.map_map q _ _ y

theorem exact_map_orbitD (q : ℤ) (T : GSpacePair PUnit.{u + 1}) :
    Function.Exact (h.map (q + 1) (orbitPairMap H
      ((GSpacePair.spaceToPair PUnit.{u + 1}).app T))) (h.orbitD H q T) := by
  refine exact_of_ladder_of_bijective (f := h.map (q + 1) (toPair (orbitPair H T)))
    (g := h.d q (orbitPair H T)) (h.map (q + 1) (orbitPairSpaceIso H T).hom) id
    (h.map q (orbitPairSubIso H T).hom) (fun y => ?_) (fun _ => rfl)
    (h.bijective_map_iso (q + 1) _).2 Function.bijective_id (h.bijective_map_iso q _).1
    (h.exact_map_d q _)
  exact h.map_map _ _ _ y

/-- **The homology theory** `(S, S') ↦ h_*(G/H × S, G/H × S')` on pairs of spaces. -/
def orbitTheory : EquivariantHomologyTheory.{u, v} PUnit.{u + 1} where
  h q := orbitPairFunctor H ⋙ h.h q ⋙ toIntModule
  δ q :=
    { app := fun T => ModuleCat.ofHom (h.orbitD H q T).toIntLinearMap
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        h.orbitD_map H q f x }
  exact_sub := h.exact_orbitD_map H
  exact_space := h.exact_map_map_orbitPair H
  exact_pair := h.exact_map_orbitD H
  homotopy q {S T f₀ f₁} := by
    rintro ⟨F, rfl, rfl⟩
    refine congrArg toIntModule.map (h.homotopy q ?_)
    exact ⟨⟨fun p => (p.2.1, F.toMap (p.2.2, p.1)), (_root_.continuous_fst.comp
      _root_.continuous_snd).prodMk (F.toMap.continuous.comp ((_root_.continuous_snd.comp
        _root_.continuous_snd).prodMk _root_.continuous_fst))⟩, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, fun t x hx => F.mapsTo (x := (x.2, t)) hx⟩
  excision q T A hA hcl := by
    let S : SubMulAction G (OrbitProd H T.carrier) := ⟨{p | p.2 ∉ A}, fun _ _ hp => hp⟩
    let e : orbitPair H (T.excise A hA) ≅ within S (orbitPair H T).sub :=
      { hom := ⟨⟨⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, ((OrbitProd.continuous_fst H _).prodMk
          (continuous_subtype_val.comp (OrbitProd.continuous_snd H _))).subtype_mk _⟩,
          fun _ _ => rfl⟩, fun _ h => h⟩
        inv := ⟨⟨⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩),
          ((OrbitProd.continuous_fst H _).comp continuous_subtype_val).prodMk
          (((OrbitProd.continuous_snd H _).comp continuous_subtype_val).subtype_mk _)⟩,
          fun _ _ => rfl⟩, fun _ h => h⟩ }
    have h1 : closure (S : Set (OrbitProd H T.carrier))ᶜ ⊆ interior (orbitPair H T).sub := by
      have hc := OrbitProd.continuous_snd H T.carrier
      have hS : (S : Set (OrbitProd H T.carrier))ᶜ = (fun p : OrbitProd H T.carrier => p.2) ⁻¹' A :=
        Set.ext fun p => not_not
      rw [hS]
      refine (hc.closure_preimage_subset A).trans ?_
      exact (preimage_mono hcl).trans (preimage_interior_subset_interior_preimage hc)
    have h2 := (h.excision q (orbitPair H T) S h1).comp (h.bijective_map_iso q e)
    have h3 : h.map q (withinToPair S (orbitPair H T).sub) ∘ h.map q e.hom =
        h.map q (orbitPairMap H (T.exciseIncl A hA)) := funext fun x => h.map_map q _ _ x
    exact h3 ▸ h2

end GHomologyTheory

end OrbitTheory

end TopComb
