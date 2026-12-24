module

public import TopComb.Mackey.BredonHomology.Pairs
public import TopComb.Mackey.BredonHomology.SimplexGenerators
public import TopComb.Mackey.BredonHomology.OrbitRestriction
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Algebra.Homology.LinearYoneda
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Bredon homology and cohomology with coefficients in a Mackey functor

For a finite group `G`, a Mackey functor `M` on finite `G`-sets and a pair `(X, A)` of `G`-spaces,
the chain complex `C_*(Hom_G(?, X), Hom_G(?, A)) ⊗ M_*(?)` and the cochain complex
`Hom(C_*(Hom_G(?, X), Hom_G(?, A)), M^*(?))` of T. tom Dieck, *Transformation Groups*, de Gruyter
1987, II (9.4) and (9.5), where `C_*` are relative singular chains and the tensor product and the
group of homomorphisms are taken over the category of finite `G`-sets.

* `bredonSystem`: the chain complex `S ↦ C_*(Hom_G(S, X), Hom_G(S, A))` of contravariant functors;
* `MackeyFunctor.bredonChains`, `MackeyFunctor.bredonCochains`: (9.4), (9.5);
* `MackeyFunctor.bredonHomology`, `MackeyFunctor.bredonCohomology`: their homology groups;
* `bredonGen`, `bredonLift`: the generators `S → Map(Δⁿ, X)` of the functor of `n`-chains and its
  universal property.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial
open Convexity (StdSimplex)

namespace TopComb

universe u

/-- A functor with values in complexes, as a complex of functors. -/
@[simps]
def complexOfFunctor {J V ι : Type*} [Category* J] [Category* V] [HasZeroMorphisms V]
    (c : ComplexShape ι) :
    (J ⥤ HomologicalComplex V c) ⥤ HomologicalComplex (J ⥤ V) c where
  obj F :=
    { X := fun i => F ⋙ HomologicalComplex.eval V c i
      d := fun i j =>
        { app := fun x => (F.obj x).d i j
          naturality := fun _ _ f => (F.map f).comm i j }
      shape := fun i j h => NatTrans.ext (funext fun x => (F.obj x).shape i j h)
      d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun x => (F.obj x).d_comp_d i j k) }
  map φ :=
    { f := fun i => Functor.whiskerRight φ _
      comm' := fun i j _ => NatTrans.ext (funext fun x => (φ.app x).comm i j) }

variable {G : Type u} [Group G]

variable (G) in
/-- **The chain complex of contravariant functors** `S ↦ C_*(Hom_G(S, X), Hom_G(S, A))` on finite
`G`-sets, for a pair `(X, A)` of `G`-spaces: relative singular chains of the fixed point pairs. -/
def bredonSystem :
    GSpacePair G ⥤ ChainComplex ((Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) ℕ :=
  GSpacePair.fixedPair ⋙ (Functor.whiskeringRight _ _ _).obj
    (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
      TopPair.intCoeff.{u}) ⋙ complexOfFunctor _

/-- The value of `bredonSystem` at `S` is the relative singular chain complex of the pair
`(Hom_G(S, X), Hom_G(S, A))`. -/
theorem bredonSystem_eval (P : GSpacePair G) (S : (Action FintypeCat.{u} G)ᵒᵖ) :
    (((evaluation _ _).obj S).mapHomologicalComplex _).obj ((bredonSystem G).obj P) =
      (GSpacePair.fixedPairObj S.unop P).singularChainComplex TopPair.intCoeff.{u} :=
  rfl

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G)

/-- **The chain complex `C_*(Hom_G(?, X), Hom_G(?, A)) ⊗ M_*(?)`** (tom Dieck, *Transformation
Groups*, II (9.4)), as a functor of the pair `(X, A)` of `G`-spaces. -/
def bredonChains : GSpacePair G ⥤ ChainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  bredonSystem G ⋙ (functorTensor M.covariantModule).mapHomologicalComplex _

/-- **The cochain complex `Hom(C_*(Hom_G(?, X), Hom_G(?, A)), M^*(?))`** (tom Dieck,
*Transformation Groups*, II (9.5)), as a contravariant functor of the pair `(X, A)`. -/
def bredonCochains : (GSpacePair G)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  (bredonSystem G).op ⋙ TauCeti.ChainComplex.linearYonedaFunctor ℤ M.contravariantModule

/-- **The Bredon homology `H_n(X, A; M)`** with coefficients in a Mackey functor. -/
def bredonHomology (n : ℕ) : GSpacePair G ⥤ ModuleCat.{u + 1} ℤ :=
  M.bredonChains ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- **The Bredon cohomology `H^n(X, A; M)`** with coefficients in a Mackey functor. -/
def bredonCohomology (n : ℕ) : (GSpacePair G)ᵒᵖ ⥤ ModuleCat.{u + 1} ℤ :=
  M.bredonCochains ⋙ HomologicalComplex.homologyFunctor _ _ n

end MackeyFunctor

/-! ### Generators of the chain functors -/

namespace GSpacePair

/-- The singular `n`-simplices of the space `X` of a pair, with the action of `G`. -/
abbrev Simplex (P : GSpacePair G) (n : ℕ) : Type u :=
  C(StdSimplex ℝ (Fin (n + 1)), P.carrier)

/-- The singular simplices of the subspace `A`. -/
def simplexSub (P : GSpacePair G) (n : ℕ) : Set (P.Simplex n) :=
  {σ | ∀ z, σ z ∈ P.sub}

theorem smul_mem_simplexSub {P : GSpacePair G} {n : ℕ} (g : G) {σ : P.Simplex n}
    (h : σ ∈ P.simplexSub n) : g • σ ∈ P.simplexSub n :=
  fun z => P.smul_mem g (h z)

/-- The faces of a singular simplex, as `G`-maps. -/
def face (P : GSpacePair G) (n : ℕ) (i : Fin (n + 2)) : P.Simplex (n + 1) →[G] P.Simplex n where
  toFun σ := σ.comp ⟨StdSimplex.map i.succAbove, by fun_prop⟩
  map_smul' _ _ := rfl

@[simp]
theorem face_apply (P : GSpacePair G) (n : ℕ) (i : Fin (n + 2)) (σ : P.Simplex (n + 1)) (z) :
    P.face n i σ z = σ (StdSimplex.map i.succAbove z) :=
  rfl

/-- The map on singular simplices induced by a `G`-map. -/
def simplexMap {P Q : GSpacePair G} (h : P ⟶ Q) (n : ℕ) : P.Simplex n →[G] Q.Simplex n where
  toFun σ := h.toMap.comp σ
  map_smul' g σ := ContinuousMap.ext fun z => h.map_smul g (σ z)

@[simp]
theorem simplexMap_apply {P Q : GSpacePair G} (h : P ⟶ Q) (n : ℕ) (σ : P.Simplex n) (z) :
    simplexMap h n σ z = h.toMap (σ z) :=
  rfl

theorem simplexMap_mem {P Q : GSpacePair G} (h : P ⟶ Q) (n : ℕ) {σ : P.Simplex n}
    (hσ : σ ∈ P.simplexSub n) : simplexMap h n σ ∈ Q.simplexSub n :=
  fun z => h.mapsTo (hσ z)

/-- `G`-maps from `S` to the simplices of `X` are the singular simplices of `Hom_G(S, X)`. -/
def homSimplexEquiv (S : Action FintypeCat.{u} G) (P : GSpacePair G) (n : ℕ) :
    (S.V →[G] P.Simplex n) ≃ (fixedPairObj S P).Simplices n :=
  Equiv.trans
    { toFun := fun α => ⟨fun z => ⟨fun s => α s z, fun g s => by rw [map_smul]; rfl⟩,
        continuous_hom_iff.2 fun s => (α s).continuous⟩
      invFun := fun σ => ⟨fun s => ⟨fun z => σ z s, (continuous_eval_hom s).comp σ.continuous⟩,
        fun g s => ContinuousMap.ext fun z => map_smul (σ z) g s⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    ((TopCat.of (S.V →[G] P.carrier)).toSSetObjEquiv (op ⦋n⦌)).symm

theorem homSimplexEquiv_mem_range {S : Action FintypeCat.{u} G} {P : GSpacePair G} {n : ℕ}
    (α : S.V →[G] P.Simplex n) :
    homSimplexEquiv S P n α ∈ Set.range
      ((TopCat.toSSet.map (fixedPairObj S P).map).app (op ⦋n⦌)) ↔ ∀ s, α s ∈ P.simplexSub n := by
  rw [(fixedPairObj S P).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff,
    TopPair.range_ofSubset_map]
  constructor
  · intro h s z
    exact h ⟨z, rfl⟩ s
  · rintro h _ ⟨z, rfl⟩ s
    exact h s z

end GSpacePair

open GSpacePair

section Generators

variable {S T : Action FintypeCat.{u} G} {P Q : GSpacePair G} {n : ℕ}

variable (P n) in
/-- The generator of `C_n(Hom_G(S, X), Hom_G(S, A))` given by a `G`-map from `S` to the singular
`n`-simplices of `X`. -/
def bredonGen (S : Action FintypeCat.{u} G) (α : S.V →[G] P.Simplex n) :
    (((bredonSystem G).obj P).X n).obj (op S) :=
  (fixedPairObj S P).simplexClass n (homSimplexEquiv S P n α)

theorem bredonGen_eq_zero {α : S.V →[G] P.Simplex n} (h : ∀ s, α s ∈ P.simplexSub n) :
    bredonGen P n S α = 0 :=
  TopPair.simplexClass_eq_zero ((homSimplexEquiv_mem_range α).2 h)

/-- The generators are natural in the `G`-set. -/
theorem bredonGen_map (f : S ⟶ T) (α : T.V →[G] P.Simplex n) :
    (((bredonSystem G).obj P).X n).map f.op (bredonGen P n T α) =
      bredonGen P n S (α.comp (BurnsideCat.toHom f)) := by
  refine (TopPair.simplexClass_map (fixedPairMap f (𝟙 P)) _).trans ?_
  rw [fixedPairMap_fst]
  rfl

/-- The generators are natural in the pair. -/
theorem bredonGen_mapPair (h : P ⟶ Q) (α : S.V →[G] P.Simplex n) :
    (((bredonSystem G).map h).f n).app (op S) (bredonGen P n S α) =
      bredonGen Q n S ((simplexMap h n).comp α) := by
  refine (TopPair.simplexClass_map (fixedPairMap (𝟙 S) h) _).trans ?_
  rw [fixedPairMap_fst]
  rfl

/-- The boundary of a generator. -/
theorem bredonGen_d (α : S.V →[G] P.Simplex (n + 1)) :
    (((bredonSystem G).obj P).d (n + 1) n).app (op S) (bredonGen P (n + 1) S α) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • bredonGen P n S ((P.face n i).comp α) :=
  TopPair.simplexClass_d _

/-- **The universal property of the chain functors**: the homomorphism
`C_n(Hom_G(S, X), Hom_G(S, A)) → B` with prescribed values on the generators, for a function
vanishing on the maps into the simplices of `A`. -/
def bredonLift {B : Type*} [AddCommGroup B] (φ : (S.V →[G] P.Simplex n) → B)
    (hφ : ∀ α, (∀ s, α s ∈ P.simplexSub n) → φ α = 0) :
    (((bredonSystem G).obj P).X n).obj (op S) →+ B :=
  TopPair.simplexLift (fun σ => φ ((homSimplexEquiv S P n).symm σ)) fun σ hσ => hφ _
    ((homSimplexEquiv_mem_range _).1 (by
      have h := Equiv.apply_symm_apply (homSimplexEquiv S P n) σ
      exact Set.mem_of_eq_of_mem h hσ))

@[simp]
theorem bredonLift_gen {B : Type*} [AddCommGroup B] (φ : (S.V →[G] P.Simplex n) → B)
    (hφ : ∀ α, (∀ s, α s ∈ P.simplexSub n) → φ α = 0) (α : S.V →[G] P.Simplex n) :
    bredonLift φ hφ (bredonGen P n S α) = φ α :=
  (TopPair.simplexLift_class _ _ _).trans (congrArg φ (Equiv.symm_apply_apply _ _))

theorem bredon_hom_ext {B : Type*} [AddCommGroup B]
    {φ ψ : (((bredonSystem G).obj P).X n).obj (op S) →+ B}
    (h : ∀ α, φ (bredonGen P n S α) = ψ (bredonGen P n S α)) : φ = ψ :=
  TopPair.simplex_hom_ext fun σ => by
    obtain ⟨α, rfl⟩ := (homSimplexEquiv S P n).surjective σ
    exact h α

end Generators

end TopComb
